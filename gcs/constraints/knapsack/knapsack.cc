#include <gcs/constraints/innards/reached_values.hh>
#include <gcs/constraints/innards/require_bounded.hh>
#include <gcs/constraints/knapsack/hints.hh>
#include <gcs/constraints/knapsack/knapsack.hh>
#include <gcs/constraints/knapsack/knapsack_upfront.hh>
#include <gcs/exception.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/pol_builder.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/s_expr.hh>
#include <gcs/innards/state.hh>

#include <gcs/proof.hh>
#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/ostream.h>
#endif

#include <util/enumerate.hh>
#include <util/overloaded.hh>

#include <algorithm>
#include <list>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <type_traits>

using namespace gcs;
using namespace gcs::innards;

using std::conditional_t;
using std::list;
using std::make_unique;
using std::map;
using std::move;
using std::nullopt;
using std::optional;
using std::pair;
using std::set;
using std::size_t;
using std::string;
using std::stringstream;
using std::unique_ptr;
using std::vector;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::print;
#else
using fmt::print;
#endif

namespace
{
    // The checks on the arguments themselves, shared by both proof strategies so
    // that the strategy cannot change whether a call is accepted (#1334): the
    // per-call strategy used not to check that a row was as long as the item
    // list, so it ignored a longer row's extra coefficients and threw
    // std::out_of_range on a shorter one, where Upfront refused both. The checks
    // that need the initial domains stay in prepare().
    auto check_knapsack_arguments(
        const vector<vector<Integer>> & coeffs, const vector<IntegerVariableID> & vars, const vector<IntegerVariableID> & totals) -> void
    {
        if (coeffs.size() != totals.size())
            throw InvalidProblemDefinitionException{"Knapsack: there must be one total per coefficient row"};
        if (coeffs.empty())
            throw InvalidProblemDefinitionException{"Knapsack: at least one coefficient row is required"};
        for (const auto & row : coeffs)
            if (row.size() != vars.size())
                throw InvalidProblemDefinitionException{"Knapsack: every coefficient row must have one coefficient per item"};
        for (const auto & row : coeffs)
            for (const auto & c : row)
                if (c < 0_i)
                    throw InvalidProblemDefinitionException{"Knapsack: coefficients must be non-negative"};
    }
}

Knapsack::Knapsack(vector<Integer> weights, vector<Integer> profits, vector<IntegerVariableID> vars, IntegerVariableID weight,
    IntegerVariableID profit) : _coeffs({move(weights), move(profits)}), _vars(move(vars)), _totals({weight, profit})
{
    innards::require_bounded(_coeffs, "a coefficient of Knapsack");
    check_knapsack_arguments(_coeffs, _vars, _totals);
}

Knapsack::Knapsack(vector<vector<Integer>> coefficients, vector<IntegerVariableID> vars, vector<IntegerVariableID> totals) :
    _coeffs(move(coefficients)), _vars(move(vars)), _totals(move(totals))
{
    innards::require_bounded(_coeffs, "a coefficient of Knapsack");
    check_knapsack_arguments(_coeffs, _vars, _totals);
}

auto Knapsack::with_proof_strategy(KnapsackProofStrategy strategy) -> Knapsack &
{
    _proof_strategy = strategy;
    return *this;
}

auto Knapsack::clone() const -> unique_ptr<Constraint>
{
    auto cloned = make_unique<Knapsack>(_coeffs, _vars, _totals);
    cloned->with_proof_strategy(_proof_strategy);
    return cloned;
}

namespace
{
    auto stringify(const auto & p) -> string
    {
        stringstream s;
        s << p;
        return s.str();
    }

    // Cancel a total's term in the row by adding the definition of its current
    // bound. A view's bound literal is defined over whatever the OPB row wrote
    // for the view, so the tracker's pol item cancels it as for a plain
    // variable. A constant total has no term to cancel: writing the row folded
    // it into the degree (#1229).
    auto add_bound_p_term_to(PolBuilder & builder, const State & state, ProofLogger * const logger, IntegerVariableID var, bool upper) -> void
    {
        overloaded{
            [&](const ConstantIntegerVariableID &) {}, //
            [&](const auto &) {
                builder.add_for_literal(logger->names_and_ids_tracker(), upper ? var <= state.upper_bound(var) : var >= state.lower_bound(var));
            } //
        }
            .visit(var);
    }

    template <bool doing_proof_>
    auto knapsack_gac(const State & state, ProofLogger * const logger, const vector<IntegerVariableID> & reason_variables, auto & inference,
        const ConstraintID & owner, const vector<Integer> & committed, const vector<pair<Integer, Integer>> & bounds,
        const vector<vector<Integer>> & coeffs, const vector<IntegerVariableID> & totals, const vector<IntegerVariableID> & vars_including_assigned,
        const vector<size_t> & undetermined_var_indices, const optional<vector<pair<ProofLine, ProofLine>>> & opb_lines) -> void
    {
        struct NodeInequalityData
        {
            ProofFlag reif_flag;
            ProofLine forward_reif_line;
            ProofLine reverse_reif_line;
        };

        struct FullNodeData
        {
            optional<ProofFlag> reif_flag;
            vector<NodeInequalityData> ges;
            vector<NodeInequalityData> les;
            vector<pair<vector<Integer>, Integer>> predecessors;
        };

        list<map<vector<Integer>, optional<FullNodeData>>> completed_layers;
        completed_layers.emplace_back();
        completed_layers.back().emplace(vector(totals.size(), 0_i), nullopt);

        vector<WPBSum> sums_so_far(coeffs.size());

        // for each variable in turn...
        for (const auto & [the_layer_number, the_var_idx] : enumerate(undetermined_var_indices)) {
            const auto & layer_number = the_layer_number; // clang
            const auto & var_idx = the_var_idx;           // clang

            for (const auto & [idx, c] : enumerate(coeffs))
                sums_so_far.at(idx) += c.at(var_idx) * vars_including_assigned.at(var_idx);

            map<vector<Integer>, optional<FullNodeData>> growing_layer_nodes;
            vector<map<Integer, NodeInequalityData>> growing_layer_ge_datas(totals.size()), growing_layer_le_datas(totals.size());
            set<Integer> supported_values;

            // for each state on the prior layer...
            for (auto & [the_sums, the_completed_node_data] : completed_layers.back()) {
                const auto & sums = the_sums;                         // clang...
                auto & completed_node_data = the_completed_node_data; // clang...

                vector<PseudoBooleanTerm> not_in_ge_states(totals.size(), FalseLiteral{}), not_in_le_states(totals.size(), FalseLiteral{});
                PseudoBooleanTerm not_in_full_state = FalseLiteral{};
                if constexpr (doing_proof_) {
                    if (completed_node_data) {
                        for (const auto & [x, _] : enumerate(totals)) {
                            not_in_ge_states.at(x) = ! completed_node_data->ges.at(x).reif_flag;
                            not_in_le_states.at(x) = ! completed_node_data->les.at(x).reif_flag;
                        }
                        not_in_full_state = ! *completed_node_data->reif_flag;
                    }
                }

                vector<Integer> feasible_choices;
                vector<vector<ProofFlag>> feasible_ge_flags(totals.size()), feasible_le_flags(totals.size());
                vector<ProofFlag> feasible_node_flags;

                // for each value in this variable's value...
                for (auto val : state.each_value_mutable(vars_including_assigned.at(var_idx))) {
                    // for each equation, calculate the partial sums of all the
                    // variables up to and including this one.
                    vector<Integer> new_sums(totals.size(), 0_i);
                    for (const auto & [x, v] : enumerate(totals))
                        new_sums.at(x) = sums.at(x) + val * coeffs.at(x).at(var_idx);

                    if constexpr (! doing_proof_) {
                        auto node_data = growing_layer_nodes.emplace(new_sums, FullNodeData{{}, {}, {}, {}}).first;
                        node_data->second->predecessors.emplace_back(sums, val);

                        // because everything is non-negative, we can eliminate states where the
                        // partial sum is already too large.
                        bool eliminated = false;
                        for (const auto & [x, _] : enumerate(totals)) {
                            if (committed.at(x) + new_sums.at(x) > bounds.at(x).second) {
                                eliminated = true;
                                break;
                            }
                        }

                        if (! eliminated) {
                            feasible_choices.push_back(val);
                            supported_values.emplace(val);
                        }
                    }
                    else {
                        // build up extension variables representing partial sum >= actual value and
                        // partial sum <= actual value for each equation.
                        vector<typename map<Integer, NodeInequalityData>::const_iterator> ge_datas, le_datas;
                        for (const auto & [x, _] : enumerate(totals)) {
                            auto ge_data = growing_layer_ge_datas.at(x).find(new_sums.at(x));
                            if (ge_data == growing_layer_ge_datas.at(x).end()) {
                                auto [flag, fwd, rev] = logger->create_proof_flag_reifying(sums_so_far.at(x) >= new_sums.at(x),
                                    "s" + stringify(layer_number) + "x" + stringify(x) + "ge" + stringify(new_sums.at(x)), ProofLevel::Temporary);
                                ge_data = growing_layer_ge_datas.at(x).emplace(new_sums.at(x), NodeInequalityData{flag, fwd, rev}).first;
                            }
                            ge_datas.push_back(ge_data);

                            auto le_data = growing_layer_le_datas.at(x).find(new_sums.at(x));
                            if (le_data == growing_layer_le_datas.at(x).end()) {
                                auto [flag, fwd, rev] = logger->create_proof_flag_reifying(sums_so_far.at(x) <= new_sums.at(x),
                                    "s" + stringify(layer_number) + "x" + stringify(x) + "le" + stringify(new_sums.at(x)), ProofLevel::Temporary);
                                le_data = growing_layer_le_datas.at(x).emplace(new_sums.at(x), NodeInequalityData{flag, fwd, rev}).first;
                            }
                            le_datas.push_back(le_data);
                        }

                        // build an extension variable representing our entire
                        // state, which is that each partial sum is both >= and
                        // <= its actual value
                        auto node_data = growing_layer_nodes.find(new_sums);
                        if (node_data == growing_layer_nodes.end()) {
                            vector<NodeInequalityData> les, ges;
                            WPBSum all;
                            string name;
                            for (auto & l : le_datas) {
                                all += 1_i * l->second.reif_flag;
                                name += "_";
                                name += stringify(l->first);
                                les.push_back(l->second);
                            }
                            for (auto & g : ge_datas) {
                                all += 1_i * g->second.reif_flag;
                                ges.push_back(g->second);
                            }

                            auto [flag, _1, _2] = logger->create_proof_flag_reifying(
                                all >= Integer(all.terms.size()), "s" + stringify(layer_number) + "x" + name, ProofLevel::Temporary);
                            node_data = growing_layer_nodes.emplace(new_sums, FullNodeData{flag, ges, les, {}}).first;
                        }
                        node_data->second->predecessors.emplace_back(sums, val);

                        auto not_choice = vars_including_assigned.at(var_idx) != val;

                        // show that if we were in our parent state, and made the current branching
                        // choice, then our new state variables must be true.
                        for (const auto & [x, _] : enumerate(totals)) {
                            // current choices and branch -> partial sum >= value
                            if (completed_node_data)
                                PolBuilder{}
                                    .add(ge_datas.at(x)->second.reverse_reif_line)
                                    .add(completed_node_data->ges.at(x).forward_reif_line)
                                    .emit(*logger, ProofLevel::Temporary);
                            logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                WPBSum{} + 1_i * not_in_ge_states.at(x) + 1_i * not_choice + 1_i * ge_datas.at(x)->second.reif_flag >= 1_i,
                                ProofLevel::Temporary);
                            logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                WPBSum{} + 1_i * not_in_full_state + 1_i * not_choice + 1_i * ge_datas.at(x)->second.reif_flag >= 1_i,
                                ProofLevel::Temporary);

                            // current choices and branch -> partial sum <= value
                            if (completed_node_data)
                                PolBuilder{}
                                    .add(le_datas.at(x)->second.reverse_reif_line)
                                    .add(completed_node_data->les.at(x).forward_reif_line)
                                    .emit(*logger, ProofLevel::Temporary);
                            logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                WPBSum{} + 1_i * not_in_le_states.at(x) + 1_i * not_choice + 1_i * le_datas.at(x)->second.reif_flag >= 1_i,
                                ProofLevel::Temporary);
                            logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                WPBSum{} + 1_i * not_in_full_state + 1_i * not_choice + 1_i * le_datas.at(x)->second.reif_flag >= 1_i,
                                ProofLevel::Temporary);
                        }

                        // current choices and branch -> current state
                        logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                            WPBSum{} + 1_i * not_in_full_state + 1_i * not_choice + 1_i * *node_data->second->reif_flag >= 1_i,
                            ProofLevel::Temporary);

                        // because everything is non-negative, we can eliminate states where the
                        // partial sum is already too large.
                        bool eliminated = false;
                        for (const auto & [x, _] : enumerate(totals)) {
                            if (committed.at(x) + new_sums.at(x) > bounds.at(x).second) {
                                PolBuilder b;
                                b.add(ge_datas.at(x)->second.forward_reif_line).add(opb_lines->at(x).first);
                                add_bound_p_term_to(b, state, logger, totals.at(x), true);
                                b.emit(*logger, ProofLevel::Temporary);
                                logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                    WPBSum{} + 1_i * not_in_ge_states.at(x) + 1_i * not_choice >= 1_i, ProofLevel::Temporary);
                                logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                    WPBSum{} + 1_i * not_in_full_state + 1_i * not_choice >= 1_i, ProofLevel::Temporary);
                                eliminated = true;
                                break;
                            }
                        }

                        if (! eliminated) {
                            feasible_choices.push_back(val);
                            for (const auto & [x, _] : enumerate(totals)) {
                                feasible_le_flags.at(x).push_back(le_datas.at(x)->second.reif_flag);
                                feasible_ge_flags.at(x).push_back(ge_datas.at(x)->second.reif_flag);
                            }
                            feasible_node_flags.push_back(*node_data->second->reif_flag);
                            supported_values.emplace(val);
                        }
                    }
                }

                if constexpr (doing_proof_) {
                    // we must select at least one feasible choice from this variable's values
                    WPBSum must_pick_one = WPBSum{} + 1_i * not_in_full_state;
                    WPBSum must_pick_one_val = must_pick_one, must_pick_one_node = must_pick_one;

                    for (auto & f : feasible_choices)
                        must_pick_one_val += 1_i * (vars_including_assigned.at(var_idx) == f);
                    logger->emit_rup_proof_line_under_reason(
                        eager_reason(generic_reason(reason_variables), state), must_pick_one_val >= 1_i, ProofLevel::Temporary);

                    for (const auto & [x, _] : enumerate(totals)) {
                        auto must_pick_one_le = must_pick_one, must_pick_one_ge = must_pick_one;
                        for (auto & f : feasible_le_flags.at(x))
                            must_pick_one_le += 1_i * f;
                        for (auto & f : feasible_ge_flags.at(x))
                            must_pick_one_ge += 1_i * f;
                        logger->emit_rup_proof_line_under_reason(
                            eager_reason(generic_reason(reason_variables), state), must_pick_one_le >= 1_i, ProofLevel::Temporary);
                        logger->emit_rup_proof_line_under_reason(
                            eager_reason(generic_reason(reason_variables), state), must_pick_one_ge >= 1_i, ProofLevel::Temporary);
                    }

                    for (auto & f : feasible_node_flags)
                        must_pick_one_node += 1_i * f;
                    logger->emit_rup_proof_line_under_reason(
                        eager_reason(generic_reason(reason_variables), state), must_pick_one_node >= 1_i, ProofLevel::Temporary);
                }
            }

            // because everything is non-negative, we can eliminate states where the
            // partial sum is already too large.
            erase_if(growing_layer_nodes, [&](const auto & item) {
                const auto & [sums, _] = item;
                for (const auto & [x, _] : enumerate(totals))
                    if (committed.at(x) + sums.at(x) > bounds.at(x).second)
                        return true;
                return false;
            });

            vector<ProofFlag> layer_flags;
            if constexpr (doing_proof_) {
                // we must select at least one of the feasible states from the layer we've just built
                logger->emit_proof_comment("select from feasible choices for layer");
                WPBSum must_pick_one;
                for (auto & [_, data] : growing_layer_nodes) {
                    must_pick_one += 1_i * *data->reif_flag;
                    layer_flags.push_back(*data->reif_flag);
                }
                logger->emit_rup_proof_line_under_reason(
                    eager_reason(generic_reason(reason_variables), state), must_pick_one >= 1_i, ProofLevel::Temporary);
            }

            // we might have some values that never allowed a state to be created: no state in
            // the layer is reachable on that value, and the layer's at-least-one above rules
            // out picking none of them, so the removal is a case analysis over its states
            for (auto val : state.each_value_mutable(vars_including_assigned.at(var_idx))) {
                if (! supported_values.contains(val)) {
                    if constexpr (doing_proof_)
                        logger->emit_proof_comment("unsupported value on forward pass");
                    inference.infer_not_equal(logger, vars_including_assigned.at(var_idx), val,
                        JustifyUsingCases{layer_flags, hints::Knapsack{owner}}, eager_reason(generic_reason(reason_variables), state));
                }
            }

            completed_layers.emplace_back(move(growing_layer_nodes));
        }

        // states where the sum is too large are already gone, but we might
        // have remaining states where the final sum is too small.
        for (auto final_states_iter = completed_layers.back().begin(), final_states_iter_end = completed_layers.back().end();
            final_states_iter != final_states_iter_end;) {
            bool eliminated = false;
            for (const auto & [x, _] : enumerate(totals)) {
                if (committed.at(x) + final_states_iter->first.at(x) < bounds.at(x).first) {
                    if constexpr (doing_proof_) {
                        PolBuilder b;
                        b.add(final_states_iter->second->les.at(x).forward_reif_line).add(opb_lines->at(x).second);
                        add_bound_p_term_to(b, state, logger, totals.at(x), false);
                        b.emit(*logger, ProofLevel::Temporary);
                        logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                            WPBSum{} + 1_i * ! final_states_iter->second->les.at(x).reif_flag >= 1_i, ProofLevel::Temporary);
                        logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                            WPBSum{} + 1_i * ! *final_states_iter->second->reif_flag >= 1_i, ProofLevel::Temporary);
                    }
                    completed_layers.back().erase(final_states_iter++);
                    eliminated = true;
                    break;
                }
            }

            if (! eliminated)
                ++final_states_iter;
        }

        // same again, but for interior values that are not bounds
        for (auto final_states_iter = completed_layers.back().begin(), final_states_iter_end = completed_layers.back().end();
            final_states_iter != final_states_iter_end;) {
            bool eliminated = false;
            for (const auto & [x, _] : enumerate(totals)) {
                auto val = committed.at(x) + final_states_iter->first.at(x);
                if (! state.in_domain(totals.at(x), val)) {
                    if constexpr (doing_proof_) {
                        PolBuilder{}
                            .add(final_states_iter->second->les.at(x).forward_reif_line)
                            .add(opb_lines->at(x).second)
                            .emit(*logger, ProofLevel::Temporary);
                        PolBuilder{}
                            .add(final_states_iter->second->ges.at(x).forward_reif_line)
                            .add(opb_lines->at(x).first)
                            .emit(*logger, ProofLevel::Temporary);
                        logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                            WPBSum{} + 1_i * ! *final_states_iter->second->reif_flag + 1_i * (totals.at(x) == val) >= 1_i, ProofLevel::Temporary);
                        logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                            WPBSum{} + 1_i * ! *final_states_iter->second->reif_flag >= 1_i, ProofLevel::Temporary);
                    }
                    completed_layers.back().erase(final_states_iter++);
                    eliminated = true;
                    break;
                }
            }

            if (! eliminated)
                ++final_states_iter;
        }

        if (completed_layers.back().empty()) {
            if constexpr (doing_proof_) {
                logger->emit_proof_comment("no feasible choices remaining");
                logger->emit_rup_proof_line_under_reason(
                    eager_reason(generic_reason(reason_variables), state), WPBSum{} >= 1_i, ProofLevel::Temporary);
            }

            inference.contradiction(logger, JustifyUsingRUP{hints::Knapsack{owner}}, eager_reason(generic_reason(reason_variables), state));
        }
        else {
            vector<Literal> inferences;
            for (const auto & [the_x, _] : enumerate(totals)) {
                auto x = the_x; // clang
                vector<Integer> reached;
                for (const auto & [sums, _] : completed_layers.back())
                    reached.push_back(committed.at(x) + sums.at(x));
                auto left = values_left_by_reaching(state.copy_of_values(totals.at(x)), move(reached));

                inferences.emplace_back(totals.at(x) >= left.lowest);
                inferences.emplace_back(totals.at(x) < left.highest + 1_i);
                for (const auto & [lo, hi] : left.unreached)
                    inferences.emplace_back(not_in_range(totals.at(x), lo, hi));

                if constexpr (doing_proof_) {
                    // Each feasible terminal state's total bounds the total from
                    // that side, so the overall bounds are by cases on which
                    // terminal state is reached.
                    logger->emit_proof_comment("select from feasible terminal states");
                    // A run of unreached values needs them as order atoms too,
                    // under the reason because the sums leave out the fixed items.
                    vector<ProofFlag> ge_flags, le_flags;
                    for (auto & [sums, data] : completed_layers.back()) {
                        if (! data.has_value())
                            continue;
                        PolBuilder{}.add(opb_lines->at(x).first).add(data->ges.at(x).forward_reif_line).emit(*logger, ProofLevel::Temporary);
                        PolBuilder{}.add(opb_lines->at(x).second).add(data->les.at(x).forward_reif_line).emit(*logger, ProofLevel::Temporary);
                        if (left.has_run_longer_than_one()) {
                            auto total = committed.at(x) + sums.at(x);
                            logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                WPBSum{} + 1_i * ! data->ges.at(x).reif_flag + 1_i * (totals.at(x) >= total) >= 1_i, ProofLevel::Temporary);
                            logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                WPBSum{} + 1_i * ! data->les.at(x).reif_flag + 1_i * (totals.at(x) < total + 1_i) >= 1_i, ProofLevel::Temporary);
                        }
                        ge_flags.push_back(data->ges.at(x).reif_flag);
                        le_flags.push_back(data->les.at(x).reif_flag);
                    }

                    logger->emit_proof_comment("deduce overall conclusions");
                    logger->emit_cases_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                        WPBSum{} + 1_i * (totals.at(x) >= left.lowest) >= 1_i, ge_flags, ProofLevel::Temporary);
                    logger->emit_cases_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                        WPBSum{} + 1_i * (totals.at(x) <= left.highest) >= 1_i, le_flags, ProofLevel::Temporary);
                }
            }

            inference.infer_all(logger, inferences, JustifyUsingRUP{hints::Knapsack{owner}}, eager_reason(generic_reason(reason_variables), state));

            // now run backwards from the final state, eliminating states that
            // didn't lead to a feasible terminal state, and seeing if any
            // further values lose support
            int var_number = undetermined_var_indices.size() - 1;
            for (auto layer = completed_layers.rbegin(); layer != completed_layers.rend() && next(layer) != completed_layers.rend();
                ++layer, --var_number) {
                set<vector<Integer>> reached;
                set<Integer> supported;
                for (const auto & [_, data] : *layer) {
                    for (const auto & [sums, val] : data->predecessors) {
                        reached.insert(sums);
                        supported.insert(val);
                    }
                }

                for (auto state_iter = next(layer)->begin(), state_iter_end = next(layer)->end(); state_iter != state_iter_end;) {
                    if (reached.contains(state_iter->first))
                        ++state_iter;
                    else {
                        if constexpr (doing_proof_)
                            if (state_iter->second->reif_flag)
                                logger->emit_rup_proof_line_under_reason(eager_reason(generic_reason(reason_variables), state),
                                    WPBSum{} + 1_i * ! *state_iter->second->reif_flag >= 1_i, ProofLevel::Temporary);
                        next(layer)->erase(state_iter++);
                    }
                }

                auto var = vars_including_assigned.at(undetermined_var_indices.at(var_number));
                for (auto val : state.each_value_mutable(var)) {
                    if (! supported.contains(val))
                        inference.infer(
                            logger, var != val, JustifyUsingRUP{hints::Knapsack{owner}}, eager_reason(generic_reason(reason_variables), state));
                }
            }
        }
    }

    auto knapsack(const State & state, ProofLogger * const logger, auto & inference, const ConstraintID & owner,
        const vector<vector<Integer>> & coeffs, const vector<IntegerVariableID> & vars, const vector<IntegerVariableID> & totals,
        const vector<pair<ProofLine, ProofLine>> & eqn_lines) -> PropagatorState
    {
        vector<size_t> undetermined_vars;
        vector<Integer> committed_sums(totals.size(), 0_i);
        for (const auto & [idx, v] : enumerate(vars)) {
            auto val = state.optional_single_value(v);
            if (! val)
                undetermined_vars.push_back(idx);
            else
                for (const auto & [x, _] : enumerate(committed_sums))
                    committed_sums.at(x) += *val * coeffs.at(x).at(idx);
        }

        if (undetermined_vars.empty()) {
            ReasonLiterals all_vars_assigned;
            for (auto & v : vars)
                all_vars_assigned.push_back(v == state(v));

            for (const auto & [x, t] : enumerate(totals)) {
                inference.infer(logger, totals.at(x) == committed_sums.at(x), JustifyUsingRUP{hints::Knapsack{owner}}, all_vars_assigned);
            }
        }

        for (const auto & [x, v] : enumerate(totals))
            inference.infer(logger, v >= committed_sums.at(x), JustifyUsingRUP{hints::Knapsack{owner}}, eager_reason(generic_reason(vars), state));

        vector<pair<Integer, Integer>> boundses;
        for (auto & t : totals)
            boundses.emplace_back(state.bounds(t));

        int temporary_proof_level = 0;
        if (logger && logger->get_assertion_level() == AssertionLevel::Off)
            temporary_proof_level = logger->temporary_proof_level();

        vector<IntegerVariableID> reason_variables;
        reason_variables.insert(reason_variables.end(), vars.begin(), vars.end());
        reason_variables.insert(reason_variables.end(), totals.begin(), totals.end());
        if (logger && logger->get_assertion_level() == AssertionLevel::Off)
            knapsack_gac<true>(
                state, logger, reason_variables, inference, owner, committed_sums, boundses, coeffs, totals, vars, undetermined_vars, eqn_lines);
        else
            knapsack_gac<false>(
                state, logger, reason_variables, inference, owner, committed_sums, boundses, coeffs, totals, vars, undetermined_vars, nullopt);

        if (logger && logger->get_assertion_level() == AssertionLevel::Off)
            logger->forget_proof_level(temporary_proof_level);

        return PropagatorState::Enable;
    }
}

auto Knapsack::prepare(Propagators &, State & initial_state, ProofModel * const optional_model) -> bool
{
    // The two strategies draw the same inferences and share this OPB encoding;
    // they differ only in the proof scaffolding, so each has its own three-phase
    // implementation over the same arguments. The shape of the arguments is
    // checked by the constructor for both (#1334); the checks on the initial
    // domains live in whichever one runs.
    //
    // The upfront strategy's static DAG holds every partial sum, and cannot be
    // built when they do not fit in an Integer. Without a proof to write the
    // per-call DP draws the same inferences, so that is used instead, rather
    // than letting a proof strategy change the answer
    // (dev_docs/integer-ranges.md). With a proof, the DAG's own flag rows would
    // need those sums, so the overflow stands.
    if (holds_alternative<proof_strategy::Upfront>(_proof_strategy) &&
        (optional_model || knapsack_upfront_partial_sums_fit(initial_state, _coeffs, _vars))) {
        _upfront = knapsack_upfront_prepare(initial_state, move(_coeffs), move(_vars), move(_totals));
        return true;
    }

    // The shape of the arguments was checked by the constructor.
    for (auto & v : _vars)
        if (initial_state.lower_bound(v) < 0_i)
            throw InvalidProblemDefinitionException{"can only support non-negative variables for knapsack"};

    for (auto & t : _totals)
        if (initial_state.lower_bound(t) < 0_i)
            throw InvalidProblemDefinitionException{"not sure what to do about negative permitted totals for knapsack"};

    return true;
}

auto Knapsack::define_proof_model(ProofModel & model, const State &) -> void
{
    if (_upfront) {
        knapsack_upfront_define_proof_model(model, constraint_id(), *_upfront);
        return;
    }

    for (const auto & [cc_idx, cc] : enumerate(_coeffs)) {
        WPBSum sum_eq;
        for (const auto & [idx, v] : enumerate(_vars))
            sum_eq += cc.at(idx) * v;
        // cake_pb_cp labels each row's totals equality @c[<id>][<row>_le]/[<row>_ge]:
        // the row index lives in the annotation tag, not the constraint name (a
        // name-embedded row could collide with a sibling constraint's name). Match
        // that so the propagator's pol steps, which cite these lines by label,
        // resolve against cake's OPB. The bodies are identical.
        auto [eq1, eq2] = model.add_labelled_constraint(
            constraint_id(), std::to_string(cc_idx) + "_le", std::to_string(cc_idx) + "_ge", sum_eq == 1_i * _totals.at(cc_idx));
        _eqns_lines.emplace_back(eq1, eq2);
    }
}

auto Knapsack::install_propagators(Propagators & propagators) -> void
{
    if (_upfront) {
        knapsack_upfront_install_propagators(propagators, constraint_id(), _upfront);
        return;
    }

    Triggers triggers;
    triggers.on_change = {_vars.begin(), _vars.end()};
    triggers.on_change.insert(triggers.on_change.end(), _totals.begin(), _totals.end());

    propagators.install(
        constraint_id(),
        [coeffs = _coeffs, vars = _vars, totals = _totals, eqns_lines = move(_eqns_lines), owner = constraint_id()](const State & state,
            auto & inference,
            ProofLogger * const logger) -> PropagatorState { return knapsack(state, logger, inference, owner, coeffs, vars, totals, eqns_lines); },
        triggers);
}

auto Knapsack::constraint_type() const -> std::string
{
    return "knapsack";
}

auto Knapsack::s_expr(const innards::ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();

    vector<SExpr> coeff_rows;
    for (const auto & cs : _coeffs) {
        vector<SExpr> row;
        for (const auto & c : cs)
            row.push_back(SExpr::atom(c.to_string()));
        coeff_rows.push_back(SExpr::list(move(row)));
    }

    vector<SExpr> vars;
    for (const auto & v : _vars)
        vars.push_back(tracker.s_expr_term_of(v));

    vector<SExpr> totals;
    for (const auto & t : _totals)
        totals.push_back(tracker.s_expr_term_of(t));

    return SExpr::list({SExpr::atom(as_string(_constraint_id)), SExpr::atom(constraint_type()), SExpr::list(move(coeff_rows)),
        SExpr::list(move(vars)), SExpr::list(move(totals))});
}
