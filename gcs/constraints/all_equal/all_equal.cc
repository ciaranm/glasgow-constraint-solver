#include <gcs/constraints/all_equal/all_equal.hh>
#include <gcs/constraints/all_equal/hints.hh>
#include <gcs/constraints/innards/justify_not_in_range.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/pol_builder.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/reason.hh>
#include <gcs/innards/s_expr.hh>
#include <gcs/innards/state.hh>

#include <map>
#include <memory>
#include <optional>
#include <sstream>
#include <utility>
#include <variant>
#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/ostream.h>
#endif

using namespace gcs;
using namespace gcs::innards;

using std::make_unique;
using std::map;
using std::move;
using std::nullopt;
using std::optional;
using std::pair;
using std::string;
using std::stringstream;
using std::to_string;
using std::unique_ptr;
using std::vector;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::print;
#else
using fmt::print;
#endif

namespace
{
    // Two positions over the same underlying variable, first < second.
    struct Repeat
    {
        ViewOfIntegerVariableID first_view, second_view;
        size_t first, second;
    };

    auto as_view(const IntegerVariableID & v) -> optional<ViewOfIntegerVariableID>
    {
        if (auto simple = std::get_if<SimpleIntegerVariableID>(&v))
            return ViewOfIntegerVariableID{*simple, false, 0_i};
        if (auto view = std::get_if<ViewOfIntegerVariableID>(&v))
            return *view;
        return nullopt;
    }

    // Equality decides any repeat outright. With the same sign, either the
    // offsets agree, and there is nothing to say, or they do not, and there is
    // no solution. With opposite signs, twice the variable is the difference of
    // the offsets.
    auto decide_repeat(const Repeat & repeat, const vector<pair<ProofLine, ProofLine>> & pair_lines, const ConstraintID & owner, auto & inference,
        ProofLogger * const logger) -> void
    {
        const auto & [first_view, second_view, first, second] = repeat;
        auto difference = second_view.then_add - first_view.then_add;
        auto var = first_view.actual_variable;

        // The pair equalities from first to second sum to one between the two
        // positions, in which everything between them cancels. The first half
        // of each says that second's value is no less than first's.
        auto sum_of_halves = [&](bool second_no_less) -> PolBuilder {
            PolBuilder pol;
            pol.enable_deview_mode(logger->names_and_ids_tracker());
            for (auto i = first; i < second; ++i)
                pol.add(second_no_less ? pair_lines.at(i).first : pair_lines.at(i).second);
            return pol;
        };

        if (first_view.negate_first == second_view.negate_first) {
            if (difference != 0_i)
                inference.contradiction(logger,
                    JustifyExplicitly{
                        [&](const ReasonLiterals &) -> void { sum_of_halves(difference < 0_i).emit(*logger, ProofLevel::Temporary); }, //
                        ThenRUP::Yes, hints::AllEqual{owner}},
                    NoReason{});
            return;
        }

        auto twice_var = first_view.negate_first ? -difference : difference;
        auto odd = twice_var % 2_i != 0_i;
        auto at_most = odd ? (twice_var - 1_i) / 2_i : twice_var / 2_i;
        auto at_least = odd ? at_most + 1_i : at_most;
        auto justify = [&](const ReasonLiterals &) -> void {
            auto & tracker = logger->names_and_ids_tracker();
            sum_of_halves(! first_view.negate_first)
                .divide_by(2_i)
                .add_for_literal(tracker, var >= at_most + 1_i)
                .saturate()
                .emit(*logger, ProofLevel::Temporary);
            sum_of_halves(first_view.negate_first)
                .divide_by(2_i)
                .add_for_literal(tracker, var < at_least)
                .saturate()
                .emit(*logger, ProofLevel::Temporary);
        };

        if (odd)
            inference.contradiction(logger, JustifyExplicitly{justify, ThenRUP::Yes, hints::AllEqual{owner}}, NoReason{});
        else
            inference.infer(logger, var == at_most, JustifyExplicitly{justify, ThenRUP::Yes, hints::AllEqual{owner}}, NoReason{});
    }
}

AllEqual::AllEqual(vector<IntegerVariableID> vars) : _vars(move(vars))
{
}

auto AllEqual::clone() const -> unique_ptr<Constraint>
{
    return make_unique<AllEqual>(_vars);
}

auto AllEqual::prepare(Propagators &, State &, ProofModel * const) -> bool
{
    return _vars.size() > 1;
}

auto AllEqual::define_proof_model(ProofModel & model, const State &) -> void
{
    // cake_pb_cp labels each consecutive-pair equality's two halves
    // @c[id][<i>le] (vars[i+1] - vars[i] >= 0) and @c[id][<i>ge]
    // (vars[i] - vars[i+1] >= 0). Match those so the encoding lines up with
    // cake's. The propagator justifies its prunings by RUP, and only a repeated
    // variable's initialiser cites these rows.
    for (size_t i = 0; i + 1 < _vars.size(); ++i)
        _pair_lines.push_back(model.add_labelled_constraint(
            _constraint_id, to_string(i) + "le", to_string(i) + "ge", WPBSum{} + 1_i * _vars[i] + -1_i * _vars[i + 1] == 0_i));
}

auto AllEqual::install_propagators(Propagators & propagators) -> void
{
    // Decide repeated variables once, and leave the propagator the first position
    // over each. Otherwise {x, x + 1} takes a call per value of x to fail, and
    // {x, c - x}, whose two positions can have the same bounds, does not
    // propagate that x is half of c (issue #1154).
    vector<IntegerVariableID> distinct;
    vector<Repeat> repeats;
    map<SimpleIntegerVariableID, size_t> first_position;
    for (size_t i = 0; i < _vars.size(); ++i) {
        if (auto view = as_view(_vars[i])) {
            auto [first, is_new] = first_position.emplace(view->actual_variable, i);
            if (! is_new) {
                repeats.push_back(Repeat{*as_view(_vars[first->second]), *view, first->second, i});
                continue;
            }
        }
        distinct.push_back(_vars[i]);
    }

    if (! repeats.empty())
        propagators.install_initialiser([repeats = move(repeats), pair_lines = move(_pair_lines), owner = constraint_id()](
                                            State &, auto & inference, ProofLogger * const logger) -> void {
            for (const auto & repeat : repeats)
                decide_repeat(repeat, pair_lines, owner, inference, logger);
        });

    if (distinct.size() < 2)
        return;

    Triggers triggers;
    triggers.on_change.insert(triggers.on_change.end(), distinct.begin(), distinct.end());

    propagators.install(
        constraint_id(),
        [vars = move(distinct), owner = constraint_id()](const State & state, auto & inference, ProofLogger * const logger) -> PropagatorState {
            auto n = vars.size();

            // Tighten each var to [lo, hi] where lo is the largest lower bound
            // and hi is the smallest upper bound across all vars. Use a fixed
            // witness var per direction so RUP only has to chain through the
            // OPB equalities.
            auto [lo, hi] = state.bounds(vars[0]);
            auto argmax_lo = vars[0];
            auto argmin_hi = vars[0];
            for (size_t i = 1; i < n; ++i) {
                auto [lbi, ubi] = state.bounds(vars[i]);
                if (lbi > lo) {
                    lo = lbi;
                    argmax_lo = vars[i];
                }
                if (ubi < hi) {
                    hi = ubi;
                    argmin_hi = vars[i];
                }
            }

            for (size_t i = 0; i < n; ++i) {
                if (state.lower_bound(vars[i]) < lo)
                    inference.infer_greater_than_or_equal(
                        logger, vars[i], lo, JustifyUsingRUP{hints::AllEqual{owner}}, ExplicitReason{ReasonLiterals{{argmax_lo >= lo}}});
                if (state.upper_bound(vars[i]) > hi)
                    inference.infer_less_than(
                        logger, vars[i], hi + 1_i, JustifyUsingRUP{hints::AllEqual{owner}}, ExplicitReason{ReasonLiterals{{argmin_hi <= hi}}});
            }

            // If any domain has holes, prune every var to the intersection of
            // all domains. Reason for "vars[i] != val" is "witness != val" for
            // any var whose domain doesn't contain val.
            bool any_holes = false;
            for (const auto & v : vars)
                if (state.domain_has_holes(v)) {
                    any_holes = true;
                    break;
                }

            if (any_holes) {
                // Snapshot every domain up front. The old code took `common` from
                // the state at the top of this block and then pruned against it, so
                // the removal set is the one the domains had on entry; recomputing
                // a domain mid-loop would use one this block has already shrunk and
                // could remove more. Snapshots keep the removals exactly what they
                // were.
                vector<IntervalSet<Integer>> domains;
                domains.reserve(n);
                for (const auto & v : vars)
                    domains.push_back(state.copy_of_values(v));

                auto common = domains[0];
                for (size_t i = 1; i < n; ++i)
                    common.intersect_with(domains[i]);

                // The values to remove were already computed as intervals and then
                // written out one at a time. What stopped that being a one-line
                // change is the *witness*: the reason names some variable whose
                // domain lacks the value, and because the difference is taken
                // against the intersection of every domain, which variable that is
                // can change part-way through an interval.
                //
                // So the difference is taken against one variable at a time
                // instead. Every range that yields against `vars[j]` has `vars[j]`
                // as a witness for the whole of it, by construction. Ranges already
                // accounted for are struck off as we go, so each is removed once
                // rather than once per variable that happens to witness it --- which
                // matters, since every emission writes a `cases` line.
                //
                // The union over j of (D_i minus D_j) is D_i minus the intersection
                // of the others, and that is D_i minus `common`, so the removal set
                // is exactly what it was.
                //
                // A range asserts order atoms and never bits, so it cannot cross
                // the model's bit-sum equality on its own, so the conclusion is one
                // `cases` step on vars[j]'s two bound atoms: in each branch the
                // bound crosses the equality against the negated conclusion, or
                // the reason's range literal is a clause with every literal
                // falsified. Same helper, and same argument, as equals.cc --- the model here is
                // a chain of consecutive-pair equalities, so for non-adjacent i and
                // j unit propagation walks the chain between them. Views are no
                // different: a view's range literals live on its own encoded
                // variable, which is the representation the chain equalities are
                // stated in.
                auto prune_range = [&](size_t i, size_t j, Integer l, Integer u) {
                    auto cases = case_variables_across_equality(vars[j], l, u);
                    inference.infer_not_in_range(logger, vars[i], l, u,
                        JustifyUsingCases{std::span<const ProofLiteralOrFlag>{cases}, hints::AllEqual{owner}},
                        ExplicitReason{ReasonLiterals{{not_in_range(vars[j], l, u)}}});
                };

                for (size_t i = 0; i < n; ++i) {
                    for (auto [l, u] : domains[i].each_interval_minus(common)) {
                        if (l == u) {
                            // A width-1 range literal *is* the eq atom -- the proof
                            // machinery never makes an interval of one -- so saying
                            // it that way is the same inference, and finding its
                            // witness is n in_domain checks against no set at all.
                            // Worth the branch: over holey domains most removed
                            // intervals are single values, and routing them through
                            // the interval path instead cost 2%.
                            IntegerVariableID witness = vars[0];
                            for (size_t j = 0; j < n; ++j)
                                if (! state.in_domain(vars[j], l)) {
                                    witness = vars[j];
                                    break;
                                }
                            inference.infer_not_equal(
                                logger, vars[i], l, JustifyUsingRUP{hints::AllEqual{owner}}, ExplicitReason{ReasonLiterals{{witness != l}}});
                            continue;
                        }

                        // Almost always one variable's hole explains the whole
                        // of a removed interval, and then there is nothing to
                        // split: a scan for a single covering witness is n
                        // merge-walks with no allocation, where building the
                        // leftover set to subtract from costs one whatever
                        // happens. Measured: with the splitting machinery run
                        // unconditionally this was 2% slower on a search over
                        // holey domains, and the fast path takes that back.
                        IntervalSet<Integer> range{l, u};
                        auto witness = n;
                        for (size_t j = 0; j < n; ++j)
                            if (j != i && ! domains[j].contains_any_of(range)) {
                                witness = j;
                                break;
                            }

                        if (witness != n) {
                            prune_range(i, witness, l, u);
                            continue;
                        }

                        // Mixed: different parts of this interval are missing
                        // from different variables, which is the whole reason
                        // the per-value form needed a witness lookup per value.
                        // Take the difference against one variable at a time and
                        // strike off what it accounts for, so each part is
                        // removed once rather than once per variable that
                        // witnesses it --- every emission carries two lemmas.
                        IntervalSet<Integer> todo{l, u};
                        for (size_t j = 0; j < n && ! todo.empty(); ++j) {
                            if (j == i)
                                continue;

                            // Collected before erasing: each_interval_minus()
                            // borrows `todo`, which must not be modified while
                            // the generator is live.
                            vector<pair<Integer, Integer>> witnessed;
                            for (auto [wl, wu] : todo.each_interval_minus(domains[j]))
                                witnessed.emplace_back(wl, wu);

                            for (auto [wl, wu] : witnessed) {
                                todo.erase_range(wl, wu);
                                prune_range(i, j, wl, wu);
                            }
                        }
                    }
                }
            }

            // Entailed once the entry bounds meet: the bounds pass has just
            // pinned every var to lo (or contradicted), so further calls have
            // nothing to do. Testing whether vars[0] is single-valued after the
            // passes would not do (issue #1153): either pass can fix vars[0]
            // part-way through while other vars keep values unequal to it, and
            // disabling then would never compare them again.
            if (lo == hi)
                return PropagatorState::DisableUntilBacktrack;

            return PropagatorState::Enable;
        },
        triggers);
}

auto AllEqual::constraint_type() const -> std::string
{
    return "all_equal";
}

auto AllEqual::s_expr(const ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();
    std::vector<SExpr> vars;
    for (const auto & v : _vars)
        vars.push_back(tracker.s_expr_term_of(v));
    return SExpr::list({SExpr::atom(as_string(_constraint_id)), SExpr::atom(constraint_type()), SExpr::list(std::move(vars))});
}
