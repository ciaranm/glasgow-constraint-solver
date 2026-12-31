#include <gcs/constraints/increasing/hints.hh>
#include <gcs/constraints/increasing/increasing.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/pol_builder.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/s_expr.hh>
#include <gcs/innards/state.hh>

#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/ostream.h>
#endif

#include <algorithm>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <utility>
#include <variant>

using namespace gcs;
using namespace gcs::innards;

using std::make_unique;
using std::map;
using std::move;
using std::nullopt;
using std::optional;
using std::string;
using std::stringstream;
using std::to_string;
using std::unique_ptr;
using std::vector;
using std::ranges::reverse;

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

    // The repeats that matter. Each position is compared with the latest earlier
    // one over the same variable of each sign. Any other pair says no more than
    // these do together, because the offsets less the accumulated steps have to
    // be nondecreasing along the positions of either sign.
    auto find_repeats(const vector<IntegerVariableID> & vars) -> vector<Repeat>
    {
        struct Latest
        {
            optional<size_t> plain, negated;
        };

        vector<Repeat> result;
        map<SimpleIntegerVariableID, Latest> latest;
        for (size_t i = 0; i < vars.size(); ++i)
            if (auto view = as_view(vars[i])) {
                auto & [plain, negated] = latest[view->actual_variable];
                for (const auto & earlier : {plain, negated})
                    if (earlier)
                        result.push_back(Repeat{*as_view(vars[*earlier]), *view, *earlier, i});
                (view->negate_first ? negated : plain) = i;
            }
        return result;
    }

    // The rows from first to second sum to "first's value plus the accumulated
    // steps is at most second's". With the same sign the variable cancels, and
    // that either holds or cannot. With opposite signs it bounds the variable.
    auto settle_repeat(const Repeat & repeat, Integer step, const vector<ProofLine> & pair_lines, const ConstraintID & owner, auto & inference,
        ProofLogger * const logger) -> void
    {
        const auto & [first_view, second_view, first, second] = repeat;
        auto slack = second_view.then_add - first_view.then_add - step * Integer(static_cast<long long>(second - first));

        auto sum_of_rows = [&]() -> PolBuilder {
            PolBuilder pol;
            pol.enable_deview_mode(logger->names_and_ids_tracker());
            for (auto i = first; i < second; ++i)
                pol.add(pair_lines.at(i));
            return pol;
        };

        if (first_view.negate_first == second_view.negate_first) {
            if (slack < 0_i)
                inference.contradiction(logger,
                    JustifyExplicitly{[&](const ReasonLiterals &) -> void { sum_of_rows().emit(*logger, ProofLevel::Temporary); }, //
                        ThenRUP::Yes, hints::Increasing{owner}},
                    NoReason{});
            return;
        }

        // Twice the variable, negated if first is, is at most the slack.
        auto var = first_view.actual_variable;
        auto half_slack = (slack - (slack % 2_i != 0_i && slack < 0_i ? 1_i : 0_i)) / 2_i;
        auto bound = first_view.negate_first ? var >= -half_slack : var < half_slack + 1_i;
        inference.infer(logger, bound,
            JustifyExplicitly{[&](const ReasonLiterals &) -> void {
                                  sum_of_rows()
                                      .divide_by(2_i)
                                      .add_for_literal(logger->names_and_ids_tracker(), ! bound)
                                      .saturate()
                                      .emit(*logger, ProofLevel::Temporary);
                              },
                ThenRUP::Yes, hints::Increasing{owner}},
            NoReason{});
    }
}

IncreasingChain::IncreasingChain(vector<IntegerVariableID> vars, bool strict, bool descending) :
    _vars(move(vars)), _strict(strict), _descending(descending)
{
}

auto IncreasingChain::clone() const -> unique_ptr<Constraint>
{
    return make_unique<IncreasingChain>(_vars, _strict, _descending);
}

auto IncreasingChain::prepare(Propagators &, State &, ProofModel * const) -> bool
{
    // Reverse for descending so the rest of install is single-direction.
    _ordered_vars = move(_vars);
    if (_descending)
        reverse(_ordered_vars);

    return _ordered_vars.size() > 1;
}

auto IncreasingChain::define_proof_model(ProofModel & model, const State &) -> void
{
    // cake_pb_cp labels the row between vars[i] and vars[i + 1] @c[id][i], in
    // the order the constraint was posted. Match that, so a descending chain's
    // rows are written last first.
    auto offset = _strict ? -1_i : 0_i;
    auto number_of_pairs = _ordered_vars.size() - 1;
    for (size_t posted = 0; posted < number_of_pairs; ++posted) {
        auto i = _descending ? number_of_pairs - 1 - posted : posted;
        _pair_lines.push_back(model.add_labelled_constraint(
            _constraint_id, to_string(posted), WPBSum{} + 1_i * _ordered_vars[i] + -1_i * _ordered_vars[i + 1] <= offset));
    }
    if (_descending)
        reverse(_pair_lines);
}

auto IncreasingChain::install_propagators(Propagators & propagators) -> void
{
    auto step = _strict ? 1_i : 0_i;

    // The sweeps see a repeated variable as two variables. Without this,
    // StrictlyIncreasing{x, x} takes a call for every two values of x to fail,
    // and Increasing{x, c - x} does not propagate that x is at most half of c
    // (issue #1144).
    if (auto repeats = find_repeats(_ordered_vars); ! repeats.empty())
        propagators.install_initialiser([repeats = move(repeats), step, pair_lines = move(_pair_lines), owner = constraint_id()](
                                            State &, auto & inference, ProofLogger * const logger) -> void {
            for (const auto & repeat : repeats)
                settle_repeat(repeat, step, pair_lines, owner, inference, logger);
        });

    Triggers triggers;
    triggers.on_bounds.insert(triggers.on_bounds.end(), _ordered_vars.begin(), _ordered_vars.end());

    propagators.install(
        constraint_id(),
        [vars = move(_ordered_vars), step, owner = constraint_id()](
            const State & state, auto & inference, ProofLogger * const logger) -> PropagatorState {
            auto n = vars.size();

            // Forward sweep: lb(vars[i]) >= lb(vars[i-1]) + step.
            auto prev_lb = state.bounds(vars[0]).first;
            for (size_t i = 1; i < n; ++i) {
                auto needed = prev_lb + step;
                auto cur_lb = state.bounds(vars[i]).first;
                if (needed > cur_lb) {
                    auto reason_lb = prev_lb;
                    inference.infer_greater_than_or_equal(logger, vars[i], needed, JustifyUsingRUP{hints::Increasing{owner}},
                        ExplicitReason{ReasonLiterals{{vars[i - 1] >= reason_lb}}});
                    prev_lb = needed;
                }
                else {
                    prev_lb = cur_lb;
                }
            }

            // Backward sweep: ub(vars[i]) <= ub(vars[i+1]) - step.
            auto prev_ub = state.bounds(vars[n - 1]).second;
            for (size_t k = 0; k + 1 < n; ++k) {
                auto i = n - 2 - k;
                auto needed = prev_ub - step;
                auto cur_ub = state.bounds(vars[i]).second;
                if (needed < cur_ub) {
                    auto reason_ub = prev_ub;
                    inference.infer_less_than(logger, vars[i], needed + 1_i, JustifyUsingRUP{hints::Increasing{owner}},
                        ExplicitReason{ReasonLiterals{{vars[i + 1] <= reason_ub}}});
                    prev_ub = needed;
                }
                else {
                    prev_ub = cur_ub;
                }
            }

            // Entailment: every adjacent pair is already separated by at least step.
            bool entailed = true;
            for (size_t i = 0; i + 1 < n; ++i) {
                if (state.bounds(vars[i]).second + step > state.bounds(vars[i + 1]).first) {
                    entailed = false;
                    break;
                }
            }
            return entailed ? PropagatorState::DisableUntilBacktrack : PropagatorState::Enable;
        },
        triggers);
}

auto IncreasingChain::constraint_type() const -> std::string
{
    return _strict ? (_descending ? "strictly_decreasing" : "strictly_increasing") : (_descending ? "decreasing" : "increasing");
}

auto IncreasingChain::s_expr(const ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();

    std::vector<SExpr> vars;
    for (const auto & v : _vars)
        vars.push_back(tracker.s_expr_term_of(v));
    return SExpr::list({SExpr::atom(as_string(_constraint_id)), SExpr::atom(constraint_type()), SExpr::list(std::move(vars))});
}
