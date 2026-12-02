#include <gcs/constraints/comparison.hh>
#include <gcs/constraints/innards/justify_not_in_range.hh>
#include <gcs/constraints/min_max/hints.hh>
#include <gcs/constraints/min_max/min_max.hh>
#include <gcs/exception.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/case_variables.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/s_expr.hh>

#include <util/enumerate.hh>

#include <gch/small_vector.hpp>

#include <sstream>

#include <algorithm>
#include <sstream>
#include <string>
#include <type_traits>

using namespace gcs;
using namespace gcs::innards;

using std::nullopt;
using std::optional;
using std::pair;
using std::string;
using std::stringstream;
using std::unique_ptr;
using std::vector;

ArrayMinMax::ArrayMinMax(vector<IntegerVariableID> vars, const IntegerVariableID result, bool min) : _vars(move(vars)), _result(result), _min(min)
{
}

auto ArrayMinMax::clone() const -> unique_ptr<Constraint>
{
    return make_unique<ArrayMinMax>(_vars, _result, _min);
}

auto ArrayMinMax::prepare(Propagators &, State &, ProofModel * const) -> bool
{
    if (_vars.empty())
        throw InvalidProblemDefinitionException{"not sure how min and max are defined over an empty array"};
    return true;
}

auto ArrayMinMax::define_proof_model(ProofModel & model, const State &) -> void
{
    // (for min) each var >= result, i.e. var - result >= 0
    for (const auto & v : _vars) {
        model.add_constraint(WPBSum{} + (_min ? 1_i : -1_i) * v + (_min ? -1_i : 1_i) * _result >= 0_i, nullopt);
    }

    WPBSum al1_selector;

    // (for min) f_i <-> var[i] <= result, i.e. var - result <= 0. Name the
    // selector x[id][i] (the position-indexed two-level form) so it matches
    // cake_pb_cp's per-value selector by name -- the propagator's RUP steps
    // reference it, so workflow-2 enumeration needs the names to agree.
    for (const auto & [id, var] : enumerate(_vars)) {
        auto selector = model.create_proof_flag(_constraint_id, std::vector<long long>{static_cast<long long>(id)});
        _selectors.push_back(selector);
        model.add_constraint(WPBSum{} + (_min ? 1_i : -1_i) * var + (_min ? -1_i : 1_i) * _result <= 0_i, {{selector}});
        model.add_constraint(WPBSum{} + (_min ? 1_i : -1_i) * var + (_min ? -1_i : 1_i) * _result >= 1_i, {{! selector}});
        al1_selector += 1_i * selector;
    }

    // sum f_i >= 1
    model.add_constraint(al1_selector >= 1_i);
}

auto ArrayMinMax::install_propagators(Propagators & propagators) -> void
{
    Triggers triggers{.on_change = {_result}};
    for (const auto & v : _vars)
        triggers.on_change.emplace_back(v);

    propagators.install(
        constraint_id(),
        [vars = _vars, result = _result, min = _min, selectors = _selectors, owner = constraint_id()](
            const State & state, auto & inference, ProofLogger * const logger) -> PropagatorState {
            // result <= upper bound of each vars
            for (auto & var : vars) {
                auto var_bounds = state.bounds(var);
                if (min)
                    inference.infer_less_than(logger, result, var_bounds.second + 1_i, JustifyUsingRUP{hints::MinMax{owner}},
                        ExplicitReason{ReasonLiterals{{var <= var_bounds.second}}});
                else
                    inference.infer_greater_than_or_equal(logger, result, var_bounds.first, JustifyUsingRUP{hints::MinMax{owner}},
                        ExplicitReason{ReasonLiterals{{var >= var_bounds.first}}});
            }

            // each var >= result
            auto result_bounds = state.bounds(result);
            for (auto & var : vars) {
                if (min)
                    inference.infer_greater_than_or_equal(logger, var, result_bounds.first, JustifyUsingRUP{hints::MinMax{owner}},
                        ExplicitReason{ReasonLiterals{{result >= result_bounds.first}}});
                else
                    inference.infer_less_than(logger, var, state.upper_bound(result) + 1_i, JustifyUsingRUP{hints::MinMax{owner}},
                        ExplicitReason{ReasonLiterals{{result <= result_bounds.second}}});
            }

            // result in union(vars)
            //
            // Interval-level. The values to remove are result's domain minus
            // the union of the vars' domains, which is a handful of ranges
            // however wide the domains are; per value it was O(|D(result)|) even
            // when it removed nothing, and this loop is also the only thing that
            // bounds result from the loose side, so on a domainless FlatZinc
            // objective it had 9.2x10^18 values to get through and never returned
            // (issue #815).
            //
            // The removals are identical either way -- a value survives iff some
            // var holds it -- so the search does not change, only how many
            // inferences it takes to get there.
            //
            // A view operand is no different, for the same reason as the
            // single-support range path below: a registered view owns its range
            // literals over its own encoded variable, and that is also the
            // representation the model states these rows in, so the two bound
            // lemmas cross on the view's own encoding rather than having to reach
            // the underlying one.
            //
            // When result shares a variable with an entry through a view (say
            // result is z and an entry is z - 1), removing a value from result
            // also removes one from that entry, so the union this computed can
            // be stale by the time it finishes. That is why it is a lambda: see
            // the support scan below.
            //
            // The first few var intervals are erased from a copy of result's
            // domain one at a time, which is cheapest for the usual handful,
            // and stops copying vars as soon as nothing is left unsupported. But
            // those erases rescan the copy and split it as they go, so a var
            // with K separated values made K erases over a copy growing to K
            // intervals, Θ(K²) (#1190). So past the first merge_from_pieces
            // intervals the rest are only gathered, and taken out by a merge:
            // sorted and coalesced into their union, which result's remaining
            // domain is then reduced by in one pass, O(E log E + I) for E var
            // intervals and I in result. Either way it is the same set of
            // values, so the same ranges are removed, in the same order.
            static constexpr std::size_t merge_from_pieces = 16;
            auto remove_values_no_var_holds = [&]() {
                auto unsupported = state.copy_of_values(result);
                gch::small_vector<pair<Integer, Integer>, merge_from_pieces> gathered;
                std::size_t pieces = 0;
                for (const auto & var : vars) {
                    if (unsupported.empty())
                        break;
                    // Walked with for_each_interval(), which needs no coroutine
                    // frame: an each_interval() generator here cost about 1% of
                    // the instructions of a min/max enumeration (as in In's step 1,
                    // #1162). The copy stays a named local, which each_interval()
                    // would need (a temporary's generator dangles, reads garbage
                    // intervals, and so removes supported values from the result:
                    // lost solutions, not merely lost pruning).
                    auto var_values = state.copy_of_values(var);
                    var_values.for_each_interval([&](Integer lo, Integer hi) {
                        if (pieces++ < merge_from_pieces)
                            unsupported.erase_range(lo, hi);
                        else
                            gathered.emplace_back(lo, hi);
                    });
                }

                if (! gathered.empty()) {
                    std::sort(gathered.begin(), gathered.end());
                    IntervalSet<Integer> held;
                    for (std::size_t i = 0; i < gathered.size();) {
                        auto [lo, hi] = gathered[i];
                        for (++i; i < gathered.size() && gathered[i].first <= hi + 1_i; ++i)
                            hi = std::max(hi, gathered[i].second);
                        held.insert_at_end(lo, hi);
                    }
                    auto remaining = std::move(unsupported);
                    unsupported = IntervalSet<Integer>{};
                    for (auto [lo, hi] : remaining.each_interval_minus(held))
                        unsupported.insert_at_end(lo, hi);
                }

                for (auto [lo, hi] : unsupported.each_interval()) {
                    ReasonLiterals reason;
                    for (auto & var : vars)
                        reason.emplace_back(not_in_range(var, lo, hi));

                    inference.infer_not_in_range(logger, result, lo, hi,
                        JustifyExplicitly{
                            WithAbbreviatedReason{[logger, result, min, lo = lo, hi = hi, &vars, &selectors](const ReasonLiterals & reason) {
                                // The range conclusion cannot be RUPped on its own, and
                                // not for the reason the per-value form gets away with.
                                // Negating the conclusion is fine: two opposing bounds on
                                // result do contradict through the bit rows. It is the
                                // *reason* that blocks it -- "var not in [lo, hi]" is the
                                // disjunction ~ge(lo) \/ ge(hi+1), and RUP cannot case
                                // split. (The per-value form never meets this, because
                                // result = val pins every bit of result and so pins var's
                                // too, deciding both halves at once.)
                                //
                                // So each half is restated as a clause the checker can
                                // unit propagate. One of the two crosses the half-reified
                                // row and carries the selector with it; the other crosses
                                // the unconditional row and does not. For max the model is
                                // result >= var_i always and result <= var_i under f_i, so
                                // it is the lower lemma that needs f_i; for min it is the
                                // upper one. With both in the database the conclusion is
                                // plain propagation: under the reason and result in
                                // [lo, hi], each pair of lemmas propagates ~f_i, and al1
                                // then fails. The `cases` line below states that split
                                // over the selectors explicitly, but RUP alone would
                                // also accept the conclusion here.
                                for (const auto & [idx, var] : enumerate(vars)) {
                                    auto lower = WPBSum{} + 1_i * (result < lo) + 1_i * (var >= lo);
                                    auto upper = WPBSum{} + 1_i * (var < hi + 1_i) + 1_i * (result >= hi + 1_i);
                                    if (min)
                                        upper += 1_i * ! selectors.at(idx);
                                    else
                                        lower += 1_i * ! selectors.at(idx);

                                    logger->emit_rup_proof_line_under_reason(reason, move(lower) >= 1_i, ProofLevel::Temporary);
                                    logger->emit_rup_proof_line_under_reason(reason, move(upper) >= 1_i, ProofLevel::Temporary);
                                }
                                logger->emit_cases_proof_line_under_reason(
                                    reason, WPBSum{} + 1_i * not_in_range(result, lo, hi) >= 1_i, selectors, ProofLevel::Temporary);
                            }},
                            ThenRUP::Yes, hints::MinMax{owner}},
                        ExplicitReason{reason});
                }
            };
            remove_values_no_var_holds();

            // is there more than one variable that can support the values in result?
            optional<IntegerVariableID> support_1, support_2;
            for (auto & var : vars) {
                if (state.domains_intersect(var, result)) {
                    if (! support_1)
                        support_1 = var;
                    else {
                        support_2 = var;
                        break;
                    }
                }
            }

            if (! support_1) {
                // Only reachable when result shares a variable with an entry
                // through a view: the union pass's removals from result then
                // shrank that entry too, until no entry meets what is left of
                // result. (Without such sharing, every value the pass leaves
                // in result is held by some entry.) The state is infeasible,
                // so fail here: a second union pass now finds every value of
                // result unheld, and its last removal empties result, which
                // throws, justified exactly as any other union removal is.
                remove_values_no_var_holds();
                throw UnexpectedException{"union pass did not wipe out result, bug in MinMaxArray propagator"};
            }
            else if (! support_2) {
                // no, there's only a single var left that has any intersection with result. so, that
                // variable has to lose any values not present in result.
                // generic_reason over result stays declarative; the per-var support
                // literals are the explicit extra, and the whole O(vars x dom(result))
                // base is assembled only when a reason will be read.
                bool want_reason = inference.want_reasons();
                Reason reason;
                if (want_reason) {
                    ReasonLiterals extra;
                    for (auto & var : vars) {
                        if (var == *support_1)
                            continue;
                        for (const auto & val : state.each_value_immutable(result))
                            extra.emplace_back(var != val);
                    }
                    reason = with_extra(generic_reason(vector{result}), std::move(extra));
                }

                auto support_1_set = state.copy_of_values(*support_1);
                auto result_set = state.copy_of_values(result);

                // The selector can only be true for the supporting variable: every other var
                // is missing all of result's values, so its model selector must be false. This
                // is value-independent, so the range path emits it once per interval rather
                // than once per removed value.
                //
                // It walks result_set, the domain the reason's extra literals were built
                // from, not result's live domain: the tracker runs a justification after
                // its inference, and when support_1 shares a variable with result through
                // a view, that inference has already removed values from result, whose
                // lemmas the bridge below still needs. A value an earlier interval's
                // removal took out of result is harmless here, since its var != val
                // literal is still in the reason.
                //
                // Each is a `cases` on the value result takes from result_set: under
                // each, var's selector would make var that value, which the reason
                // says it lacks.
                auto rule_out_other_selectors = [&](const ReasonLiterals & reason) {
                    auto result_values = case_variables_over_values(result, result_set.each());
                    for (const auto & [idx, var] : enumerate(vars))
                        if (var != *support_1)
                            logger->emit_cases_proof_line_under_reason(
                                reason, WPBSum{} + (1_i * ! selectors.at(idx)) >= 1_i, result_values, ProofLevel::Temporary);
                };

                // Each contiguous removed interval is a single ~[support_1 in lo..hi]
                // conclusion. With the other selectors ruled out, al1 forces support_1's
                // selector true, so the model pins support_1 == result; one `cases` step on
                // result's two bound atoms then bridges its absence from [lo, hi] across that
                // equality, exactly as in equals.cc (the range literal asserts order atoms,
                // never bits, so the conclusion is not RUP without the split). A view operand is no different:
                // its range literals live on its own encoded variable, which is also what
                // the model states the selector-pinned equality in.
                for (auto [lo, hi] : support_1_set.each_interval_minus(result_set)) {
                    // The support reason is the base reason plus the just-excluded
                    // interval; with_extra copies the base, so each interval gets a
                    // fresh reason rather than an accumulating literal.
                    auto justify = [&, lo = lo, hi = hi](const ReasonLiterals & reason) {
                        rule_out_other_selectors(reason);
                        logger->emit_cases_proof_line_under_reason(reason, WPBSum{} + 1_i * ! in_range(IntegerVariableID{*support_1}, lo, hi) >= 1_i,
                            case_variables_across_equality(result, lo, hi), ProofLevel::Temporary);
                    };
                    inference.infer_not_in_range(logger, *support_1, lo, hi,
                        JustifyExplicitly{WithAbbreviatedReason{justify}, ThenRUP::Yes, hints::MinMax{owner}},
                        want_reason ? with_extra(reason, ReasonLiterals{not_in_range(result, lo, hi)}) : Reason{});
                }
            }

            // Full GAC on the array variables. The rules above keep every var
            // within result's bounds and every result value reachable as the
            // extremum, but a var can still hold an interior value that can be
            // neither the extremum itself nor sit under an extremum that some
            // *other* var provides. For Max, value v of var_i is supported iff
            // either v is itself a feasible result (v in D(result), and every
            // other var can be <= v, i.e. v >= the largest other lower bound),
            // or some other var can provide a larger result value (an r in
            // D(result), r > v, reachable by another var that can also sit at or
            // above the largest other lower bound). Min is the mirror image.
            //
            // Proof of var_i != v: the result-bound rule above already left
            // D(result) inside [max lower bound, +inf), so every result value r
            // strictly past v has r >= L_{-i}; by other_extreme's definition no
            // *other* var can then equal r, and var_i = v can't either, so the
            // al1 "result is one of the values" selector constraint is violated.
            // Ruling out every such r forces result onto the wrong side of v,
            // contradicting result >= var_i (for Max). A pure selector argument,
            // no cross-variable bound reasoning needed.
            {
                vector<IntegerVariableID> scope = vars;
                scope.push_back(result);
                for (const auto & [i, var_i] : enumerate(vars)) {
                    optional<Integer> others_limit; // max: largest other lower bound; min: smallest other upper bound
                    for (const auto & [k, var_k] : enumerate(vars)) {
                        if (k == i)
                            continue;
                        auto bk = state.bounds(var_k);
                        auto lim = min ? bk.second : bk.first;
                        others_limit = ! others_limit ? lim : (min ? std::min(*others_limit, lim) : std::max(*others_limit, lim));
                    }
                    optional<Integer> other_extreme; // extremal result value some other var can provide
                    for (auto r : state.each_value_immutable(result)) {
                        if (others_limit && (min ? r > *others_limit : r < *others_limit))
                            continue;
                        bool other_has = false;
                        for (const auto & [k, var_k] : enumerate(vars))
                            if (k != i && state.in_domain(var_k, r)) {
                                other_has = true;
                                break;
                            }
                        if (other_has)
                            other_extreme = ! other_extreme ? r : (min ? std::min(*other_extreme, r) : std::max(*other_extreme, r));
                    }
                    for (auto v : state.each_value_mutable(var_i)) {
                        bool supported_as_extreme = state.in_domain(result, v) && (! others_limit || (min ? v <= *others_limit : v >= *others_limit));
                        bool supported_under_other = other_extreme && (min ? v > *other_extreme : v < *other_extreme);
                        if (! supported_as_extreme && ! supported_under_other) {
                            // The justification needs result's values as they were
                            // before this inference, but the tracker runs it after:
                            // when var_i shares a variable with result through a
                            // view, removing v from var_i has already removed a
                            // value from result, and that value's lemmas are needed.
                            // So copy the domain first. Only the justification reads
                            // the copy, so it is taken only when one will run, and
                            // it costs one step per interval of result, less than
                            // the justification's own walk over result's values.
                            // The if constexpr keeps it out of the proofs-off
                            // instantiation altogether, so a run without proofs
                            // does not even test logger here.
                            IntervalSet<Integer> result_before;
                            if constexpr (std::remove_cvref_t<decltype(inference)>::materialises_reasons)
                                if (logger)
                                    result_before = state.copy_of_values(result);
                            auto justf = [&, var_i = var_i, v = v](const ReasonLiterals & reason) {
                                for (auto r : result_before.each()) {
                                    if (min ? r >= v : r <= v)
                                        continue;
                                    // if var_i = v and result = r, no var can equal result, so
                                    // every selector is ruled out, breaking al1
                                    logger->emit_cases_proof_line_under_reason(
                                        reason, WPBSum{} + 1_i * (var_i != v) + 1_i * (result != r) >= 1_i, selectors, ProofLevel::Temporary);
                                }
                            };
                            inference.infer_not_equal(logger, var_i, v,
                                JustifyExplicitly{WithAbbreviatedReason{justf}, ThenRUP::Yes, hints::MinMax{owner}}, generic_reason(scope));
                        }
                    }
                }
            }

            return PropagatorState::Enable;
        },
        triggers);
}

auto ArrayMinMax::constraint_type() const -> std::string
{
    return _min ? "array_min" : "array_max";
}

auto ArrayMinMax::s_expr(const innards::ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();
    std::vector<SExpr> vars;
    for (const auto & v : _vars)
        vars.push_back(tracker.s_expr_term_of(v));
    // cake_pb_cp's array aggregate keyword is array_min / array_max with shape
    // (id array_min (Xs) Y); a bare min / max is its *binary* op (X op Y = Z).
    return SExpr::list(
        {SExpr::atom(as_string(_constraint_id)), SExpr::atom(constraint_type()), SExpr::list(std::move(vars)), tracker.s_expr_term_of(_result)});
}

Min::Min(const IntegerVariableID v1, const IntegerVariableID v2, const IntegerVariableID result) : ArrayMinMax({v1, v2}, result, true)
{
}

Max::Max(const IntegerVariableID v1, const IntegerVariableID v2, const IntegerVariableID result) : ArrayMinMax({v1, v2}, result, false)
{
}

ArrayMin::ArrayMin(vector<IntegerVariableID> vars, const IntegerVariableID result) : ArrayMinMax(move(vars), result, true)
{
}

ArrayMax::ArrayMax(vector<IntegerVariableID> vars, const IntegerVariableID result) : ArrayMinMax(move(vars), result, false)
{
}
