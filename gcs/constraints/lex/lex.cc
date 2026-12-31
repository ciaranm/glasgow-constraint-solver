#include <gcs/constraints/innards/reified_dispatcher.hh>
#include <gcs/constraints/innards/require_bounded.hh>
#include <gcs/constraints/lex/hints.hh>
#include <gcs/constraints/lex/lex.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/proofs/reification.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/reason.hh>
#include <gcs/innards/s_expr.hh>
#include <gcs/innards/state.hh>

#include <util/overloaded.hh>

#include <algorithm>
#include <memory>
#include <optional>
#include <span>
#include <sstream>
#include <utility>
#include <variant>
#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <format>
#else
#include <fmt/core.h>
#include <fmt/ostream.h>
#endif

using std::any_cast;
using std::get;
using std::make_shared;
using std::min;
using std::move;
using std::nullopt;
using std::optional;
using std::shared_ptr;
using std::size_t;
using std::span;
using std::string;
using std::stringstream;
using std::unique_ptr;
using std::vector;
using std::visit;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::format;
using std::print;
#else
using fmt::format;
using fmt::print;
#endif

using namespace gcs;
using namespace gcs::innards;

namespace
{
    struct LexState
    {
        size_t alpha = 0;
    };

    // Can this pair only be equal? Either both are fixed to one value, or they are
    // the same variable, whose decision row then reads x - x >= 1 and so rules
    // its decision flag out with no help from the bounds.
    auto must_be_equal(const State & state, const IntegerVariableID & a, const IntegerVariableID & b) -> bool
    {
        if (a == b)
            return true;
        auto ba = state.bounds(a), bb = state.bounds(b);
        return ba.first == ba.second && bb.first == bb.second && ba.first == bb.first;
    }

    // One propagation pass enforcing vars_1 (>|>=)_lex vars_2. This is the
    // forward direction from the propagator's point of view; for backward
    // (negation) propagation, callers swap vars_1/vars_2 and flip or_equal.
    //
    // Standard lex semantics on unequal lengths: when the common prefix is
    // entirely equal, the longer array is the greater one. So a fully-equal
    // common prefix satisfies the constraint iff vars_1 is strictly longer,
    // or (it's non-strict and the lengths are equal). That combined
    // condition is captured by `equal_prefix_satisfies`, which replaces
    // `or_equal` at every decision point that asks "is prefix_equal[n] alone
    // enough?".
    auto run_lex_pass(const State & state, auto & inference, ProofLogger * const logger, const vector<IntegerVariableID> & vars_1,
        const vector<IntegerVariableID> & vars_2, const ReasonVars & all_vars, bool or_equal,
        const shared_ptr<vector<optional<ProofFlag>>> & prefix_equal_flags, const shared_ptr<vector<ProofFlag>> & decision_at_flags,
        const Literal & cond, ConstraintStateHandle state_handle, const ConstraintID & owner) -> PropagatorState
    {
        auto n1 = vars_1.size();
        auto n2 = vars_2.size();
        auto n = min(n1, n2);
        bool equal_prefix_satisfies = (n1 > n2) || (or_equal && n1 == n2);

        auto & lex_state = any_cast<LexState &>(state.get_constraint_state(state_handle));
        auto alpha = lex_state.alpha;

        // Advance alpha through any newly-forced-equal positions. No
        // inferences happen here: those positions had vars_1[k] = vars_2[k]
        // forced by a prior call (or by branching), or hold one variable
        // twice, so the bounds in the reason and the encoding already imply
        // ~decision_at[k] for all k < alpha.
        while (alpha < n && must_be_equal(state, vars_1[alpha], vars_2[alpha]))
            ++alpha;

        // Every variable's bounds, and cond. all_vars is vars_1 then vars_2,
        // built once at install. The reason is deferred, so it is
        // materialised only at an inference, against the state then, and not
        // built at all when no proof will read it (#1141).
        auto reason = inference.want_reasons() ? with_extra(Reason{BothBoundsReasonOver{all_vars}}, optional<Literal>{cond}) : Reason{};

        // Walking off the end means all common-prefix positions are forced
        // equal. Whether that satisfies the constraint depends on
        // equal_prefix_satisfies: non-strict same-length is satisfied,
        // and vars_1-strictly-longer is satisfied (longer wins). Otherwise
        // (strict same-length, or vars_1-shorter) it's infeasible.
        if (alpha == n) {
            lex_state.alpha = alpha;
            if (equal_prefix_satisfies)
                return PropagatorState::DisableUntilBacktrack;

            // contradiction by case analysis over the per-position decision selectors:
            // each individual decision is ruled out here, and the model's at-least-one
            // (a decision somewhere, or the equal-prefix flag) handles the all-false case.
            // The selectors are proof-model flags, so only dereference when proving.
            inference.contradiction(
                logger, JustifyUsingCases{logger ? span<const ProofFlag>{*decision_at_flags} : span<const ProofFlag>{}, hints::Lex{owner}}, reason);
        }

        bool strict_forced = false;

        // Tighten at alpha (the >= part of the constraint): vars_1[alpha] must
        // be at least vars_2[alpha].lo, and vars_2[alpha] at most vars_1[alpha].hi.
        auto b1_alpha = state.bounds(vars_1[alpha]);
        auto b2_alpha = state.bounds(vars_2[alpha]);

        // By cases on whether the prefix is still equal past alpha. If it is,
        // vars_1[alpha] = vars_2[alpha], which crosses the reason's bounds
        // against the negated conclusion. If not, the prefix chain clears every
        // later prefix and decision flag, the earlier decisions are cleared by
        // their positions' pinned values or by comparing a variable to itself, and the at-least-one forces the
        // decision at alpha, whose vars_1[alpha] > vars_2[alpha] crosses them
        // too. Unit propagation can follow either branch, but not choose one,
        // which is what the per-position lemmas used to do for it.
        auto tighten_proof = [&, alpha](const ReasonLiterals & r) -> void {
            if (! logger)
                return;
            const ProofLiteralOrFlag split[] = {*prefix_equal_flags->at(alpha + 1)};
            logger->emit_cases_proof_line_under_reason(r, WPBSum{} + 1_i * (vars_1[alpha] >= b2_alpha.first) >= 1_i, split, ProofLevel::Temporary);
            logger->emit_cases_proof_line_under_reason(r, WPBSum{} + 1_i * (vars_2[alpha] <= b1_alpha.second) >= 1_i, split, ProofLevel::Temporary);
        };

        inference.infer_all(logger, {vars_1[alpha] >= b2_alpha.first, vars_2[alpha] <= b1_alpha.second},
            JustifyExplicitly{tighten_proof, ThenRUP::Yes, hints::Lex{owner}}, reason);

        auto nb1_alpha = state.bounds(vars_1[alpha]);
        auto nb2_alpha = state.bounds(vars_2[alpha]);

        if (nb1_alpha.first > nb2_alpha.second) {
            strict_forced = true;
        }
        else {
            bool found_beta = false;
            bool prefix_blocked = false;
            size_t blocking_position = n;
            for (size_t k = alpha + 1; k < n; ++k) {
                // The same variable twice is no witness, whatever its bounds.
                if (vars_1[k] == vars_2[k])
                    continue;
                auto bk1 = state.bounds(vars_1[k]);
                auto bk2 = state.bounds(vars_2[k]);
                if (bk1.second > bk2.first) {
                    found_beta = true;
                    break;
                }
                if (bk1.second < bk2.first) {
                    prefix_blocked = true;
                    blocking_position = k;
                    break;
                }
            }

            bool must_force_strict = (! found_beta) && ((! equal_prefix_satisfies) || prefix_blocked);

            if (must_force_strict) {
                bool alpha_candidate = (nb1_alpha.second > nb2_alpha.first);

                // By cases on where the decision is: every decision flag, and,
                // where the equal prefix would satisfy the constraint but is
                // blocked, the prefix flag past the blocking position. A
                // decision before alpha meets its position's pinned values,
                // one after alpha meets bounds that admit no vars_1 > vars_2
                // there, one at a repeated variable is ruled out by its own row, and an equal prefix past the block meets the block's
                // disjoint bounds, so each of those flags closes on its own;
                // with all of them false the at-least-one has only the decision
                // at alpha left, if anything.
                vector<ProofLiteralOrFlag> decisions;
                if (logger) {
                    for (const auto & d : *decision_at_flags)
                        decisions.emplace_back(d);
                    if (equal_prefix_satisfies && prefix_blocked)
                        decisions.emplace_back(*prefix_equal_flags->at(blocking_position + 1));
                }

                if (! alpha_candidate)
                    inference.contradiction(logger, JustifyUsingCases{span<const ProofLiteralOrFlag>{decisions}, hints::Lex{owner}}, reason);

                auto force_strict_proof = [&](const ReasonLiterals & r) -> void {
                    if (! logger)
                        return;
                    logger->emit_cases_proof_line_under_reason(
                        r, WPBSum{} + 1_i * (vars_1[alpha] > nb2_alpha.first) >= 1_i, decisions, ProofLevel::Temporary);
                    logger->emit_cases_proof_line_under_reason(
                        r, WPBSum{} + 1_i * (vars_2[alpha] < nb1_alpha.second) >= 1_i, decisions, ProofLevel::Temporary);
                };

                inference.infer_all(logger, {vars_1[alpha] > nb2_alpha.first, vars_2[alpha] < nb1_alpha.second},
                    JustifyExplicitly{force_strict_proof, ThenRUP::Yes, hints::Lex{owner}}, reason);

                auto fb1 = state.bounds(vars_1[alpha]);
                auto fb2 = state.bounds(vars_2[alpha]);
                if (fb1.first > fb2.second)
                    strict_forced = true;
            }
        }

        lex_state.alpha = alpha;

        return strict_forced ? PropagatorState::DisableUntilBacktrack : PropagatorState::Enable;
    }

    // Emit RUP scaffolding to convince VeriPB that, under the given reason,
    // the encoding of "vars_1 (>|>=)_lex vars_2" cannot be satisfied —
    // forcing all decision_at flags to FALSE, plus ~prefix_equal[k0+1] at
    // the first not-equal position so VeriPB can chain it through to
    // ~prefix_equal[n]. Used when inferring the reification literal: under
    // the negation of the inferred cond, the half-reified at-least-one
    // constraint becomes active and conflicts with the bounds-forced aux
    // flag values.
    auto emit_lex_unsat_scaffold(const State & state, ProofLogger * const logger, const ReasonLiterals & r, const vector<IntegerVariableID> & vars_1,
        const vector<IntegerVariableID> & vars_2, size_t n, const shared_ptr<vector<optional<ProofFlag>>> & prefix_equal_flags,
        const shared_ptr<vector<ProofFlag>> & decision_at_flags) -> void
    {
        // First not-equal position (where bounds prevent vars_1[k0] =
        // vars_2[k0]). ~prefix_equal[k0+1] is RUP-derivable directly from
        // bounds and the prefix_equal half-reif at k0.
        for (size_t k = 0; k < n; ++k) {
            if (must_be_equal(state, vars_1[k], vars_2[k]))
                continue;
            auto b1 = state.bounds(vars_1[k]);
            auto b2 = state.bounds(vars_2[k]);
            // Bounds force inequality iff there's no overlap.
            if (b1.first > b2.second || b1.second < b2.first) {
                logger->emit_rup_proof_line_under_reason(r, WPBSum{} + 1_i * ! *prefix_equal_flags->at(k + 1) >= 1_i, ProofLevel::Temporary);
            }
            break;
        }

        // ~decision_at[k] for every position. Each is RUP-derivable directly
        // from bounds (decision_at[k] -> prefix_equal[k] AND vars_1[k] >
        // vars_2[k]; one of these always conflicts under the assumed bounds,
        // chaining via the just-emitted ~prefix_equal[k0+1] for k > k0).
        for (size_t k = 0; k < n; ++k)
            logger->emit_rup_proof_line_under_reason(r, WPBSum{} + 1_i * ! decision_at_flags->at(k) >= 1_i, ProofLevel::Temporary);
    }
}

namespace gcs::innards::hints
{
    auto emit_justification(ProofLogger & logger, const LexUnsatScaffold & w, const ReasonLiterals &) -> void
    {
        if (w.prefix_equal_flags && w.decision_at_flags)
            emit_lex_unsat_scaffold(*w.state, &logger, w.reason, w.first_vars, w.second_vars, w.n, w.prefix_equal_flags, w.decision_at_flags);
    }
}

namespace
{
    // Detection-only logic for when the reification condition is undecided.
    // Walk through positions: if we can prove the constraint definitely
    // holds (or definitely doesn't hold) from the current bounds, return
    // the appropriate verdict (carrying the materials for the dispatcher
    // to use if it decides to infer the cond literal). Otherwise, return
    // StillUndecided.
    auto run_lex_undecided_detection(const State & state, bool want_reasons, const vector<IntegerVariableID> & vars_1,
        const vector<IntegerVariableID> & vars_2, const ReasonVars & all_vars, bool or_equal,
        const shared_ptr<vector<optional<ProofFlag>>> & prefix_equal_gt_flags, const shared_ptr<vector<ProofFlag>> & decision_at_gt_flags,
        const shared_ptr<vector<optional<ProofFlag>>> & prefix_equal_lt_flags, const shared_ptr<vector<ProofFlag>> & decision_at_lt_flags,
        const optional<Literal> & must_hold_scaffold_under, const optional<Literal> & must_not_hold_scaffold_under, const ConstraintID & owner)
        -> ReificationVerdictFor<JustifyExplicitly<hints::LexUnsatScaffold>>
    {
        auto n1 = vars_1.size();
        auto n2 = vars_2.size();
        auto n = min(n1, n2);
        bool equal_prefix_satisfies = (n1 > n2) || (or_equal && n1 == n2);

        size_t k = 0;
        bool definitely_holds = false;
        bool definitely_does_not_hold = false;

        for (; k < n; ++k) {
            if (must_be_equal(state, vars_1[k], vars_2[k]))
                continue;

            auto b1 = state.bounds(vars_1[k]);
            auto b2 = state.bounds(vars_2[k]);

            if (b1.first > b2.second) {
                // Strict-greater forced at first non-equal position: constraint
                // (>=, or strict >) definitely holds.
                definitely_holds = true;
            }
            else if (b1.second < b2.first) {
                // Strict-less forced: constraint definitely does not hold.
                definitely_does_not_hold = true;
            }
            // else: bounds overlap, leave the determination to a later call
            // once tighter bounds arrive.
            break;
        }

        if (k == n) {
            // All common-prefix positions forced equal. Standard lex
            // semantics: longer wins. equal_prefix_satisfies captures
            // whether that combined with the lengths satisfies the
            // constraint.
            if (equal_prefix_satisfies)
                definitely_holds = true;
            else
                definitely_does_not_hold = true;
        }

        if (! definitely_holds && ! definitely_does_not_hold)
            return reification_verdict::StillUndecided{};

        // Every variable's bounds, built only once there is a verdict, and only
        // when a proof will read it (#1141). The scaffold is written under
        // these literals, so they are materialised here, eagerly.
        auto reason = want_reasons ? eager_reason(Reason{BothBoundsReasonOver{all_vars}}, state) : ReasonLiterals{};

        // When the dispatcher infers a cond literal, the framework's RUP
        // step will assume the *negation* of the inferred literal. The
        // scaffolding therefore lives under that negation, which is the
        // literal the opposite direction's encoding is half-reified on: its
        // at-least-one is then active, and the bounds force every aux flag
        // to FALSE, violating it. We pre-emit those ~aux_flag lines so
        // VeriPB's PB unit propagation can chain. The caller supplies that
        // literal per verdict, or nullopt when the kind infers nothing for
        // the verdict: must-not-hold infers ~cond (under If and Iff), but
        // must-hold infers cond under Iff and ~cond under NotIf, so it
        // depends on the reification kind.
        auto reason_under = [&](const optional<Literal> & assumption) {
            auto result = reason;
            if (assumption)
                result.push_back(*assumption);
            return result;
        };

        if (definitely_holds) {
            return reification_verdict::MustHold<JustifyExplicitly<hints::LexUnsatScaffold>>{
                .justification = JustifyExplicitly{hints::LexUnsatScaffold{{owner}, &state, reason_under(must_hold_scaffold_under), vars_2, vars_1, n,
                                                       prefix_equal_lt_flags, decision_at_lt_flags},
                    ThenRUP::Yes},          //
                .reason = std::move(reason) //
            };
        }
        else {
            return reification_verdict::MustNotHold<JustifyExplicitly<hints::LexUnsatScaffold>>{
                .justification = JustifyExplicitly{hints::LexUnsatScaffold{{owner}, &state, reason_under(must_not_hold_scaffold_under), vars_1,
                                                       vars_2, n, prefix_equal_gt_flags, decision_at_gt_flags},
                    ThenRUP::Yes},          //
                .reason = std::move(reason) //
            };
        }
    }

    struct DirectionFlags
    {
        // prefix_equal[0] is the empty-prefix flag — trivially TRUE — so
        // we don't bother creating a ProofFlag for it; element 0 is
        // nullopt. Indices 1..n are real ProofFlag instances.
        shared_ptr<vector<optional<ProofFlag>>> prefix_equal;
        shared_ptr<vector<ProofFlag>> decision_at;
    };

    struct EncodingFlags
    {
        DirectionFlags gt;
        DirectionFlags lt;
    };

    // Build the OPB encoding for one "direction" of the lex constraint.
    // The direction here is "vars_1 (>|>=)_lex vars_2" with the given
    // or_equal flag, and the encoding optionally half-reified on a cond
    // literal (so that under !cond, all aux constraints are vacuous and
    // the aux flags can take any value).
    //
    // The half-reify is applied to *every* aux constraint, not just the
    // global at-least-one disjunction: this ensures that under a
    // hypothetical "cond=FALSE" assignment, VeriPB can verify a solution
    // by leaving the aux flags entirely unconstrained, rather than
    // tripping over residual implications between them.
    auto build_lex_direction_encoding(ProofModel & model, const vector<IntegerVariableID> & vars_1, const vector<IntegerVariableID> & vars_2,
        bool or_equal, const optional<HalfReifyOnConjunctionOf> & cond_half_reify, const ConstraintID & constraint_id,
        const shared_ptr<vector<optional<ProofFlag>>> & prefix_equal, const string & dec_stem) -> DirectionFlags
    {
        auto n1 = vars_1.size();
        auto n2 = vars_2.size();
        auto n = min(n1, n2);
        bool equal_prefix_satisfies = (n1 > n2) || (or_equal && n1 == n2);

        // The prefix-equality set is created once by the caller and SHARED
        // across both directions: x[id][i][pref] is the symmetric predicate
        // vars_1[0..i-1] == vars_2[0..i-1], the same for the greater and less
        // directions. cake shares it too, so this sharing is what lets the
        // reified _iff line up against cake's OPB (each direction redundantly
        // defines the shared pref under its own half of the condition). Only the
        // decision flag is per-direction: cake names it x[id][i][dec] for the
        // greater side and x[id][i][inc] for the less side.
        DirectionFlags d;
        d.prefix_equal = prefix_equal;
        d.decision_at = make_shared<vector<ProofFlag>>();
        for (size_t i = 0; i < n; ++i)
            d.decision_at->push_back(model.create_proof_flag(constraint_id, std::vector<long long>{static_cast<long long>(i)}, dec_stem));

        auto with_cond = [&](HalfReifyOnConjunctionOf base) {
            if (cond_half_reify)
                base.insert(base.end(), cond_half_reify->begin(), cond_half_reify->end());
            return base;
        };

        // No "prefix_equal[0] >= 1" constraint needed: prefix_equal[0] is
        // the empty-prefix-is-equal flag, trivially TRUE. Likewise the
        // chain and decision_at aux defs at i=0 reduce to "X -> TRUE" and
        // are skipped.
        for (size_t i = 0; i < n; ++i) {
            if (i > 0) {
                // prefix_equal[i+1] -> prefix_equal[i]
                model.add_constraint(WPBSum{} + 1_i * *d.prefix_equal->at(i) >= 1_i, with_cond(HalfReifyOnConjunctionOf{*d.prefix_equal->at(i + 1)}));

                // decision_at[i] -> prefix_equal[i]
                model.add_constraint(WPBSum{} + 1_i * *d.prefix_equal->at(i) >= 1_i, with_cond(HalfReifyOnConjunctionOf{d.decision_at->at(i)}));
            }

            // prefix_equal[i+1] -> vars_1[i] = vars_2[i]
            model.add_constraint(
                WPBSum{} + 1_i * vars_1[i] + -1_i * vars_2[i] == 0_i, with_cond(HalfReifyOnConjunctionOf{*d.prefix_equal->at(i + 1)}));

            // decision_at[i] -> vars_1[i] > vars_2[i]
            model.add_constraint(WPBSum{} + 1_i * vars_1[i] + -1_i * vars_2[i] >= 1_i, with_cond(HalfReifyOnConjunctionOf{d.decision_at->at(i)}));
        }

        // At-least-one: cond -> sum decision_at + (equal_prefix_satisfies ? prefix_equal[n] : 0) >= 1.
        // The prefix_equal[n] term is included exactly when "all common-prefix
        // positions equal" is itself sufficient — that is, vars_1 strictly
        // longer (longer wins regardless of strictness), or non-strict and
        // equal lengths.
        WPBSum at_least_one;
        for (auto & da : *d.decision_at)
            at_least_one += 1_i * da;
        if (equal_prefix_satisfies) {
            if (n == 0) {
                // The common prefix is empty, and an empty prefix is trivially
                // equal (prefix_equal[0] is the nullopt placeholder for that
                // always-TRUE flag). With equal_prefix_satisfies, the
                // at-least-one disjunction is therefore satisfied
                // unconditionally and needs no constraint. Dereferencing
                // prefix_equal->at(0) here would be a nullopt access (issue
                // #254: lex with one empty operand).
                return d;
            }
            at_least_one += 1_i * *d.prefix_equal->at(n);
        }
        model.add_constraint(move(at_least_one) >= 1_i, cond_half_reify);

        return d;
    }
}

LexCompareGreaterThanOrMaybeEqual::LexCompareGreaterThanOrMaybeEqual(
    vector<IntegerVariableID> vars_1, vector<IntegerVariableID> vars_2, ReificationCondition reif_cond, bool or_equal, bool vars_swapped) :
    _vars_1(move(vars_1)), _vars_2(move(vars_2)), _reif_cond(reif_cond), _or_equal(or_equal), _vars_swapped(vars_swapped)
{
    innards::require_bounded(_reif_cond, "the value in a Lex condition");
}

auto LexCompareGreaterThanOrMaybeEqual::clone() const -> unique_ptr<Constraint>
{
    return make_unique<LexCompareGreaterThanOrMaybeEqual>(_vars_1, _vars_2, _reif_cond, _or_equal, _vars_swapped);
}

auto LexCompareGreaterThanOrMaybeEqual::prepare(Propagators &, State & initial_state, ProofModel * const) -> bool
{
    _evaluated_cond = test_reification_condition(initial_state, _reif_cond);
    _state_handle = initial_state.add_constraint_state(LexState{});
    return true;
}

auto LexCompareGreaterThanOrMaybeEqual::define_proof_model(ProofModel & model, const State &) -> void
{
    // Decide which directions of the encoding we need based on the
    // reification type. If always picks just the constraint direction;
    // NotIf picks the negation; Iff picks both.
    bool need_gt_direction = false;
    bool need_lt_direction = false;
    optional<HalfReifyOnConjunctionOf> half_reify_for_gt;
    optional<HalfReifyOnConjunctionOf> half_reify_for_lt;

    overloaded{
        [&](const reif::MustHold &) { need_gt_direction = true; },    //
        [&](const reif::MustNotHold &) { need_lt_direction = true; }, //
        [&](const reif::If & r) {
            need_gt_direction = true;
            half_reify_for_gt = HalfReifyOnConjunctionOf{r.cond};
        }, //
        [&](const reif::NotIf & r) {
            need_lt_direction = true;
            half_reify_for_lt = HalfReifyOnConjunctionOf{r.cond};
        }, //
        [&](const reif::Iff & r) {
            need_gt_direction = true;
            need_lt_direction = true;
            half_reify_for_gt = HalfReifyOnConjunctionOf{r.cond};
            half_reify_for_lt = HalfReifyOnConjunctionOf{! r.cond};
        } //
    }
        .visit(_reif_cond);

    // One prefix-equality set, x[id][i][pref], SHARED across both directions:
    // the flag means vars_1[0..i-1] == vars_2[0..i-1], which is symmetric in the
    // two lists, so the greater and less directions are the same prefix
    // predicate. cake shares it too, which is what makes the reified _iff verify
    // against cake's OPB -- each direction redundantly defines the shared pref
    // under its own half of the condition. The directions then differ only in
    // the decision-flag stem, which cake keys to the comparison DIRECTION:
    // "dec" for the greater side, "inc" for the less side. The primary (gt)
    // build encodes the user's "less" comparison when _vars_swapped, so it takes
    // "inc" then; the secondary (lt) build (reified _iff / _not) takes the
    // opposite.
    auto common_prefix = std::min(_vars_1.size(), _vars_2.size());
    auto prefix_equal = make_shared<vector<optional<ProofFlag>>>();
    prefix_equal->push_back(nullopt);
    for (size_t i = 1; i <= common_prefix; ++i)
        prefix_equal->push_back(model.create_proof_flag(_constraint_id, std::vector<long long>{static_cast<long long>(i)}, "pref"));

    string gt_dec_stem = _vars_swapped ? "inc" : "dec";
    string lt_dec_stem = _vars_swapped ? "dec" : "inc";
    if (need_gt_direction) {
        auto gt = build_lex_direction_encoding(model, _vars_1, _vars_2, _or_equal, half_reify_for_gt, _constraint_id, prefix_equal, gt_dec_stem);
        _prefix_equal_gt_flags = gt.prefix_equal;
        _decision_at_gt_flags = gt.decision_at;
    }
    if (need_lt_direction) {
        auto lt = build_lex_direction_encoding(model, _vars_2, _vars_1, ! _or_equal, half_reify_for_lt, _constraint_id, prefix_equal, lt_dec_stem);
        _prefix_equal_lt_flags = lt.prefix_equal;
        _decision_at_lt_flags = lt.decision_at;
    }
}

auto LexCompareGreaterThanOrMaybeEqual::install_propagators(Propagators & propagators) -> void
{
    auto or_equal = _or_equal;

    Triggers triggers;
    for (auto & v : _vars_1)
        triggers.on_bounds.push_back(v);
    for (auto & v : _vars_2)
        triggers.on_bounds.push_back(v);

    // Each direction's reason ranges over both arrays, first operand first, so
    // build the two concatenations once here rather than on every call.
    auto concatenated = [](const vector<IntegerVariableID> & a, const vector<IntegerVariableID> & b) {
        auto result = a;
        result.insert(result.end(), b.begin(), b.end());
        return ReasonVars{move(result)};
    };
    auto vars_1_then_2 = concatenated(_vars_1, _vars_2), vars_2_then_1 = concatenated(_vars_2, _vars_1);

    auto enforce_constraint_must_hold = [vars_1 = _vars_1, vars_2 = _vars_2, all_vars = vars_1_then_2, or_equal,
                                            prefix_equal_gt_flags = _prefix_equal_gt_flags, decision_at_gt_flags = _decision_at_gt_flags,
                                            state_handle = _state_handle, owner = constraint_id()](const State & state, auto & inference,
                                            ProofLogger * const logger, const Literal & cond) -> PropagatorState {
        return run_lex_pass(
            state, inference, logger, vars_1, vars_2, all_vars, or_equal, prefix_equal_gt_flags, decision_at_gt_flags, cond, state_handle, owner);
    };

    auto enforce_constraint_must_not_hold = [vars_1 = _vars_1, vars_2 = _vars_2, all_vars = vars_2_then_1, or_equal,
                                                prefix_equal_lt_flags = _prefix_equal_lt_flags, decision_at_lt_flags = _decision_at_lt_flags,
                                                state_handle = _state_handle, owner = constraint_id()](const State & state, auto & inference,
                                                ProofLogger * const logger, const Literal & cond) -> PropagatorState {
        // Negation: enforce vars_2 (>|>=) vars_1 with or_equal flipped.
        return run_lex_pass(
            state, inference, logger, vars_2, vars_1, all_vars, ! or_equal, prefix_equal_lt_flags, decision_at_lt_flags, cond, state_handle, owner);
    };

    auto infer_cond_when_undecided = [vars_1 = move(_vars_1), vars_2 = move(_vars_2), all_vars = vars_1_then_2, or_equal,
                                         prefix_equal_gt_flags = _prefix_equal_gt_flags, decision_at_gt_flags = _decision_at_gt_flags,
                                         prefix_equal_lt_flags = _prefix_equal_lt_flags, decision_at_lt_flags = _decision_at_lt_flags,
                                         owner = constraint_id()](const State & state, auto & inference, ProofLogger * const,
                                         const CondLiteralsToInfer & to_infer) -> ReificationVerdictFor<JustifyExplicitly<hints::LexUnsatScaffold>> {
        // Each verdict's scaffold is stated under the negation of the cond
        // literal the dispatcher infers for it, which is the literal
        // define_proof_model half-reified the scaffold's direction on: the less
        // direction on ~cond for Iff and on cond for NotIf, the greater
        // direction on cond for If and Iff. A verdict the kind infers nothing
        // for gets nullopt (#1185).
        auto negated = [](const optional<Literal> & lit) -> optional<Literal> { return lit ? optional<Literal>{! *lit} : nullopt; };
        auto must_hold_scaffold_under = negated(to_infer.if_must_hold);
        auto must_not_hold_scaffold_under = negated(to_infer.if_must_not_hold);
        return run_lex_undecided_detection(state, inference.want_reasons(), vars_1, vars_2, all_vars, or_equal, prefix_equal_gt_flags,
            decision_at_gt_flags, prefix_equal_lt_flags, decision_at_lt_flags, must_hold_scaffold_under, must_not_hold_scaffold_under, owner);
    };

    install_reified_dispatcher(propagators, constraint_id(), _evaluated_cond, _reif_cond, triggers, std::move(enforce_constraint_must_hold),
        std::move(enforce_constraint_must_not_hold), std::move(infer_cond_when_undecided));
}

auto LexCompareGreaterThanOrMaybeEqual::constraint_type() const -> std::string
{
    return format("lex_{}_{}", _vars_swapped ? "less" : "greater", _or_equal ? "equal" : "than");
}

auto LexCompareGreaterThanOrMaybeEqual::s_expr(const innards::ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();

    string reif_suffix = overloaded{
        [](const reif::MustHold &) -> string { return ""; },        //
        [](const reif::MustNotHold &) -> string { return "_not"; }, //
        [](const reif::If &) -> string { return "_if"; },           //
        [](const reif::NotIf &) -> string { return "_not_if"; },    //
        [](const reif::Iff &) -> string { return "_iff"; }          //
    }
                             .visit(_reif_cond);

    // cake_pb_cp's lex keywords are lex_{greater,less}_{than,equal}[_if|_iff]:
    // the or-equal forms are lex_greater_equal / lex_less_equal (not
    // ..._than_equal). It parses these through the same comparison-op reader as
    // the scalar family, dispatching to its lex encoder when the operands are
    // lists. Its >/< flag layout differs from ours (it builds both directions
    // for the reified iff), so the chain verifies but the literals do not
    // byte-match -- a `none`-mode case in the harness.
    string cmp = constraint_type() + reif_suffix;

    vector<SExpr> terms{SExpr::atom(as_string(_constraint_id)), SExpr::atom(cmp)};
    // Emit the reification condition as cake's (var op value) triple, exactly as
    // the scalar comparison writer does: s_expr_term_of(ReificationCondition)
    // renders the triple (and nullopt for the unconditional MustHold /
    // MustNotHold). Visiting for the bare condition literal instead would hit
    // the Literal overload and emit a bare variable atom, which cake rejects.
    if (auto cond = tracker.s_expr_term_of(_reif_cond))
        terms.push_back(std::move(*cond));

    auto & first = _vars_swapped ? _vars_2 : _vars_1;
    auto & second = _vars_swapped ? _vars_1 : _vars_2;
    vector<SExpr> a, b;
    for (const auto & var : first)
        a.push_back(tracker.s_expr_term_of(var));
    for (const auto & var : second)
        b.push_back(tracker.s_expr_term_of(var));
    terms.push_back(SExpr::list(std::move(a)));
    terms.push_back(SExpr::list(std::move(b)));

    return SExpr::list(std::move(terms));
}
