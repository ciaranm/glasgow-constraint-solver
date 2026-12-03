#include <gcs/constraints/extensional_utils.hh>
#include <gcs/constraints/innards/reified_state.hh>
#include <gcs/constraints/innards/require_bounded.hh>
#include <gcs/constraints/innards/tabulation.hh>
#include <gcs/constraints/innards/triggers.hh>
#include <gcs/constraints/linear/hints.hh>
#include <gcs/constraints/linear/linear_equality.hh>
#include <gcs/constraints/linear/propagate.hh>
#include <gcs/constraints/linear/utils.hh>
#include <gcs/exception.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/s_expr.hh>
#include <gcs/innards/wide_sum.hh>

#include <gcs/proof.hh>
#include <util/enumerate.hh>
#include <util/overloaded.hh>

#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/ostream.h>
#endif

#include <cstddef>
#include <functional>
#include <memory>
#include <optional>
#include <sstream>
#include <type_traits>
#include <variant>
#include <vector>

using namespace gcs;
using namespace gcs::innards;

using std::decay_t;
using std::function;
using std::get;
using std::is_same_v;
using std::make_pair;
using std::make_shared;
using std::move;
using std::nullopt;
using std::optional;
using std::pair;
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
    // The "undecided" reification branch of ReifiedLinearEquality::install installs a
    // propagator whose body is a 4-way overloaded{}.visit nested inside a generic
    // (auto & inference) lambda that is itself inside a generic (auto & sanitised_cv)
    // visit lambda. That depth of nested generic lambdas triggers an MSVC internal
    // compiler error (C1001), so the visitor is hoisted here into a named function
    // template -- same behaviour, one fewer level of lambda nesting. The capture types
    // are deduced, so they need not be spelled out at the call site.
    template <typename SanitisedCV_, typename Cond_, typename ProofLine_, typename AllVars_, typename Owner_, typename IncMustHold_,
        typename Inference_>
    auto propagate_reified_linear_equality_when_undecided(const SanitisedCV_ & sanitised_cv, Integer value, const Cond_ & cond,
        const ProofLine_ & proof_line, const AllVars_ & all_vars, const Reason & reason, const Owner_ & owner, const IncMustHold_ & inc_must_hold,
        const State & state, Inference_ & inference, ProofLogger * const logger) -> PropagatorState
    {
        // Idempotence (#1043, item 4): the MustHold arm forwards the sweep's
        // claim, for the reason install_reified_dispatcher gives: a decided
        // condition stays decided, so the immediate re-run takes this arm again
        // on exactly the domains this run left. inc_must_hold is advanced by
        // this arm alone, on its own handle. propagate_linear_not_equals never
        // claims, and the other arms do not either. A condition or a repeated
        // term on a variable of the sum makes a duplicate trigger, so install
        // ignores the claim.
        return overloaded{
            [&](const evaluated_reif::MustHold & reif) {
                // we now know the condition definitely holds, so it's a linear equality
                if (inc_must_hold)
                    return propagate_linear_incremental(sanitised_cv, value, state, inference, logger, true, proof_line, reif.cond,
                        *inc_must_hold->first, inc_must_hold->second, hints::LinearEquality{owner});
                return propagate_linear(sanitised_cv, value, state, inference, logger, true, proof_line, reif.cond, hints::LinearEquality{owner});
            }, //
            [&](const evaluated_reif::MustNotHold &) {
                // we now know the condition definitely doesn't hold, so it's a linear not-equals
                return propagate_linear_not_equals(sanitised_cv, value, state, inference, logger, all_vars, hints::LinearNotEquals{owner});
            },                                                                                          //
            [](const evaluated_reif::Deactivated &) { return PropagatorState::DisableUntilBacktrack; }, //
            [&](const evaluated_reif::Undecided & reif) {
                // we still don't know whether the condition holds. if we're down to a single unassigned
                // variable, we might have some information.
                auto single_unset = sanitised_cv.terms.end();
                // Exact, so that the order the fixed terms come in cannot overflow it.
                WideSum accum;
                for (auto i = sanitised_cv.terms.begin(), i_end = sanitised_cv.terms.end(); i != i_end; ++i) {
                    auto val = state.optional_single_value(get_var(*i));
                    if (val)
                        accum += get_coeff(*i) * *val;
                    else {
                        if (single_unset != sanitised_cv.terms.end()) {
                            // at least two unset variables, do nothing for now
                            return PropagatorState::Enable;
                        }
                        else
                            single_unset = i;
                    }
                }

                if (single_unset == sanitised_cv.terms.end()) {
                    // every variable is assigned, so we know what the condition must be (if we're fully
                    // reified)
                    if (accum == value) {
                        if (auto lit = reif.cond_to_infer_if_constraint_must_hold())
                            inference.infer(logger, *lit, JustifyUsingRUP{hints::LinearEquality{owner}}, reason);
                        return PropagatorState::DisableUntilBacktrack;
                    }
                    else {
                        if (auto lit = reif.cond_to_infer_if_constraint_must_not_hold())
                            inference.infer(logger, *lit, JustifyUsingRUP{hints::LinearEquality{owner}}, reason);
                        return PropagatorState::DisableUntilBacktrack;
                    }
                }
                else {
                    // exactly one thing remaining. perhaps the value that would make the equality
                    // work doesn't occur in its domain? The residual can be past
                    // Integer's range and still have an Integer quotient, when the
                    // coefficient is large.
                    if (auto would_make_equal = (WideSum{value} - accum).divided_exactly_by(get_coeff(*single_unset))) {
                        if (! state.in_domain(get_var(*single_unset), *would_make_equal)) {
                            // no way for the remaining variable to take that value, so the condition
                            // has to be false
                            if (auto lit = reif.cond_to_infer_if_constraint_must_not_hold())
                                inference.infer(logger, *lit, JustifyUsingRUP{hints::LinearEquality{owner}}, reason);
                            return PropagatorState::DisableUntilBacktrack;
                        }
                        else {
                            // could go either way, but this might change as more values are lost
                            return PropagatorState::Enable;
                        }
                    }
                    else {
                        // the value that would make the equality work isn't an integer, so the condition
                        // has to be false
                        if (auto lit = reif.cond_to_infer_if_constraint_must_not_hold())
                            inference.infer(logger, *lit, JustifyUsingRUP{hints::LinearEquality{owner}}, reason);
                        return PropagatorState::DisableUntilBacktrack;
                    }
                }
            } //
        }
            .visit(test_reification_condition(state, cond));
    }
}

ReifiedLinearEquality::ReifiedLinearEquality(WeightedSum coeff_vars, Integer value, ReificationCondition cond, bool flipped_cond) :
    _coeff_vars(move(coeff_vars)), _value(value), _reif_cond(cond), _flipped_cond(flipped_cond)
{
    innards::require_bounded(_coeff_vars, "a coefficient of a linear constraint");
    innards::require_bounded(_value, "the right-hand side of a linear constraint");
    innards::require_bounded(_reif_cond, "the value in a linear constraint's condition");
}

auto ReifiedLinearEquality::with_consistency(LinearEqualityConsistency level) -> ReifiedLinearEquality &
{
    _level = level;
    return *this;
}

auto ReifiedLinearEquality::with_incremental_threshold(std::optional<std::size_t> threshold) -> ReifiedLinearEquality &
{
    _incremental_threshold = threshold;
    return *this;
}

auto ReifiedLinearEquality::prepare(Propagators &, State & initial_state, ProofModel * const) -> bool
{
    _evaluated_cond = test_reification_condition(initial_state, _reif_cond);

    std::tie(_sanitised, _modifier) = tidy_up_linear(_coeff_vars);

    // The incremental (fixed-term-folding) propagator needs a backtrackable fold
    // state, and allocating one is prepare()'s job. Allocate it only for a
    // constraint that can actually run it: not tabulating, wide enough for the
    // folding to pay off, and with a branch the dispatcher can reach. Only the
    // must-hold branch folds -- must-not-hold is a different (not-equals) algorithm
    // and the undecided branch only inspects a single residual variable -- so the
    // state is reachable exactly when the condition may hold. Skipping the
    // unreachable cases was a speed matter while State copied every
    // constraint-state slot at every search node; now that it saves a slot only when
    // it is reached, it is tidiness.
    if (! holds_alternative<consistency::Tabulated>(_level)) {
        auto n_terms = visit([](const auto & cv) { return cv.terms.size(); }, _sanitised);
        auto may_hold = holds_alternative<evaluated_reif::MustHold>(_evaluated_cond) || holds_alternative<evaluated_reif::Undecided>(_evaluated_cond);
        if (may_hold && n_terms >= _incremental_threshold.value_or(default_linear_incremental_threshold()))
            _incremental_handle = initial_state.add_constraint_state(LinearIncrementalState{n_terms, WideSum{}});
    }

    return true;
}

auto ReifiedLinearEquality::define_proof_model(ProofModel & model, const State &) -> void
{
    WPBSum terms;
    for (auto & [c, v] : _coeff_vars.terms)
        terms += c * v;

    // cake_pb_cp's selectors for the reified forms: b[id][gt] -> sum > value and
    // b[id][lt] -> sum < value, each half labelled with the flag's own name, [r]
    // for the implication and, when fully reified, [f] for its converse.
    auto define_selectors = [&](bool fully_reify) -> pair<ProofFlag, ProofFlag> {
        auto gtflag = model.create_proof_flag(_constraint_id, "gt");
        auto gt_name = model.names_and_ids_tracker().pb_file_string_for(gtflag);
        model.add_labelled_constraint(gt_name + "[r]", terms >= _value + 1_i, HalfReifyOnConjunctionOf{{gtflag}});
        if (fully_reify)
            model.add_labelled_constraint(gt_name + "[f]", terms <= _value, HalfReifyOnConjunctionOf{{! gtflag}});
        auto ltflag = model.create_proof_flag(_constraint_id, "lt");
        auto lt_name = model.names_and_ids_tracker().pb_file_string_for(ltflag);
        model.add_labelled_constraint(lt_name + "[r]", terms <= _value - 1_i, HalfReifyOnConjunctionOf{{ltflag}});
        if (fully_reify)
            model.add_labelled_constraint(lt_name + "[f]", terms >= _value, HalfReifyOnConjunctionOf{{! ltflag}});
        return pair{gtflag, ltflag};
    };

    overloaded{
        [&](const reif::MustHold &) {
            // condition is definitely true, it's just an inequality -- cake_pb_cp
            // labels the equality halves le (sum <= value) / ge (sum >= value).
            _proof_line = model.add_labelled_constraint(_constraint_id, "le", "ge", terms == _value, nullopt);
        }, //
        [&](const reif::MustNotHold &) {
            // condition is definitely false, the flag implies either greater or
            // less -- cake_pb_cp labels them gt (sum > value) / lt (sum < value),
            // on a single per-constraint selector b[id][ne] (cake's `nev`).
            auto neflag = model.create_proof_flag(_constraint_id, "ne");
            model.add_labelled_constraint(_constraint_id, "gt", terms >= _value + 1_i, HalfReifyOnConjunctionOf{{neflag}});
            model.add_labelled_constraint(_constraint_id, "lt", terms <= _value - 1_i, HalfReifyOnConjunctionOf{{! neflag}});
        }, //
        [&](const reif::If & cond) {
            // cake_pb_cp labels the equality halves le / ge, each half-reified on
            // the condition.
            _proof_line = model.add_labelled_constraint(constraint_id(), "le", "ge", terms == _value, HalfReifyOnConjunctionOf{{cond.cond}});
        }, //
        [&](const reif::NotIf & cond) {
            // cake_pb_cp's reified not-equal (-if), as ReifiedEquals writes it:
            // selectors b[id][gt] / b[id][lt] fully reified against the strict
            // comparisons ([r] and [f] halves, labelled with the flag's own name),
            // and an at-least-one @c[id][al1] over lt, gt and the negated
            // condition, so cond -> sum != value.
            auto [gtflag, ltflag] = define_selectors(true);
            model.add_labelled_constraint(_constraint_id, "al1", WPBSum{} + 1_i * ltflag + 1_i * gtflag + 1_i * ! cond.cond >= 1_i);
        }, //
        [&](const reif::Iff & cond) {
            // cake_pb_cp's encode_equal (-iff), as ReifiedEquals writes it: the
            // equality's le / ge halves on the condition, selectors b[id][gt] /
            // b[id][lt] implying the strict comparisons ([r] halves; for
            // lin_not_equals_iff, stored as an equality iff the negated condition,
            // fully reified, [f] halves too), and an at-least-one @c[id][al1] over
            // lt, gt and the condition.
            _proof_line = model.add_labelled_constraint(constraint_id(), "le", "ge", terms == _value, HalfReifyOnConjunctionOf{{cond.cond}});
            auto [gtflag, ltflag] = define_selectors(_flipped_cond);
            model.add_labelled_constraint(_constraint_id, "al1", WPBSum{} + 1_i * ltflag + 1_i * gtflag + 1_i * cond.cond >= 1_i);
        } //
    }
        .visit(_reif_cond);
}

auto ReifiedLinearEquality::install_propagators(Propagators & propagators) -> void
{
    // condition is definitely false, but on a half reification, so there is
    // nothing to propagate whichever arm we would pick; in particular the
    // tabulation arm would otherwise build a table over every tuple (#1103)
    if (holds_alternative<evaluated_reif::Deactivated>(_evaluated_cond))
        return;

    const auto & sanitised_cv = _sanitised;
    const auto modifier = _modifier;

    vector<IntegerVariableID> all_vars;
    visit(
        [&](const auto & sanitised_cv) {
            for (const auto & cv : sanitised_cv.terms)
                all_vars.push_back(get_var(cv));
        },
        sanitised_cv);
    overloaded{
        [&](const reif::MustHold &) {},                                       //
        [&](const reif::MustNotHold &) {},                                    //
        [&](const reif::If & cond) { all_vars.push_back(cond.cond.var); },    //
        [&](const reif::NotIf & cond) { all_vars.push_back(cond.cond.var); }, //
        [&](const reif::Iff & cond) { all_vars.push_back(cond.cond.var); }    //
    }
        .visit(_reif_cond);

    if (std::holds_alternative<consistency::Tabulated>(_level)) {
        visit(
            [&, modifier = modifier](auto & sanitised_cv) {
                TabulationVariables enum_vars;
                // Registering each term variable in enum_vars is the point here;
                // the position it comes back with is not wanted, because the
                // sanitised terms have distinct variables, so nothing collapses
                // and position always equals term index -- which is exactly what
                // base_accept below assumes when it indexes current[] by term
                // index.
                for (auto & cv : sanitised_cv.terms)
                    (void)enum_vars.position_of(get_var(cv));

                // the enumeration, in-proof selector introduction, and
                // extensional wiring live in install_tabulation, and the
                // reification handling in reify_tabulation; all that is ours
                // is the base acceptance test over the term positions, and
                // solving the equality for each term as the determined values.
                // Summed exactly, so a candidate whose partial sums leave
                // Integer's range is judged by its total, which is what decides
                // whether it is a tuple.
                auto base_accept = [coeff_vars = sanitised_cv, value = _value + modifier](const vector<Integer> & current) -> bool {
                    WideSum actual_value;
                    for (const auto & [idx, cv] : enumerate(coeff_vars.terms))
                        actual_value += get_coeff(cv) * current[idx];
                    return actual_value == value;
                };

                // every term variable is a function of the others when the
                // equality is enforced (the sanitised terms have distinct
                // variables and nonzero coefficients), pinned by unit
                // propagation on the possibly half-reified equality;
                // reify_tabulation drops the claims when no branch enforces
                // it.
                vector<DeterminedVariable> determined;
                for (const auto & [idx, cv] : enumerate(sanitised_cv.terms))
                    determined.push_back({get_var(cv),
                        [coeff_vars = sanitised_cv, value = _value + modifier, idx = idx](const vector<Integer> & current) -> optional<Integer> {
                            WideSum other;
                            for (const auto & [jdx, cw] : enumerate(coeff_vars.terms))
                                if (jdx != idx)
                                    other += get_coeff(cw) * current[jdx];
                            // The remainder can be past Integer's range and
                            // still have an Integer quotient, when the
                            // coefficient is large.
                            return (WideSum{value} - other).divided_exactly_by(get_coeff(coeff_vars.terms[idx]));
                        }});

                auto reified = reify_tabulation(_reif_cond, enum_vars, base_accept, move(determined));

                install_tabulation<hints::LinearEquality>(propagators, constraint_id(), enum_vars.vars(), move(reified.determined),
                    move(reified.reification), move(reified.accept), "lineq", "building GAC table for linear equality");
            },
            sanitised_cv);
    }
    else {
        overloaded{
            [&](const evaluated_reif::MustHold & reif) {
                // condition is definitely true; with no variable terms left the sum is just
                // the (folded-out) constant part, so the equality holds iff _value + modifier == 0
                if (visit([](const auto & s) { return s.terms.empty(); }, sanitised_cv) && modifier != -_value) {
                    propagators.install_initialiser(
                        [reason_from_cond = reif.cond, owner = constraint_id()](const State &, auto & inference, ProofLogger * const logger) {
                            inference.infer(logger, FalseLiteral{}, JustifyUsingRUP{hints::LinearEquality{owner}},
                                ExplicitReason{ReasonLiterals{{reason_from_cond}}});
                        });
                }

                // easy case: we're doing bounds consistency, and the condition is fixed
                Triggers triggers;
                for (auto & [_, v] : _coeff_vars.terms)
                    triggers.on_bounds.push_back(v);

                visit(
                    [&, modifier = modifier](const auto & lin) {
                        // Wide enough? Use the incremental propagator (folds instantiated terms
                        // out), which needs backtrackable constraint state set up here. Otherwise
                        // the cheaper stateless path, where folding bookkeeping does not pay off.
                        if (_incremental_handle) {
                            auto active = make_shared<vector<std::size_t>>(lin.terms.size());
                            for (std::size_t i = 0; i != lin.terms.size(); ++i)
                                (*active)[i] = i;
                            auto handle = *_incremental_handle;
                            propagators.install(
                                constraint_id(),
                                [modifier = modifier, lin = lin, value = _value, proof_line = _proof_line, reason_from_cond = reif.cond,
                                    owner = constraint_id(), active = active,
                                    handle = handle](const State & state, auto & inference, ProofLogger * const logger) {
                                    return propagate_linear_incremental(lin, value + modifier, state, inference, logger, true, proof_line,
                                        reason_from_cond, *active, handle, hints::LinearEquality{owner});
                                },
                                triggers);
                        }
                        else {
                            propagators.install(
                                constraint_id(),
                                [modifier = modifier, lin = lin, value = _value, proof_line = _proof_line, reason_from_cond = reif.cond,
                                    owner = constraint_id()](const State & state, auto & inference, ProofLogger * const logger) {
                                    return propagate_linear(lin, value + modifier, state, inference, logger, true, proof_line, reason_from_cond,
                                        hints::LinearEquality{owner});
                                },
                                triggers);
                        }
                    },
                    sanitised_cv);
            }, //
            [&](const evaluated_reif::MustNotHold & reif) {
                // condition is definitely false on a full reification; with no variable terms left
                // the equality _value + modifier == 0 must NOT hold, so it is violated iff it does
                if (visit([](const auto & s) { return s.terms.empty(); }, sanitised_cv) && modifier == -_value) {
                    propagators.install_initialiser(
                        [reason_from_cond = reif.cond, owner = constraint_id()](const State &, auto & inference, ProofLogger * const logger) {
                            inference.infer(logger, FalseLiteral{}, JustifyUsingRUP{hints::LinearEquality{owner}},
                                ExplicitReason{ReasonLiterals{{reason_from_cond}}});
                        });
                }

                // We can only act once at most one variable is left unassigned: with two or more
                // unfixed, propagate_linear_not_equals scans the terms and returns having inferred
                // nothing. Both branches it can act in are entered by a variable becoming fixed, and
                // every State::change_state_for_* path that leaves a domain a singleton returns
                // Inference::Instantiated (the start-of-search call covers a term fixed before
                // install), so on_instantiated cannot miss a wake: each node reaches the same
                // fixpoint, and the wakes on_change adds on top of it only ever do that work a
                // round sooner. On the tpp challenge model they cost 17.8M calls for a single
                // pruning (issue #807). Contrast the undecided branch below, which stays enabled with one
                // variable left and then acts when *that* variable loses the value that would make
                // the equality hold: that one genuinely needs on_change.
                Triggers triggers;
                for (auto & [_, v] : _coeff_vars.terms)
                    triggers.on_instantiated.push_back(v);

                visit(
                    [&, modifier = modifier](const auto & sanitised_cv) {
                        propagators.install(
                            constraint_id(),
                            [sanitised_cv = sanitised_cv, value = _value + modifier, all_vars = move(all_vars), owner = constraint_id()](
                                const State & state, auto & inference, ProofLogger * const logger) -> PropagatorState {
                                return propagate_linear_not_equals(
                                    sanitised_cv, value, state, inference, logger, all_vars, hints::LinearNotEquals{owner});
                            },
                            triggers);
                    },
                    sanitised_cv);
            }, //
            [&](const evaluated_reif::Deactivated &) {
                // returned early above
            }, //
            [&](const evaluated_reif::Undecided & reif) {
                // we care when the condition changes, or once we're down to a single unassigned variable
                // because that might force the condition one way or (possibly) another.
                Triggers triggers;
                for (auto & [_, v] : _coeff_vars.terms)
                    triggers.on_change.push_back(v);
                add_trigger_for(triggers, reif.cond);

                visit(
                    [&, modifier = modifier](const auto & sanitised_cv) {
                        // Only the must-hold branch below is a bounds-sum linear equality that can
                        // fold incrementally; the must-not-hold branch is a different (not-equals)
                        // algorithm and the undecided branch only inspects a single residual var, so
                        // neither uses the fold state. The must-hold state runs (repeatedly) only
                        // while the condition is decided true in a subtree, backtracks on its own
                        // handle, and re-folds any terms instantiated while another branch was active.
                        std::optional<std::pair<std::shared_ptr<vector<std::size_t>>, ConstraintStateHandle>> inc_must_hold;
                        if (_incremental_handle) {
                            auto active = make_shared<vector<std::size_t>>(sanitised_cv.terms.size());
                            for (std::size_t i = 0; i != sanitised_cv.terms.size(); ++i)
                                (*active)[i] = i;
                            inc_must_hold = std::pair{active, *_incremental_handle};
                        }

                        // Whole-scope reason built once here and captured, not
                        // rebuilt per wake (see dev_docs/propagator-performance.md).
                        auto all_vars_reason = generic_reason(all_vars);
                        propagators.install(
                            constraint_id(),
                            [sanitised_cv = sanitised_cv, value = _value + modifier, cond = _reif_cond, proof_line = _proof_line,
                                all_vars = move(all_vars), reason = std::move(all_vars_reason), owner = constraint_id(),
                                inc_must_hold = inc_must_hold](const State & state, auto & inference,
                                ProofLogger * const logger) -> PropagatorState { // This comment is needed to stop clang-format exploding
                                return propagate_reified_linear_equality_when_undecided(
                                    sanitised_cv, value, cond, proof_line, all_vars, reason, owner, inc_must_hold, state, inference, logger);
                            },
                            triggers);
                    },
                    sanitised_cv);
            } //
        }
            .visit(_evaluated_cond);
    }
}

auto ReifiedLinearEquality::constraint_type() const -> std::string
{
    return overloaded{
        [](const reif::MustHold &) -> string { return "lin_equals"; },                                //
        [](const reif::If &) -> string { return "lin_equals"; },                                      //
        [&](const reif::Iff &) -> string { return _flipped_cond ? "lin_not_equals" : "lin_equals"; }, //
        [](const reif::MustNotHold &) -> string { return "lin_not_equals"; },                         //
        [](const reif::NotIf &) -> string { return "lin_not_equals"; }                                //
    }
        .visit(_reif_cond);
}

auto ReifiedLinearEquality::s_expr(const ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();

    auto [rei, suffix] = overloaded{
        [&](const reif::MustHold &) { return make_pair(false, ""); },    //
        [&](const reif::If &) { return make_pair(true, "_if"); },        //
        [&](const reif::Iff &) { return make_pair(true, "_iff"); },      //
        [&](const reif::MustNotHold &) { return make_pair(false, ""); }, //
        [&](const reif::NotIf &) { return make_pair(true, "_if"); }      //
    }
                             .visit(_reif_cond);

    vector<SExpr> terms{SExpr::atom(as_string(_constraint_id)), SExpr::atom(constraint_type() + suffix)};
    if (rei) {
        // A flipped iff stores the negated condition (the equality holds iff NOT
        // the user's condition), but the not_equals_iff keyword already carries
        // the negation: cake reads (r lin_not_equals_iff (cond) ...) as cond <=>
        // sum != value. Emit the user's original condition, not the stored one,
        // or the two negations cancel into the opposite constraint.
        auto cond_to_write = _flipped_cond ? ReificationCondition{reif::Iff{! get<reif::Iff>(_reif_cond).cond}} : _reif_cond;
        terms.push_back(*tracker.s_expr_term_of(cond_to_write));
    }

    vector<SExpr> coeff_vars;
    for (const auto & [c, v] : _coeff_vars.terms) {
        coeff_vars.push_back(SExpr::atom(c.to_string()));
        coeff_vars.push_back(tracker.s_expr_term_of(v));
    }
    terms.push_back(SExpr::list(std::move(coeff_vars)));
    terms.push_back(SExpr::atom(_value.to_string()));

    return SExpr::list(std::move(terms));
}

auto ReifiedLinearEquality::clone() const -> unique_ptr<Constraint>
{
    auto cloned = make_unique<ReifiedLinearEquality>(WeightedSum{_coeff_vars}, _value, _reif_cond, _flipped_cond);
    cloned->with_consistency(_level).with_incremental_threshold(_incremental_threshold);
    return cloned;
}

LinearEquality::LinearEquality(WeightedSum coeff_vars, Integer value) : ReifiedLinearEquality(move(coeff_vars), value, reif::MustHold{})
{
}

namespace
{
    // A constant condition leaves nothing to reify on, so each form resolves it
    // to what that form means. For Iff, true enforces the equality and false its
    // negation. For the half-reified forms, true enforces the form's own relation
    // (equality for If, disequality for NotIf) and false releases the constraint
    // altogether; that is written as the same form over a condition that can never
    // hold, so the propagator sees it deactivated, its OPB rows are vacuous, and
    // the .scp still records what was posted (as the condition (0 = 1)).
    auto never_holds() -> IntegerVariableCondition
    {
        return IntegerVariableID{0_c} == 1_i;
    }

    template <typename T_>
    auto literal_to_reif(const Literal & cond) -> ReificationCondition
    {
        return overloaded{//
            [&](const TrueLiteral &) -> ReificationCondition {
                if constexpr (is_same_v<T_, reif::NotIf>)
                    return reif::MustNotHold{};
                else
                    return reif::MustHold{};
            },
            [&](const FalseLiteral &) -> ReificationCondition {
                if constexpr (is_same_v<T_, reif::Iff>)
                    return reif::MustNotHold{};
                else
                    return T_{never_holds()};
            },
            [&](const IntegerVariableCondition & cond) -> ReificationCondition { return T_{cond}; }}
            .visit(cond);
    }
}

LinearEqualityIf::LinearEqualityIf(WeightedSum coeff_vars, Integer value, Literal cond) :
    ReifiedLinearEquality(move(coeff_vars), value, literal_to_reif<reif::If>(cond))
{
}

LinearEqualityIff::LinearEqualityIff(WeightedSum coeff_vars, Integer value, Literal cond) :
    ReifiedLinearEquality(move(coeff_vars), value, literal_to_reif<reif::Iff>(cond))
{
}

LinearNotEquals::LinearNotEquals(WeightedSum coeff_vars, Integer value) : ReifiedLinearEquality(move(coeff_vars), value, reif::MustNotHold{})
{
}

LinearNotEqualsIf::LinearNotEqualsIf(WeightedSum coeff_vars, Integer value, Literal cond) :
    ReifiedLinearEquality(move(coeff_vars), value, literal_to_reif<reif::NotIf>(cond))
{
}

LinearNotEqualsIff::LinearNotEqualsIff(WeightedSum coeff_vars, Integer value, Literal cond) :
    ReifiedLinearEquality(move(coeff_vars), value, literal_to_reif<reif::Iff>(! cond), true)
{
}
