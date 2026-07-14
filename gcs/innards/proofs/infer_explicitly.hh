#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_INNARDS_PROOFS_INFER_EXPLICITLY_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_INNARDS_PROOFS_INFER_EXPLICITLY_HH

#include <gcs/expression.hh>
#include <gcs/innards/assertion_hints.hh>
#include <gcs/innards/justification.hh>
#include <gcs/innards/literal.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/pseudo_boolean.hh>
#include <gcs/innards/proofs/simplify_literal.hh>
#include <gcs/innards/reason.hh>
#include <gcs/integer.hh>
#include <gcs/variable_id.hh>

#include <optional>
#include <span>
#include <string_view>
#include <type_traits>
#include <utility>

#include <util/overloaded.hh>

namespace gcs::innards
{
    /**
     * \brief Build the assertion annotation for a typed hint.
     *
     * Shared by JustifyUsingRUP and JustifyExplicitly: the hint axis is the same for
     * both. Three tiers, resolved at compile time on the hint type:
     *
     *   - if the hint has a \c hint_sexpr overload (found by ADL) it is a structured
     *     hint: emit the coarse \c hint_name plus the serialised fields;
     *   - else if it carries a (non-empty) \c hint_name member it is a coarse hint:
     *     emit just that name;
     *   - else (NoHint, an empty name, or a bare emit closure) fall back to the
     *     supplied annotation.
     *
     * \ingroup Innards
     */
    template <typename Hint_>
    [[nodiscard]] auto hint_annotation(ProofLogger & logger, const Hint_ & hint, const std::optional<AssertionAnnotation> & fallback)
        -> std::optional<AssertionAnnotation>
    {
        if constexpr (requires { hint_sexpr(hint, logger.names_and_ids_tracker()); }) {
            return AssertionAnnotation{
                .hint_name = hint.hint_name,                                    //
                .hint_fields = hint_sexpr(hint, logger.names_and_ids_tracker()) //
            };
        }
        else if constexpr (requires { std::string_view{hint.hint_name}; }) {
            if (! std::string_view{hint.hint_name}.empty())
                return AssertionAnnotation{.hint_name = hint.hint_name};
            else
                return fallback;
        }
        else {
            return fallback;
        }
    }

    /**
     * \brief Emit a JustifyExplicitly's explicit proof steps.
     *
     * The \c emit is either a `(const ReasonLiterals &) -> void` callable (an inline
     * lambda, the common case) or a named struct providing an \c emit_justification
     * overload by ADL (a fat witness stored in a reification verdict, where the
     * logger is necessarily deferred to emit time because a lambda type cannot be
     * named in the verdict's return type). Dispatch is compile time.
     *
     * \ingroup Innards
     */
    template <typename Emit_>
    auto emit_explicit_steps(ProofLogger & logger, const Emit_ & emit, const ReasonLiterals & reason) -> decltype(auto)
    {
        if constexpr (requires { emit(reason); })
            return emit(reason);
        else
            return emit_justification(logger, emit, reason);
    }

    /**
     * \brief Run the wrapped emit with the reason abbreviated.
     *
     * \ingroup Innards
     * \sa WithAbbreviatedReason
     */
    template <typename Emit_>
    auto emit_justification(ProofLogger & logger, const WithAbbreviatedReason<Emit_> & wrapped, const ReasonLiterals & reason) -> decltype(auto)
    {
        ProofLogger::AbbreviateReason abbreviate{logger, reason};
        return emit_explicit_steps(logger, wrapped.emit, reason);
    }

    /**
     * \brief Does this emit return hints for the closing RUP?
     *
     * An emit returning a RUPProofRule names the lines the RUP after its steps
     * needs (see JustifyExplicitly).
     *
     * \ingroup Innards
     */
    template <typename Emit_>
    constexpr bool emit_returns_rup_hints = std::is_same_v<std::remove_cvref_t<decltype(emit_explicit_steps(std::declval<ProofLogger &>(),
                                                               std::declval<const Emit_ &>(), std::declval<const ReasonLiterals &>()))>,
        RUPProofRule>;

    /**
     * \brief The mode-dispatched back end for a JustifyExplicitly inference.
     *
     * The explicit-steps counterpart to ProofLogger::infer's plain arms, taking the
     * emit and the assertion hint as separate arguments (rather than a std::function
     * or a single bundled justification struct):
     *
     *   - above AssertionLevel::Inferences: nothing (the inference is not asserted);
     *   - assertion mode: assert the inference under its reason, annotated by
     *     the resolved hint (explicit hint, else emit's own, else the fallback);
     *   - eager mode: run the explicit steps at a temporary level, then RUP the
     *     inference under the reason when \c then_rup is ThenRUP::Yes.
     *
     * A NotInRange conclusion that cannot become a single range literal falls back
     * to one per-value inference, exactly as ProofLogger::infer does.
     *
     * Only ever reached with a non-null logger (the Simple tracker never builds or
     * consumes the emit/hint), so this is pure proof-on work.
     *
     * \ingroup Innards
     */
    template <typename Emit_, typename Hint_>
    auto infer_explicitly(ProofLogger & logger, const Literal & lit, const Emit_ & emit, ThenRUP then_rup, const ReasonLiterals & reason,
        const Hint_ & hint, const std::optional<AssertionAnnotation> & fallback_annotation = std::nullopt) -> void
    {
        if (const auto * cond = std::get_if<IntegerVariableCondition>(&lit))
            if (cond->op == VariableConditionOperator::NotInRange)
                if (! logger.names_and_ids_tracker().can_represent_range_literal_for(cond->var)) {
                    for (Integer val = cond->value; val <= cond->upper_value; ++val)
                        infer_explicitly(logger, cond->var != val, emit, then_rup, reason, hint, fallback_annotation);
                    return;
                }

        if (logger.get_assertion_level() > AssertionLevel::Inferences)
            return;

        if (logger.get_assertion_level() != AssertionLevel::Off) {
            if (! is_literally_true(lit)) {
                // Annotation precedence: the explicit hint wins if it advertises
                // anything; else the emit's own advertisement (a named fat witness
                // carrying its own hint_sexpr / hint_name); else the call site's
                // fallback. A bare emit closure advertises nothing, so it resolves
                // straight to the fallback.
                auto annotation = hint_annotation(logger, hint, hint_annotation(logger, emit, fallback_annotation));
                logger.emit_under_reason(AssertProofRule{}, WPBSum{} + 1_i * lit >= 1_i, ProofLevel::Current, reason, annotation);
            }
            return;
        }

        if (then_rup == ThenRUP::Yes) {
            overloaded{
                [&](const TrueLiteral &) {},                                                                                       //
                [&](const FalseLiteral &) {},                                                                                      //
                [&]<typename T_>(const VariableConditionFrom<T_> & cond) { logger.names_and_ids_tracker().need_proof_name(cond); } //
            }
                .visit(simplify_literal(logger.names_and_ids_tracker(), lit));
        }
        auto t = logger.temporary_proof_level();
        if constexpr (emit_returns_rup_hints<Emit_>) {
            auto rule = emit_explicit_steps(logger, emit, reason);
            if (then_rup == ThenRUP::Yes)
                logger.infer_using_hinted_rup(lit, rule, reason);
        }
        else {
            emit_explicit_steps(logger, emit, reason);
            if (then_rup == ThenRUP::Yes) {
                // This needs the steps, which are not in the constraint's group.
                ProofLogger::ReasoningForConstraint unhinted{&logger, nullptr};
                logger.infer(lit, JustifyUsingRUP{}, reason);
            }
        }
        logger.forget_proof_level(t);
    }

    /**
     * \brief The mode-dispatched back end for a JustifyUsingCases inference.
     *
     * The `cases` counterpart of ProofLogger::infer's JustifyUsingRUP arm, and
     * deliberately not built on infer_explicitly: the one `cases` line concludes
     * the inference at the current level, so there is no temporary level to open
     * or to forget. Forgetting one would delete the propagator's own temporary
     * lines from earlier in the same call, which a propagator such as Knapsack
     * keeps and refers back to across several inferences.
     *
     *   - above AssertionLevel::Inferences: nothing;
     *   - assertion mode: assert the inference under its reason, annotated by
     *     the resolved hint;
     *   - eager mode: one `cases` line deriving the inferred literal under the
     *     reason, over \c case_variables.
     *
     * The conclusion is built from \c lit here rather than by the caller, so a
     * NotInRange conclusion that cannot become a single range literal can fall
     * back to one per-value line, exactly as ProofLogger::infer does.
     *
     * \ingroup Innards
     */
    template <typename CaseVariable_, typename Hint_>
    auto infer_by_cases(ProofLogger & logger, const Literal & lit, std::span<const CaseVariable_> case_variables, const ReasonLiterals & reason,
        const Hint_ & hint, const std::optional<AssertionAnnotation> & fallback_annotation = std::nullopt) -> void
    {
        if (const auto * cond = std::get_if<IntegerVariableCondition>(&lit))
            if (cond->op == VariableConditionOperator::NotInRange)
                if (! logger.names_and_ids_tracker().can_represent_range_literal_for(cond->var)) {
                    for (Integer val = cond->value; val <= cond->upper_value; ++val)
                        infer_by_cases(logger, cond->var != val, case_variables, reason, hint, fallback_annotation);
                    return;
                }

        if (logger.get_assertion_level() > AssertionLevel::Inferences)
            return;

        if (is_literally_true(lit))
            return;

        if (logger.get_assertion_level() != AssertionLevel::Off) {
            logger.emit_under_reason(
                AssertProofRule{}, WPBSum{} + 1_i * lit >= 1_i, ProofLevel::Current, reason, hint_annotation(logger, hint, fallback_annotation));
            return;
        }

        logger.emit_cases_proof_line_under_reason(reason, WPBSum{} + 1_i * lit >= 1_i, case_variables, ProofLevel::Current);
    }
}

#endif
