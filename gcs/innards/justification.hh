#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_JUSTIFICATION_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_JUSTIFICATION_HH

#include <gcs/innards/literal.hh>
#include <gcs/innards/proofs/hints.hh>
#include <gcs/innards/proofs/names_and_ids_tracker-fwd.hh>
#include <gcs/innards/proofs/proof_logger-fwd.hh>
#include <gcs/innards/proofs/proof_only_variables.hh>
#include <gcs/innards/reason.hh>

#include <span>
#include <utility>
#include <variant>

namespace gcs::innards
{
    /**
     * \brief Whether a JustifyExplicitly appends a RUP derivation of the inferred
     * literal after its explicit proof steps, or lets the steps stand alone.
     *
     * This was historically a bare `bool then_rup`; it is spelled as an enum, and is
     * a mandatory argument at every JustifyExplicitly call site, so the proof shape
     * is always legible rather than hidden behind an unlabelled true/false.
     *
     * \ingroup Innards
     * \sa JustifyExplicitly
     */
    enum class ThenRUP
    {
        Yes, ///< emit the explicit steps, then RUP the inferred literal under the reason
        No   ///< the explicit steps stand alone (they conclude the inference themselves)
    };

    /**
     * \brief Specify that an inference can be justified using reverse unit
     * propagation, optionally carrying a typed assertion hint.
     *
     * `JustifyUsingRUP{}` is the bare, nameless RUP (the common case, and the one
     * that lives in the Justification variant). `JustifyUsingRUP{hints::Foo{...}}`
     * is the same RUP inference, but in assertion mode it is asserted under a typed
     * hint (model name plus optional structured fields, e.g. the owning constraint
     * id) built by hint_annotation. The hint never carries explicit proof steps —
     * that is what JustifyExplicitly is for — so in normal (Off) proof mode this is
     * byte-identical to a bare RUP regardless of the hint.
     *
     * \ingroup Innards
     * \sa Justification
     */
    template <typename Hint_ = NoHint>
    struct JustifyUsingRUP
    {
        [[no_unique_address]] Hint_ hint{};
    };

    JustifyUsingRUP() -> JustifyUsingRUP<NoHint>;

    template <typename Hint_>
    JustifyUsingRUP(Hint_) -> JustifyUsingRUP<Hint_>;

    /**
     * \brief Specify that an inference is justified by case analysis, using
     * VeriPB's `cases` rule.
     *
     * The mirror of JustifyUsingRUP for selector-style reasoning: the inferred
     * literal follows because, under each assignment to the \c case_variables,
     * it is automatically provable (trivial, in the database, RUP, or implied by
     * a database constraint) -- typically because under any single selector it
     * is RUP, and with every selector false the model's at-least-one over them
     * fails. The inference is concluded by one `cases` line at the current
     * level, exactly where JustifyUsingRUP would put its RUP line: there are no
     * temporary steps, so unlike JustifyExplicitly it never forgets the caller's
     * temporary lines. It carries an optional typed assertion hint exactly as
     * JustifyUsingRUP does, and in Off proof mode nothing is emitted.
     *
     * The case variables are either proof flags, the common case, or
     * ProofLiteralOrFlag, whose literals name the atoms to split on (say a
     * variable's equality atoms; see case_variables.hh). Only the variable a
     * literal names matters, not its polarity. They are borrowed, not copied:
     * the justification is consumed during the infer call it is passed to, so
     * the span only has to outlive that call. Selector vectors are usually
     * proof-model-only, so a call site that has no logger may pass an empty
     * span.
     *
     * This suits "exactly one of these holds" reasoning, not cross-variable
     * cutting-planes case splits (use JustifyExplicitly there). A split that
     * needs lemmas first is a JustifyExplicitly whose steps end with
     * ProofLogger::emit_cases_proof_line_under_reason.
     *
     * \ingroup Innards
     * \sa JustifyUsingRUP, ProofLogger::emit_cases_proof_line_under_reason
     */
    template <typename Hint_ = NoHint, typename CaseVariable_ = ProofFlag>
    struct JustifyUsingCases
    {
        std::span<const CaseVariable_> case_variables;
        [[no_unique_address]] Hint_ hint{};
    };

    JustifyUsingCases(std::span<const ProofFlag>) -> JustifyUsingCases<NoHint, ProofFlag>;

    template <typename Hint_>
    JustifyUsingCases(std::span<const ProofFlag>, Hint_) -> JustifyUsingCases<Hint_, ProofFlag>;

    JustifyUsingCases(std::span<const ProofLiteralOrFlag>) -> JustifyUsingCases<NoHint, ProofLiteralOrFlag>;

    template <typename Hint_>
    JustifyUsingCases(std::span<const ProofLiteralOrFlag>, Hint_) -> JustifyUsingCases<Hint_, ProofLiteralOrFlag>;

    /**
     * \brief Specify that an inference will be asserted rather than justified.
     *
     * \ingroup Innards
     * \sa Justification
     */
    struct AssertRatherThanJustifying
    {
        explicit AssertRatherThanJustifying()
        {
        }
    };

    /**
     * \brief Specify that an inference does not require justification.
     *
     * \ingroup Innards
     * \sa Justification
     */
    struct NoJustificationNeeded
    {
    };

    /**
     * \brief Justify an inference with *explicit proof steps*, dispatched by proof
     * mode, optionally carrying a typed assertion hint.
     *
     * The pay-for-use, std::function-free explicit-justification interface, mirroring
     * JustifyUsingRUP: both are parameterised on an optional \c Hint_, and the hint
     * means the same thing in both (a typed assertion annotation, orthogonal to how
     * the inference is proved). The difference is the \c emit:
     *
     *   - \c emit is a callable `(const ReasonLiterals &) -> void` that writes the
     *     real proof steps. It is built by value at the call site (a lambda, or a
     *     storable struct with operator() for replay at backtrack time) — no type
     *     erasure, no heap, no std::function. The Simple (proofs-off) tracker never
     *     touches it, so nothing is emitted or materialised when proofs are off.
     *   - \c then_rup picks the proof shape: ThenRUP::Yes emits the steps at a
     *     temporary level then RUPs the inferred literal under the reason; ThenRUP::No
     *     lets the steps conclude the inference themselves.
     *   - The \c emit may return a RUPProofRule instead of nothing. Under
     *     ThenRUP::Yes the closing RUP then cites its lines, so VeriPB propagates
     *     over those alone rather than over everything live, and a rule without
     *     lines keeps the plain RUP. The lines must suffice for the literal as
     *     inferred, taking the reason as given: the logger adds what its own
     *     reason handling needs. Only for a single literal; infer_all refuses it.
     *   - \c hint is the assertion-mode annotation (NoHint by default), resolved by
     *     hint_annotation exactly as for JustifyUsingRUP. In Off mode it is ignored,
     *     so the hint never changes the emitted proof.
     *
     * The only erasure is the future lazy-storage boundary (a per-type emit function
     * pointer).
     *
     * \ingroup Innards
     * \sa Justification
     */
    template <typename Emit_, typename Hint_ = NoHint>
    struct JustifyExplicitly
    {
        Emit_ emit;
        ThenRUP then_rup;
        [[no_unique_address]] Hint_ hint{};
    };

    /**
     * \brief Wrap a JustifyExplicitly's emit so that its temporary lines name one
     * extension variable in place of the reason.
     *
     * `JustifyExplicitly{WithAbbreviatedReason{justify}, ThenRUP::Yes, hint}`
     * runs \c justify under a ProofLogger::AbbreviateReason. It is an opt-in, to
     * be taken only where measurement says it pays: see
     * dev_docs/abbreviated-reasons.md.
     *
     * \ingroup Innards
     * \sa ProofLogger::AbbreviateReason
     */
    template <typename Emit_>
    struct WithAbbreviatedReason
    {
        Emit_ emit;
    };

    template <typename Emit_>
    WithAbbreviatedReason(Emit_) -> WithAbbreviatedReason<Emit_>;

    template <typename Emit_>
    JustifyExplicitly(Emit_, ThenRUP) -> JustifyExplicitly<Emit_, NoHint>;

    template <typename Emit_, typename Hint_>
    JustifyExplicitly(Emit_, ThenRUP, Hint_) -> JustifyExplicitly<Emit_, Hint_>;

    /**
     * \brief Specify why an inference is justified, for proof logging.
     *
     * The plain (emit-free) justifications. Explicit proof steps are supplied by a
     * JustifyExplicitly instead, dispatched by overload resolution rather than
     * carried in this variant.
     *
     * \ingroup Innards
     */
    using Justification = std::variant<JustifyUsingRUP<NoHint>, AssertRatherThanJustifying, NoJustificationNeeded>;
}

#endif
