#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROOFS_PROOF_LOGGER_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROOFS_PROOF_LOGGER_HH

#include <gcs/innards/assertion_hints.hh>
#include <gcs/innards/justification.hh>
#include <gcs/innards/proofs/names_and_ids_tracker-fwd.hh>
#include <gcs/innards/proofs/proof_line.hh>
#include <gcs/innards/proofs/proof_logger-fwd.hh>
#include <gcs/innards/proofs/proof_model-fwd.hh>
#include <gcs/innards/proofs/pseudo_boolean.hh>
#include <gcs/innards/proofs/reification.hh>
#include <gcs/innards/reason.hh>
#include <gcs/innards/state-fwd.hh>
#include <gcs/objective.hh>
#include <gcs/proof.hh>
#include <gcs/variable_condition.hh>

#include <map>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <vector>

namespace gcs::innards
{
    using Subproof = std::function<auto(ProofLogger &)->void>;

    struct RUPProofRule
    {
        std::optional<std::vector<ProofLine>> lines = std::nullopt;

        /// Only used to choose hints, if there are no `lines`, under
        /// ProofOptions::emit_rup_group_hints.
        RUPNeeds needs = RUPNeeds::ReasoningConstraint;
        std::vector<ProofLine> also_needs = {};
    };

    struct AssertProofRule
    {
    };

    struct ImpliesProofRule
    {
        std::optional<ProofLine> line;
    };

    using ProofRule = std::variant<RUPProofRule, AssertProofRule, ImpliesProofRule>;

    /**
     * \brief Which of VeriPB's two constraint sets a clause the search derives
     * should end up in.
     *
     * VeriPB splits its constraint database into a *core* set and a *derived*
     * set. Deleting a derived constraint is free; deleting a core constraint
     * needs a deletion check first --- a demonstration that what is left of the
     * core still implies the constraint being removed --- and only constraints
     * in the core count towards that check.
     *
     * Everything the solver derives lands in the derived set, which is what we
     * want: the search deletes an enormous number of lines, and each one being
     * free to delete is why forget_proof_level can do it with a `del range`.
     * The exception is a clause we intend to *use* as the reason a core
     * constraint may go away. The blocking clause a `solx` adds is core, so
     * deleting it needs something in the core that implies it, and the
     * backtrack clause for the subtree that solution was found in is exactly
     * such a clause.
     *
     * \sa ProofLogger::backtrack, and dev_docs/solution-clause-deletion.md
     */
    enum class ClauseSet
    {
        Derived, ///< Leave it in the derived set: free to delete, no use as a deletion witness.
        Core     ///< Move it to the core set, so it can justify deleting a solution-excluding clause.
    };

    using ProofGoal = std::variant<ProofLine, std::string>;
    // No ostream operator for ProofGoal: a ProofLine goal is a constraint
    // reference and must be emitted relative to the current line, which needs
    // the logger's counter. ProofLogger::emit_subproofs renders it.

    class ProofLogger
    {
    private:
        struct Imp;
        std::unique_ptr<Imp> _imp;

        auto advance_proof_line_number() -> ProofLineNumber;

        auto record_proof_line(ProofLineNumber line, ProofLevel level) -> ProofLineNumber;

        // Note a line that the search derives, for constraint-group RUP hints.
        auto note_if_root_inference(
            const ProofLine &, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLevel, const ReasonLiterals & reason) -> void;

        // Note one half of a flag's definition, for constraint-group RUP hints.
        auto record_flag_definition(const ProofLiteralOrFlag & reif, ProofLineNumber line) -> ProofLineNumber;

        // Will a step without named lines be hinted with groups?
        [[nodiscard]] auto hinted_with_groups(const RUPProofRule &) const -> bool;

        // The lines and groups for such a step. Every condition in the step
        // must already have its proof name, since the hints have to include
        // the definitions.
        auto append_group_hints_to(
            std::string &, const RUPProofRule &, const ReasonLiterals & reason, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> & ineq) -> void;

        // Note a line that opens a subproof or a goal, and that a subproof's
        // lines, from the given one onwards, are gone.
        auto note_subproof_opening_line(ProofLineNumber) -> void;
        auto note_end_of_subproof(ProofLineNumber) -> void;

        // Mark the hints of a RUP step as sufficient, if the checker is one
        // that knows about markers.
        auto append_rup_hint_marker_to(std::string &) const -> void;

        auto end_proof() -> void;

        auto emit_subproofs(const std::map<ProofGoal, Subproof> & subproofs) -> auto;

        auto log_stacktrace() -> void;

        auto move_to_core(const ProofLine & line) -> void;

        class AssumedReasonLiteralFilter;

        auto emit_assumed_unit(const VariableConditionFrom<SimpleIntegerVariableID> &, int level) -> ProofLine;

        auto define_abbreviated_reason() -> void;

    public:
        /**
         * \name Constructors, destructors, and the like.
         */
        ///@{

        explicit ProofLogger(const ProofOptions &, NamesAndIDsTracker &);
        ~ProofLogger();

        auto operator=(const ProofLogger &) -> ProofLogger & = delete;
        ProofLogger(const ProofLogger &) = delete;

        ProofLogger(ProofLogger &&) noexcept;
        auto operator=(ProofLogger &&) noexcept -> ProofLogger &;

        ///@}

        /**
         * Stop writing the OPB file, and start writing the proof. Must be
         * called exactly once, after the proof model is finalised, and
         * before anything else.
         */
        auto start_proof(const ProofModel &) -> void;

        /**
         * Log that a solution has been found.
         */
        auto solution(const std::vector<std::pair<IntegerVariableID, Integer>> & all_variables_with_values,
            const std::optional<std::pair<Objective, Integer>> & objective_and_value) -> void;

        /**
         * Log that we are backtracking.
         *
         * Pass \c ClauseSet::Core when the subtree being left behind had a
         * solution excluded anywhere inside it. The backtrack clause is then
         * moved into VeriPB's core set, where it can serve as the deletion
         * check for every `solx` blocking clause and every deeper backtrack
         * clause recorded at the level this frame is about to forget: it
         * implies all of them, the solutions and subtrees they speak about
         * lying under the very guesses it forbids.
         */
        auto backtrack(const std::vector<Literal> & guesses, ClauseSet = ClauseSet::Derived) -> void;

        /**
         * Derive a learned nogood --- the clause forbidding the given conjunction
         * of decisions --- as a persistent (ProofLevel::Top) RUP line, returning
         * its proof line. Used when restart learning records a nogood as the stack
         * unrolls: the clause is RUP from the refutation still in scope, and being
         * at Top it survives the restart's forget. Like backtrack() but kept.
         *
         * A restart unwind is the one place a frame discards the level below it
         * without deriving a backtrack clause of its own, so when that level
         * holds core clauses these nogoods are what has to justify deleting
         * them: each is a subset of the backtrack clause of the sibling it was
         * learned from, and so implies it. Pass \c ClauseSet::Core to put them
         * where that check can see them: a nogood is something the search
         * derived, not part of any variable's encoding, so nothing else does it.
         */
        auto emit_learned_nogood(const std::vector<Literal> & decisions, ClauseSet = ClauseSet::Derived) -> ProofLine;

        /**
         * Log that we have reached an unsatisfiable conclusion at the end of the proof.
         */
        auto conclude_unsatisfiable(bool is_optimisation) -> void;

        /**
         * Log that we have found at least one solution, but possibly have not performed a complete search.
         */
        auto conclude_satisfiable() -> void;

        /**
         * Log that we have found at least one solution, and that we have performed a complete search.
         */
        auto conclude_complete_enumeration(Integer number_of_solutions) -> void;

        /**
         * Log that we have reached an optimality conclusion at the end of the
         * proof, with the objective's value as the posted objective measures it.
         */
        auto conclude_optimality(const Objective & objective, Integer value) -> void;

        /**
         * Log that we have found some bounds but not proved optimality at the
         * end of the proof. The root bound is the best value the objective
         * could take at the root (its lower bound when minimising, its upper
         * bound when maximising), and the incumbent is the best value found,
         * both as the posted objective measures them.
         */
        auto conclude_bounds(const Objective & objective, Integer root_bound, Integer incumbent) -> void;

        /**
         * Log that we have not reached a conclusion at the end of the proof.
         */
        auto conclude_none() -> void;

        /**
         * Log, if necessary, that we have inferred a particular literal. A range
         * conclusion (a NotInRange condition) on a plain, bits-encoded integer
         * variable is a single proof line `~[var in lo..hi] >= 1` emitted under the
         * reason, in place of one `var != v` line per removed value; views and
         * direct-only-encoded variables fall back to per-value emission.
         * Also pass an assertion annotation.
         */
        auto infer(const Literal & lit, const Justification & why, const ReasonLiterals & reason,
            const std::optional<AssertionAnnotation> & annotation = std::nullopt) -> void;

        /**
         * Log that we have inferred a literal by RUP under the reason, with
         * the given rule's hints. This is infer()'s plain-RUP arm for a
         * caller that knows which lines the RUP needs. The logger puts the
         * units for the root-true literals it leaves out in front of them,
         * so `rule` names only what the inference itself needs. It adds no
         * abbreviated reason's definition: reasons are abbreviated only at
         * ProofLevel::Temporary, and this RUP is at the current level, after
         * any AbbreviateReason guard is gone. So the lines in `rule` must not
         * be ones written under an abbreviated reason's flag, whose reverse
         * half would not be cited (#1471). A rule without lines is exactly
         * infer(lit, JustifyUsingRUP{}, reason).
         */
        auto infer_using_hinted_rup(const Literal & lit, const RUPProofRule & rule, const ReasonLiterals & reason) -> void;

        /**
         * \brief While one of these is alive, whatever is written belongs to
         * the given constraint, for constraint-group RUP hints (see
         * ProofOptions::emit_rup_group_hints).
         *
         * A RUP that does not name lines is hinted with that constraint's
         * group, and other lines become members of it. A null constraint means
         * that neither happens. The constraint ID must outlive this. The logger
         * may be null.
         */
        class ReasoningForConstraint
        {
        private:
            ProofLogger * const _logger;
            const ConstraintID * _previous = nullptr;

        public:
            ReasoningForConstraint(ProofLogger * const logger, const ConstraintID * const constraint_id);
            ~ReasoningForConstraint();

            ReasoningForConstraint(const ReasoningForConstraint &) = delete;
            auto operator=(const ReasoningForConstraint &) -> ReasoningForConstraint & = delete;
        };

        /**
         * \brief Has this line been deleted? Only known when writing
         * constraint-group RUP hints, and not for a line given by its label.
         */
        [[nodiscard]] auto line_was_deleted(const ProofLine &) const -> bool;

        /**
         * \brief Write a `grpa` line, which adds groups and lines to a group.
         * None of the lines may have been deleted.
         *
         * It derives no constraint, so it does not get a line number.
         */
        auto emit_rup_hint_group_add(const std::string & name, const std::vector<std::string> & groups, const std::vector<ProofLine> & lines) -> void;

        /**
         * \brief Return the current <em>active proof level</em> &mdash; the
         * integer depth used to tag proof lines.
         *
         * Lines are tagged at one of three depths when emitted:
         * <ul>
         *   <li>\c ProofLevel::Top &rarr; depth 0 (always, regardless of
         *       the active level).</li>
         *   <li>\c ProofLevel::Current &rarr; the active proof level
         *       returned by this function.</li>
         *   <li>\c ProofLevel::Temporary &rarr; one above the active proof
         *       level (\c active_proof_level + 1).</li>
         * </ul>
         *
         * The active level changes as search descends (via
         * \c enter_proof_level) and is restored on backtrack. Use this
         * function to capture and later restore the level in helpers
         * that need to operate at a different depth temporarily.
         */
        [[nodiscard]] auto proof_level() -> int;

        /**
         * \brief Return the depth at which \c ProofLevel::Temporary lines
         * are currently being tagged &mdash; i.e. <em>active proof level +
         * 1</em>.
         *
         * This does <strong>not</strong> push a new level &mdash; it only
         * tells you where Temporary lines will land. To actually push,
         * call \c enter_proof_level(<em>n</em>) with <em>n</em> greater
         * than the current active level.
         *
         * The intended use is the simple emit-then-forget pattern at root:
         * grab \c t = \c temporary_proof_level(), emit some Temporary
         * lines, then call \c forget_proof_level(<em>t</em>) to delete
         * just those. Using this pattern inside a context that itself
         * uses Temporary lines (e.g. inside a \c JustifyExplicitly
         * <tt>{…, ThenRUP::Yes}</tt> callback) is unsafe because the helper's forget will also
         * delete the surrounding context's Temporary lines &mdash;
         * isolate via \c enter_proof_level instead.
         */
        [[nodiscard]] auto temporary_proof_level() -> int;

        /**
         * \brief Set the active proof level to the given depth.
         *
         * Affects how subsequent emissions are tagged: \c Current lines
         * go to the new depth, \c Temporary to depth+1, \c Top still to
         * depth 0. The internal tracking vector is resized to fit if
         * needed.
         *
         * Typical use: temporarily isolate a helper's intermediates from
         * the surrounding scope. Save \c proof_level(); call
         * \c enter_proof_level(<em>saved</em>+1) to push one level deeper;
         * do the work (intermediates record at <em>saved</em>+2 via
         * Temporary); call \c forget_proof_level(<em>saved</em>+2) to
         * delete only the helper's intermediates; call
         * \c enter_proof_level(<em>saved</em>) to restore.
         *
         * The state is a single integer rather than a stack &mdash; the
         * caller is responsible for symmetric restore.
         */
        auto enter_proof_level(int depth) -> void;

        /**
         * \brief Emit deletion commands for every proof line currently
         * tagged at the given depth, then clear the tracking for that
         * depth.
         *
         * Constraints deleted this way can no longer be referenced by
         * later \c pol or \c rup steps &mdash; using a deleted line ID
         * elsewhere in the proof will fail VeriPB at parse time. Top
         * (depth 0) lines should never be forgotten; \c Current and
         * \c Temporary lines are forgotten on backtrack and at the end
         * of explicit-justification scopes respectively.
         */
        auto forget_proof_level(int depth) -> void;

        /**
         * \brief Take every variable's current bounds as given, for as long
         * as the active proof level lasts.
         *
         * Only for a state the proof has as a consequence of the formula alone:
         * no guesses, so that each bound is a unit the proof can derive from
         * what it already has, rather than something that holds only under a
         * decision. The search calls this at the root of each pass, once
         * propagation has reached a fixpoint.
         *
         * From then until \c forget_proof_level forgets the active level, a
         * line written under a reason leaves out each reason literal that
         * states one of those bounds exactly (`x >= lb` or `x < ub + 1`, or
         * `x = v` for a variable fixed at `v`), as long as the line is checked
         * by unit propagation: an unhinted `rup`, an `a`, or a hinted `rup`,
         * which gets the units added to its hints. An `ia` keeps its literals,
         * because it is checked against the one line it cites. A bound still at
         * its declared value is left out when
         * NamesAndIDsTracker::order_literal_holds_at_top says the proof already
         * has it. Any other bound gets its unit written down, at this level, the
         * first time a line leaves it out, so every omission is backed by a
         * line VeriPB has checked.
         *
         * Does nothing when assertions are on: the external justifier is not
         * yet told about the units.
         */
        auto assume_current_bounds(const State &) -> void;

        /**
         * \brief While one of these is alive, lines keep every reason literal,
         * as if assume_current_bounds had not been called.
         *
         * For a justification whose later steps rely on its lines spelling the
         * reason out in full: a `pol` that expects a reason literal's term to
         * cancel against one of the opposite sign, say, or a hinted `rup` that
         * cites such a sum. Leaving the literal out of the first line makes it
         * stronger, but the sum no longer cancels, and what is left over needs a
         * unit the later step has no way to see.
         */
        class KeepAssumedReasonLiterals
        {
        private:
            ProofLogger & _logger;

        public:
            explicit KeepAssumedReasonLiterals(ProofLogger &);
            ~KeepAssumedReasonLiterals();

            KeepAssumedReasonLiterals(const KeepAssumedReasonLiterals &) = delete;
            auto operator=(const KeepAssumedReasonLiterals &) -> KeepAssumedReasonLiterals & = delete;
        };

        /**
         * \brief While one of these is alive, a temporary line written under
         * exactly this reason names one extension variable in its place.
         *
         * The variable is defined, on first use, as the conjunction of the
         * reason's literals, at the temporary level the lines go to. It is
         * therefore deleted together with every line that names it. The line
         * the justification finally infers is at the current level, so it
         * keeps the whole reason, as does an `ia`, which has to match the line
         * it cites term for term.
         *
         * This is opt-in, per justification. A smaller proof is not always a
         * faster check, so only hold one where measurement says it pays; see
         * dev_docs/abbreviated-reasons.md. A justification that combines its
         * lines with lines written outside the guard under the same reason
         * must not hold one, because the terms would no longer cancel.
         */
        class AbbreviateReason
        {
        private:
            ProofLogger & _logger;
            bool _active;

        public:
            AbbreviateReason(ProofLogger &, const ReasonLiterals &);
            ~AbbreviateReason();

            AbbreviateReason(const AbbreviateReason &) = delete;
            auto operator=(const AbbreviateReason &) -> AbbreviateReason & = delete;
        };

        /**
         * Emit the specified text as a comment.
         */
        auto emit_proof_comment(const std::string &) -> void;

        /**
         * Given a PB constraint C and a conjunction of literals L, return the native
         * PB constraint encoding L => C
         */
        auto reify(const WPBSumLE &, const HalfReifyOnConjunctionOf &) -> WPBSumLE;

        /**
         * Get the current proof line ID (i.e. the next one to be used.
         */
        auto get_current_proof_line() -> ProofLineNumber;

        /**
         * Emit the specified text as a proof line. An optional label is written as a
         * leading `@<label>` (legal before any rule -- pol, rup, red, ia, ...), binding
         * the label to the constraint the line produces, as an OPB `@label` does.
         */
        auto emit_proof_line(const std::string &, ProofLevel level, const std::optional<ProofLineLabel> & label = std::nullopt) -> ProofLine;

        /**
         * Emit a proof step, with a specified rule. An optional label is written as a
         * leading `@<label>` binding it to the constraint the rule adds.
         */
        auto emit(const ProofRule & rule, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLevel level,
            const std::optional<AssertionAnnotation> & assertion_hint = std::nullopt, const std::optional<ProofLineLabel> & label = std::nullopt)
            -> ProofLine;

        /**
         * Emit a proof step, with a specified rule.
         */
        auto emit_under_reason(const ProofRule & rule, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLevel level,
            const ReasonLiterals &, const std::optional<AssertionAnnotation> & assertion_hint = std::nullopt) -> ProofLine;

        /**
         * Emit a RUP proof step for the specified expression, not subject to
         * any reasons.
         */
        auto emit_rup_proof_line(const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLevel level) -> ProofLine;

        /**
         * Emit a RUP proof step for the specified expression, subject to a
         * given reason.
         */
        auto emit_rup_proof_line_under_reason(const ReasonLiterals &, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLevel level)
            -> ProofLine;

        /**
         * Emit a `cases` proof step deriving the specified expression by case
         * analysis over `case_variables`, subject to a given reason. VeriPB checks
         * that, for every assignment to the case variables, the (reason-reified)
         * conclusion is trivial, in the database, RUP, or implied by a database
         * constraint, and expands the step to plain lines during elaboration.
         * Each branch must be automatically provable, so this suits
         * selector-style "exactly one of these holds" reasoning, not
         * cross-variable cutting-planes case splits.
         *
         * The case list names variables, not literals: each entry is written as
         * the variable it names, in positive polarity, so `x != v` and `x == v`
         * split on the same atom. Entries naming a variable already listed are
         * dropped, as VeriPB requires the variables to be distinct, and so are
         * literals that fold to a constant, which have no variable to split on.
         * Atoms that have no proof name yet are introduced, as for the
         * conclusion.
         */
        auto emit_cases_proof_line_under_reason(const ReasonLiterals &, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &,
            std::span<const ProofFlag> case_variables, ProofLevel level) -> ProofLine;

        /**
         * As above, with case variables that are literals or flags.
         */
        auto emit_cases_proof_line_under_reason(const ReasonLiterals &, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &,
            std::span<const ProofLiteralOrFlag> case_variables, ProofLevel level) -> ProofLine;

        /**
         * Like `emit_rup_proof_line_under_reason`, but returns the deview-form
         * line of the just-emitted RUP rather than the V-form line itself.
         *
         * When the input WPBSum has no view operands, the V-form and
         * deview-form coincide, and this is equivalent to the non-deview
         * variant.
         *
         * Use this when a propagator wants to RUP a constraint that
         * mentions a view, and then immediately use that constraint as a
         * pol-side operand. The propagator's pol coefficients were chosen
         * assuming the operand is in deview / "as if the view had been
         * substituted by its underlying" form; without the rewrite, the
         * V-form constraint emitted by the RUP step doesn't match those
         * coefficients and the pol cancellation fails.
         */
        auto emit_rup_proof_line_under_reason_then_deview(
            const ReasonLiterals &, const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLevel level) -> ProofLine;

        /**
         * Emit a RED proof step for the specified expression.
         */
        auto emit_red_proof_line(const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &,
            const std::vector<std::pair<ProofLiteralOrFlag, ProofLiteralOrFlag>> & witness, ProofLevel level,
            const std::optional<std::map<ProofGoal, Subproof>> & subproofs = std::nullopt) -> ProofLine;

        /**
         * Emit a proof by contradiction (`pbc`) of the specified expression.
         * Opening the subproof adds the expression's negation, so inside the
         * subproof `get_current_proof_line()` names it until something else is
         * emitted. The subproof's last line must be a contradiction: the step
         * names it (`qed : -1;`), so VeriPB will not close the subproof by RUP.
         * The step then adds the expression itself. Use this rather than a RED
         * step with an empty witness and a `proofgoal #1`.
         */
        auto emit_pbc_proof_line(const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLevel level, const Subproof & subproof) -> ProofLine;

        /**
         * Emit a RED proof step for flag => specified expresion, creating a half reification.
         */
        auto emit_red_proof_lines_forward_reifying(const SumLessThanEqual<Weighted<PseudoBooleanTerm>> & ineq, ProofLiteralOrFlag reif,
            ProofLevel level, const std::optional<std::map<ProofGoal, Subproof>> & subproof = std::nullopt) -> ProofLine;

        /**
         * Emit a RED proof step for ~flag => ~specified expresion, creating a reverse half reification.
         */
        auto emit_red_proof_lines_reverse_reifying(const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLiteralOrFlag, ProofLevel level,
            const std::optional<std::map<ProofGoal, Subproof>> & subproof = std::nullopt) -> ProofLine;

        /**
         * Emit a pair of RED proofs step for the specified expression, fully reified on the specified flag.
         */
        auto emit_red_proof_lines_reifying(const SumLessThanEqual<Weighted<PseudoBooleanTerm>> &, ProofLiteralOrFlag, ProofLevel level)
            -> std::pair<ProofLine, ProofLine>;

        /**
         * \brief Introduce a bits-encoded proof-only variable as equal to a
         * normalized linear form, as a conservative extension --- Wietze Koops's
         * decomposition of the form into bits in 2m redundancy steps (top-down,
         * each bit `e_k <-> running-remainder >= 2^k` as a single-literal-witness
         * red), prefixed by two pol lines deriving the form's own bounds from
         * its operands' OPB bound rows (which is what lets veripb discharge the
         * two top-step redundancy goals for any operand shape). \c target must
         * have been created with
         * ProofModel::create_proof_only_integer_variable_in_proof, with a range
         * covering the form's: its value bits must reach the form's maximum, and
         * if the form's minimum is negative the target must be signed with
         * `-2^S` at most that minimum (a signed target runs the same
         * construction shifted by `2^S`, with `~sign` as the top bit). The
         * form's terms should be integer variables and constants: terms without
         * OPB bound rows (views, flags, literals) forfeit the derived bound
         * lines, leaving the top goals to unit propagation, which stalls for
         * some operand shapes.
         *
         * Returns `{BinEnc(target) >= form, BinEnc(target) <= form}` --- the last
         * two reds --- so the caller can reference the variable's bound-defining
         * lines (e.g. an end = start + length proxy's end_ge / end_le).
         */
        [[nodiscard]] auto introduce_bits_of(const SumOf<Weighted<PseudoBooleanTerm>> & linear_form, SimpleOrProofOnlyIntegerVariableID target,
            ProofLevel level) -> std::pair<ProofLine, ProofLine>;

        auto create_proof_flag(const std::string &) -> ProofFlag;

        auto create_proof_flag_reifying(const SumLessThanEqual<Weighted<PseudoBooleanTerm>> & ineq, const std::string & name, ProofLevel level)
            -> std::tuple<ProofFlag, ProofLine, ProofLine>;

        /**
         * Provide access to information about variables.
         */
        [[nodiscard]] auto names_and_ids_tracker() -> NamesAndIDsTracker &;

        /**
         * As above, for a caller that only reads. Exists so that resolving a
         * constraint row's label --- which is a const query on the tracker ---
         * does not have to launder away constness to ask.
         */
        [[nodiscard]] auto names_and_ids_tracker() const -> const NamesAndIDsTracker &;

        /**
         * Delete a specified range of ids.
         * NB: This uses half-open range semantics, so "from" is included but "up_to" is excluded.
         */
        auto delete_range(ProofLine from, ProofLine up_to) -> void;

        /**
         * \brief Delete these lines, wherever they were recorded.
         *
         * For a caller that emitted something at ProofLevel::Top and then found
         * it had nothing to cite it with. Top is never forgotten, so a line
         * abandoned there stays live for the rest of the proof and taxes every
         * later unhinted RUP --- which is what issue #666 was, and what
         * \ref forget_proof_level does for every other level.
         *
         * One `del id` each rather than a range, the lines needing neither to be
         * contiguous nor to be all of anything. So they must not already have
         * been deleted: `del id` errors on a deleted id where `del range` skips
         * it, which is why forget_proof_level uses ranges and this does not.
         */
        auto delete_proof_lines(const std::vector<ProofLine> &) -> void;

        /**
         * Write a number of spaces equal to current_indent.
         */
        auto write_indent() -> void;

        /**
         * Get the level enum controlling how much of the proof will be asserted
         * instead of fully justified.
         */
        auto get_assertion_level() -> AssertionLevel;
    };
}

#endif
