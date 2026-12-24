#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROOFS_PROOF_MODEL_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROOFS_PROOF_MODEL_HH

#include <gcs/constraint_id.hh>
#include <gcs/expression.hh>
#include <gcs/innards/proofs/names_and_ids_tracker-fwd.hh>
#include <gcs/innards/proofs/proof_logger-fwd.hh>
#include <gcs/innards/proofs/proof_model-fwd.hh>
#include <gcs/innards/proofs/pseudo_boolean.hh>
#include <gcs/innards/proofs/reification.hh>
#include <gcs/objective.hh>
#include <gcs/proof.hh>

#include <memory>
#include <optional>
#include <vector>

namespace gcs::innards
{
    /**
     * \brief How to name a proof-only integer variable's bit literals to match
     * cake_pb_cp's value-flag scheme, instead of the default `p[index_name][b]`:
     * value bit b becomes `v[id][indices..._b][value_annotation]` and a
     * two's-complement variable's sign bit becomes `v[id][indices...][sign_annotation]`
     * (required when the range is negative). The bits are still the variable's bits;
     * only their names change. Passing one to create_proof_only_integer_variable also
     * makes the variable a free bit-sum (no OPB bound lines), matching how cake encodes
     * these auxiliaries. Mirrors NamesAndIDsTracker::create_proof_flag_values.
     */
    struct CakeBitNaming
    {
        ConstraintID id;
        std::vector<long long> indices;
        std::string value_annotation;
        std::optional<std::string> sign_annotation;

        // Which flag family the bits render in: the default `v[id][...]` (Values,
        // matching create_proof_flag_values, e.g. arg_sort/sort/value_precede) or
        // cake's `x[id][...]` (Indices, matching create_proof_flag). cake's
        // multiply/divide/modulus encoders name their magnitude bits
        // x[id][axis_i][bin], so those magnitude variables set this to true so the
        // bit-product cutting-planes resolve against cake's flags unchanged.
        bool use_indices_family = false;
    };

    /**
     * \brief An objective variable as `coefficient * variable + constant`,
     * over a variable with bits of its own.
     *
     * The objective line is always written this way, whatever the objective
     * variable is: a view `sX + c` contributes X's own bits, and its offset
     * becomes the objective's constant, so no view ever gets a bit vector on
     * the objective's account. Anything that has to restate the objective, such
     * as the `e` line after a `soli` or the bound before a conclusion, spells
     * it the same way --- over X's bits even if a constraint has registered the
     * view since (issue #1206).
     *
     * A constant objective has no variable at all, only its constant, and its
     * objective line is `min: c ;`. Every solution is then optimal (#1230).
     */
    struct ObjectiveLinearForm final
    {
        std::optional<SimpleIntegerVariableID> variable;
        Integer coefficient;
        Integer constant;

        /// The variable part, `coefficient * variable`, or nothing for a
        /// constant objective.
        [[nodiscard]] auto variable_term() const -> WPBSum;
    };

    /**
     * \brief The linear form of an objective variable.
     */
    [[nodiscard]] auto objective_linear_form(const IntegerVariableID &) -> ObjectiveLinearForm;

    class ProofModel
    {
    private:
        struct Imp;
        std::unique_ptr<Imp> _imp;

        auto advance_constraint_counter(const ProofLineLabel * const label = nullptr) -> ProofLineNumber;

        // Build the constraint label `c[constraint_id][role]` (printed with a
        // leading @). Returns a ProofLineLabel (not a ProofLine): the result is
        // streamed as a definition prefix and used as a count-robust reference;
        // it is never a numeric line.
        auto emit_constraint_label(const std::string & constraint_id, const std::string & role) -> ProofLineLabel;

        // Claim each of these labels for the rows about to be emitted, throwing
        // ProofError if any is already taken (or if the pack repeats one): a label
        // is how a proof step cites a row, so two rows sharing one leaves both
        // uncitable. Called with the whole pack up front, rather than once per row,
        // so a rejected pair does not leave its first row behind in the OPB.
        //
        // Called only from the ConstraintID-taking add_labelled_constraint
        // overloads, so it covers the c[id][role] namespace and nothing else. The
        // variable-encoding namespaces (@i[name][...], @w[X][c][...], @po[index][...]) are out of
        // scope on purpose: those rows may be deleted and re-emitted to keep the
        // proof database small.
        auto claim_labels(const std::vector<std::string> & labels) -> void;

        // Register a bits encoding (allocate/name the bit literals, track bounds)
        // without emitting anything to the OPB. The shared "register" half of
        // set_up_bits_variable_encoding and create_proof_only_integer_variable_in_proof;
        // the registered bits are then readable via the tracker's each_bit. With a
        // CakeBitNaming the bit literals are named in cake's value-flag scheme.
        auto register_bits_variable_encoding(
            SimpleOrProofOnlyIntegerVariableID, Integer, Integer, const std::string &, const std::optional<CakeBitNaming> & = std::nullopt) -> void;

        auto set_up_bits_variable_encoding(
            SimpleOrProofOnlyIntegerVariableID, Integer, Integer, const std::string &, const std::optional<CakeBitNaming> & = std::nullopt) -> void;

        auto set_up_direct_only_variable_encoding(SimpleOrProofOnlyIntegerVariableID, Integer, Integer, const std::string &) -> void;

        // Send any pending OPB text on to the file. A no-op until
        // write_preamble has run; emitting methods call it when they finish,
        // and a missed call is harmless (the text simply rides along until
        // the next one).
        auto write_out_pending() -> void;

    public:
        /**
         * \name Constructors, destructors, and the like.
         */
        ///@{
        explicit ProofModel(const ProofOptions &, NamesAndIDsTracker &);
        ~ProofModel();

        auto operator=(const ProofModel &) -> ProofModel & = delete;
        ProofModel(const ProofModel &) = delete;

        ProofModel(ProofModel &&) noexcept;
        auto operator=(ProofModel &&) noexcept -> ProofModel &;
        ///@}

        /**
         * \name Definitions, for proofs.
         */
        ///@{

        /**
         * Add a pseudo-Boolean constraint to a Proof model. Returns void: to
         * reference the constraint later, add it by @label (add_labelled_constraint),
         * never by line number.
         */
        auto add_constraint(const WPBSumLE & ineq, const std::optional<HalfReifyOnConjunctionOf> & half_reif = std::nullopt) -> void;

        /**
         * Add a pair of pseudo-Boolean constraints representing an equality to a
         * Proof model. Returns void --- see the inequality overload above.
         */
        auto add_constraint(const WPBSumEq & eq, const std::optional<HalfReifyOnConjunctionOf> & half_reif = std::nullopt) -> void;

        /**
         * Add a CNF definition to a Proof model.
         */
        auto add_constraint(const Literals & lits) -> void;

        /**
         * \brief Emit a `* constraint <type> <id>` comment marking the start of a
         * constraint's block of OPB definitions. Called once per constraint by
         * the driver that installs it, rather than per row: a constraint's rows
         * are emitted (near enough) contiguously, so one header gives every row
         * provenance. The rows themselves carry no comments; a row's finer
         * identity, where it matters, is its @c[id][role] label.
         */
        auto begin_constraint_block_comment(const std::string & constraint_type, const ConstraintID & constraint_id) -> void;

        /**
         * \brief Like add_constraint for an equality, but emits an @label on each
         * half --- \c c[constraint_id][role_le] on the LE half and \c [role_ge]
         * on the GE half --- and returns those labels, so the proof references
         * the halves by label rather than by line number. The labels must match
         * what \c cake_pb_cp emits for this constraint.
         *
         * Returns `{LE-half, GE-half}`, as the unlabelled overload does.
         *
         * Claims both labels through \ref claim_labels before emitting either, so
         * a pair whose roles collide with an earlier row of the same constraint ---
         * or with each other --- is rejected whole, rather than leaving the LE half
         * behind in the OPB.
         *
         * Part of moving every constraint reference off line numbers and onto
         * labels.
         */
        auto add_labelled_constraint(const ConstraintID & constraint_id, const std::string & role_le, const std::string & role_ge,
            const WPBSumEq & eq, const std::optional<HalfReifyOnConjunctionOf> & half_reif = std::nullopt) -> std::pair<ProofLine, ProofLine>;

        /**
         * \brief Add a single inequality under a caller-supplied @label, returning
         * that label as the ProofLine. `label` is the full label body (e.g.
         * \c i[X][ge0][f]); used for the variable-encoding @i labels, whose shape
         * (\c i[name][...][f|r]) the caller builds rather than the c[id][role] form.
         *
         * Does no label-uniqueness checking: that lives in the ConstraintID
         * overload below, which is what every constraint uses. A caller reaching
         * this overload directly is naming a row in some other namespace (a
         * variable encoding, a flag definition), where a repeat may be deliberate.
         */
        auto add_labelled_constraint(
            const std::string & label, const WPBSumLE & ineq, const std::optional<HalfReifyOnConjunctionOf> & half_reif = std::nullopt) -> ProofLine;

        /**
         * \brief Add an equality under a caller-supplied pair of @labels, one per
         * half, each the full label body. For callers whose labels are not
         * c[id][role]-shaped (the tracker's view-link definitions); constraints
         * use the ConstraintID overload instead.
         *
         * As the single-label overload above, this does no uniqueness checking;
         * the ConstraintID overload is where a constraint's roles are checked.
         */
        auto add_labelled_constraint(const std::string & label_le, const std::string & label_ge, const WPBSumEq & eq,
            const std::optional<HalfReifyOnConjunctionOf> & half_reif = std::nullopt) -> std::pair<ProofLine, ProofLine>;

        /**
         * \brief Add a CNF clause under a caller-supplied @label, returning that
         * label as the ProofLine, so a later proof step references the clause by
         * name. A clause whose only content is a statically-true literal collapses
         * to the trivially-true `sum >= 0`. The labelled counterpart of the plain
         * \c add_constraint(Literals) (which, returning void, cannot be referenced).
         */
        auto add_labelled_constraint(const std::string & label, const Literals & lits) -> ProofLine;

        /**
         * \brief Like add_constraint for a single inequality, but emits @c[id][role]
         * and returns that label as the ProofLine, so the proof references it by
         * label. The role must match what \c cake_pb_cp emits.
         *
         * Claims the label through \ref claim_labels, so a role that does not name
         * everything its loops vary over --- and therefore repeats --- throws
         * ProofError at model-definition time rather than producing an .opb with
         * repeated names (see #604).
         */
        auto add_labelled_constraint(const ConstraintID & constraint_id, const std::string & role, const WPBSumLE & ineq,
            const std::optional<HalfReifyOnConjunctionOf> & half_reif = std::nullopt) -> ProofLine;

        /**
         * \brief Encode `flag ⇔ ineq` in OPB by emitting both halves of the equivalence:
         * the forward implication `flag → ineq` and the reverse `¬flag → ¬ineq`. The
         * reverse half is the integer negation of `ineq`.
         *
         * Replaces the common pattern of writing the two halves by hand, which makes
         * it easy to forget one direction (leaving the flag UP-free under solution
         * extension) or to compute the negation incorrectly.
         */
        auto add_two_way_reified_constraint(const WPBSumLE & ineq, const ProofFlag & flag) -> std::pair<ProofLine, ProofLine>;

        /**
         * \brief Create a fresh proof flag and fully reify it against `ineq` in one
         * go: equivalent to `create_proof_flag` followed by
         * `add_two_way_reified_constraint`.
         */
        [[nodiscard]] auto create_proof_flag_fully_reifying(const std::string & flag_name, const WPBSumLE & ineq) -> ProofFlag;

        /**
         * \brief As create_proof_flag_fully_reifying, but names the flag cake's
         * position-indexed `x[id][i1_i2..][annotation?]` (see create_proof_flag with
         * an index list) and emits the two implication halves under the labels
         * `x[..][r]` (flag -> ineq) and `x[..][f]` (~flag -> ~ineq), matching cake.
         *
         * The `x` prefix reflects that the flag is position-indexed, not that it is
         * reified: cake names count's fully-reified flags `x[...]` (scalar flags would
         * be `b[...]`). The halves carry raw `@` labels, matching cake (and the
         * variable-encoding @i labels). See issue #354.
         */
        [[nodiscard]] auto create_proof_flag_fully_reifying(const ConstraintID & id, const std::vector<long long> & indices,
            const std::optional<std::string> & annotation, const WPBSumLE & ineq) -> ProofFlag;

        /**
         * \brief As the position-indexed create_proof_flag_fully_reifying above, but
         * names the flag cake's value-indexed `v[id][v1_v2..][annotation?]` (see
         * create_proof_flag_values), with halves under `v[..][r]` / `v[..][f]`.
         * nvalue's per-value occurrence flag is the first consumer. See #354.
         */
        [[nodiscard]] auto create_proof_flag_values_fully_reifying(const ConstraintID & id, const std::vector<long long> & values,
            const std::optional<std::string> & annotation, const WPBSumLE & ineq) -> ProofFlag;

        ///@}

        /**
         * \name Support variables and flags.
         */
        ///@{

        /**
         * Create a variable ID that is used only in proof definitions, not state.
         *
         * With a CakeBitNaming, the variable's bits are named in cake_pb_cp's
         * value-flag scheme (see CakeBitNaming) and nothing is emitted to the OPB
         * (the variable is a free bit-sum, matching how cake encodes such an
         * auxiliary); its eq/ge atoms are then introduced lazily in the proof when
         * first used. Without one, the encoding (with OPB bound constraints) is
         * written as usual under the default `p[index_name][b]` names.
         */
        [[nodiscard]] auto create_proof_only_integer_variable(Integer, Integer, const std::string &, const IntegerVariableProofRepresentation enc,
            const std::optional<CakeBitNaming> & = std::nullopt) -> ProofOnlySimpleIntegerVariableID;

        /**
         * When, in a proof, a create_proof_only_integer_variable_in_proof variable's
         * bound lines appear.
         */
        enum class InProofBounds
        {
            /**
             * Later, wherever the owner needs them. The variable's bounds are
             * therefore not available to a need_gevar boundary pin, which would be
             * a top-of-proof RUP line with nothing to propagate from, so
             * note_bounds_not_trivially_derivable suppresses the pins.
             */
            WhenTheOwnerNeedsThem,
            /**
             * At the top of the proof, ahead of every atom of the variable --- the
             * caller derives them, by `pol` over rows the OPB does have, before it
             * lets anything create an atom. A boundary pin then propagates from
             * them exactly as it would from OPB bound rows, so the pins stay.
             */
            BeforeTheFirstAtom
        };

        /**
         * Create a bits-encoded proof-only variable whose encoding is NOT emitted
         * to the OPB. The bits are registered (named, usable in proof expressions)
         * but the model asserts nothing about them; the caller introduces the
         * variable's meaning inside the proof (see ProofLogger::introduce_bits_of).
         * The bits analogue of NamesAndIDsTracker::create_literals_for_introduced_variable_value.
         * With a `pb_base`, the variable's bits, atoms and atom labels are named
         * after it rather than its index (NamesAndIDsTracker::track_variable_pb_base).
         */
        [[nodiscard]] auto create_proof_only_integer_variable_in_proof(Integer, Integer, const std::string &,
            InProofBounds = InProofBounds::WhenTheOwnerNeedsThem, const std::optional<std::string> & pb_base = std::nullopt)
            -> ProofOnlySimpleIntegerVariableID;

        /**
         * Register a bits encoding for an already-state-allocated integer variable
         * WITHOUT emitting anything to the OPB, so the caller can define the
         * variable's meaning inside the proof (ProofLogger::introduce_bits_of).
         * Unlike set_up_integer_variable (which asserts the bound constraints in the
         * OPB), this keeps the variable a free bit-sum, so a proof that introduces it
         * as a conservative extension stays chain-portable against cake_pb_cp's OPB.
         * The variable keeps its solver state, so it can still drive propagation ---
         * the combination the pure proof-only
         * create_proof_only_integer_variable_in_proof cannot provide.
         *
         * With a CakeBitNaming the bits render in cake_pb_cp's value-flag scheme (as
         * for create_proof_only_integer_variable): modulus registers its quotient state
         * variable this way so its bits ARE cake's free axis-0 magnitude x[id][0_*][bin].
         */
        auto register_state_variable_bits_in_proof(
            const SimpleIntegerVariableID &, Integer, Integer, const std::string &, const std::optional<CakeBitNaming> & = std::nullopt) -> void;

        [[nodiscard]] auto create_proof_flag(const std::string & stem) -> ProofFlag;

        /**
         * cake_pb_cp reifies every integer operand's sign atoms uniformly, so a
         * constant operand k carries the same ge0/ge1/eq0 atom family as a
         * variable, named `n[k][ge0]` / `n[k][ge1]` / `n[k][eq0]`, with each ge
         * atom pinned to its truth value by its `@n[k][geN][f]` / `[r]` rows and
         * eq0 defined from the ge pair exactly as for a variable. See issue #483.
         */
        struct CakeConstantAtoms
        {
            ProofFlag ge0;
            ProofFlag ge1;
            ProofFlag eq0;
        };

        /**
         * The pinned atom family for a constant operand, emitting the flags and
         * their pin rows on a constant's first use and returning the same flags
         * for every later use (the names are global to the model, like cake's).
         */
        [[nodiscard]] auto cake_constant_atoms(Integer) -> CakeConstantAtoms;

        /**
         * Create a position-indexed flag named `x[id][i1_i2..][annotation?]`,
         * conforming to cake_pb_cp's naming for verified encodings. See
         * NamesAndIDsTracker::create_proof_flag(const ConstraintID &, const std::vector<long long> &, ...).
         */
        [[nodiscard]] auto create_proof_flag(const ConstraintID & id, const std::vector<long long> & indices,
            const std::optional<std::string> & annotation = std::nullopt) -> ProofFlag;

        /**
         * Create a scalar flag named `b[id][annotation]`, conforming to cake_pb_cp's
         * naming for verified encodings. See
         * NamesAndIDsTracker::create_proof_flag(const ConstraintID &, const std::string &).
         */
        [[nodiscard]] auto create_proof_flag(const ConstraintID & id, const std::string & annotation) -> ProofFlag;

        /**
         * Create a value-indexed flag named `v[id][v1_v2..][annotation?]`,
         * conforming to cake_pb_cp's naming. See
         * NamesAndIDsTracker::create_proof_flag_values.
         */
        [[nodiscard]] auto create_proof_flag_values(const ConstraintID & id, const std::vector<long long> & values,
            const std::optional<std::string> & annotation = std::nullopt) -> ProofFlag;

        /**
         * Set up proof logging for an integer variable with the specified bounds,
         * that is being tracked inside State.
         *
         * With a CakeBitNaming the bits are named in cake's value-flag scheme and no
         * OPB bound lines are emitted (a free bit-sum), as for
         * create_proof_only_integer_variable --- for a State variable that is internal
         * to a constraint and that cake encodes as a proof-only auxiliary (e.g.
         * ArgSort's sorted-value variables). The atoms are then introduced lazily in
         * the proof. Without one, the usual `i[name][b]` bits and @i[name][lb]/[ub]
         * bounds are written.
         */
        auto set_up_integer_variable(SimpleIntegerVariableID, Integer, Integer, const std::string &,
            const std::optional<IntegerVariableProofRepresentation> &, const std::optional<CakeBitNaming> & = std::nullopt) -> void;

        /**
         * State that we are solving an optimisation problem, with the given
         * objective.
         */
        auto set_objective(const Objective &) -> void;

        /**
         * State that we might be enumerating, and specify the variables to preserve.
         */
        auto preserve(std::vector<IntegerVariableID> vars) -> void;

        ///@}

        /**
         * Open the OPB file and write everything that must precede the
         * constraints: the objective (min: or max:) line and the preserved:
         * projection line. Everything emitted afterwards goes straight to the
         * file rather than accumulating in memory, so call this as soon as
         * the objective and preserve list are known and every variable they
         * mention has been set up -- in a solve, after
         * Problem::create_state_for_new_search and before
         * Problem::create_propagators. Calling set_objective or preserve after
         * this throws. The objective line is written over a variable's own
         * bits, deviewed, with the view's constant as the objective's
         * constant; a constant objective has no variable, and its line is the
         * constant alone (see objective_linear_form).
         *
         * Optional: finalise() does it on your behalf (with everything still
         * buffered, and the objective and preserve list set at any point) if
         * nothing called it earlier.
         */
        auto write_preamble() -> void;

        /**
         * Finish writing the model. Must be called once, immediately before
         * proof writing starts.
         */
        auto finalise() -> void;

        /**
         * How many constraints do we have? Used to generate the proof header
         * inside a proof log.
         */
        [[nodiscard]] auto number_of_constraints() const -> ProofLineNumber;

        /**
         * Provide access to information about variables.
         */
        [[nodiscard]] auto names_and_ids_tracker() -> NamesAndIDsTracker &;

        /**
         * Provide access to information about variables.
         */
        [[nodiscard]] auto names_and_ids_tracker() const -> const NamesAndIDsTracker &;
    };
}

#endif
