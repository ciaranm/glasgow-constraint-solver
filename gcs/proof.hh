#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROOF_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROOF_HH

#include <gcs/innards/proofs/proof_logger-fwd.hh>
#include <gcs/innards/proofs/proof_model-fwd.hh>
#include <gcs/lifetime.hh>

#include <memory>
#include <optional>
#include <string>

namespace gcs
{
    /**
     * \brief Filenames for a ProofOptions.
     *
     * \sa ProofOptions
     * \ingroup Core
     */
    struct ProofFileNames final
    {
        /**
         * Construct a ProofFileNames, using the specifed prefix with ".opb", etc appended.
         */
        explicit ProofFileNames(const std::string &);

        std::string opb_file;                          ///< Filename for the OPB model
        std::string proof_file;                        ///< Filename for the proof file
        std::optional<std::string> variables_map_file; ///< Filename for variables mapping file
        std::optional<std::string> s_expr_file;        ///< Filename for the s-expression verified definition
    };

    /**
     * \brief Mode setting for annotated assertions. Each option involves successively less
     * justification.
     *
     * Every level other than Off is work in progress. The levels are meant for an
     * external justifier, which fills in what is asserted and is itself still being
     * written, and the levels are not yet fully designed or implemented. So a proof
     * written above Off is not expected to work in every case yet: VeriPB may reject
     * it, and some constraints do not support every level. Use Off, the default, for a
     * proof that is checked end to end.
     */
    enum class AssertionLevel
    {
        Off = 0,      /// Justify everything; no annotated assertions
        Definitions,  /// Justify backtracking, links, definitions; assert inferences
        Links,        /// Justify backtracking; assert inferences & links; omit definitions
        Inferences,   /// Assert backtracking & inferences; omit links & definitions
        Backtracking, /// Assert backtracking only; omit everything else
    };

    /**
     * \brief Options for a Problem telling it how to produce a proof.
     *
     * \sa Problem
     * \ingroup Core
     */
    struct ProofOptions final
    {
        explicit ProofOptions(const std::string &);
        explicit ProofOptions(const ProofFileNames &);

        // Both spelled out, not just the copy constructor: declaring either one
        // deprecates the implicit definition of the other, which clang reports
        // (-Wdeprecated-copy) and a future standard may remove. Declaring the
        // pair also keeps the move operations suppressed, which is what the
        // user-declared copy constructor already does, so copying stays the only
        // way this gets passed around.
        ProofOptions(const ProofOptions &) = default;
        auto operator=(const ProofOptions &) -> ProofOptions & = default;

        ProofFileNames proof_file_names;           ///< Filenames for OPB, proof, and mapping files
        bool always_use_full_encoding = false;     ///< Always write the full variable encoding to the OPB file
        bool use_compact_boolean_encoding = false; ///< Drop the trivial constant boundary literals (ge_lower, ge_ub+1) from eq-atom definitions
        AssertionLevel assertion_level = AssertionLevel::Off;
        bool assertion_level_set_explicitly = false; ///< Was assertion_level set in code (so it overrides the env var)?

        /// Hint RUP steps with groups of constraints: see set_emit_rup_group_hints.
        bool emit_rup_group_hints = false;
        bool emit_rup_group_hints_set_explicitly = false; ///< Was emit_rup_group_hints set in code (so it overrides the env var)?

        /// Write annotated assertions instead of full justifications. Work in
        /// progress, not expected to work in every case yet: see AssertionLevel.
        ProofOptions & set_assertion_level(AssertionLevel a = AssertionLevel::Inferences)
        {
            assertion_level = a;
            assertion_level_set_explicitly = true;
            return *this;
        }
        /// Always write the full variable encoding to the OPB file.
        ProofOptions & enable_full_encoding(bool e = true)
        {
            always_use_full_encoding = e;
            return *this;
        }
        /// Use the compact boolean encoding: define an eq atom at the variable's
        /// lower (resp. upper) bound as eq <=> ~ge(v+1) (resp. eq <=> ge(v)),
        /// dropping the trivially-true ge(lower) and trivially-false ge(ub+1)
        /// literals. With this off (the default) every eq atom that needs a
        /// definition, including those at the bounds, is defined as
        /// eq <=> ge(v) & ~ge(v+1), so those constant boundary literals are
        /// materialised -- matching cake_pb_cp's eager encoding.
        ///
        /// An eq atom that is already a primitive literal needs no definition,
        /// so it is the same whichever way this is set. In particular, a {0,1}
        /// variable is by default encoded as a single bit b, and its [X = 1] is
        /// b and its [X = 0] is ~b under either setting (as is every value
        /// literal of a DirectOnly proof variable). Its order atom ge(1) is
        /// not an alias of b, though: since issue #554 it is reified over b,
        /// like any other order atom.
        ProofOptions & set_compact_boolean_encoding(bool c = true)
        {
            use_compact_boolean_encoding = c;
            return *this;
        }
        /// Experimental: hint RUP and `cases` steps with groups of constraints. A step that a
        /// constraint takes gets `rup ... : ! ids &c[id] &v[x] &v[y] &cv[id] ;`,
        /// where the ids are the constraint's live scaffolding, `&c[id]` has the
        /// constraint's OPB rows and the lines that it has written since and not
        /// deleted, `&v[x]` has the encoding of a variable in the step, and
        /// `&cv[id]` has all of this for every variable that the constraint has
        /// used. A `cases` step gets the same list, followed by `&ci[id]`,
        /// which has what the constraint has inferred during its current run.
        /// Hints that name lines are also marked with `!`. Backtracking,
        /// learned nogoods and conclusions depend on the whole search, and are
        /// not hinted.
        ///
        /// This is for generating benchmark proofs. It needs a VeriPB with
        /// support for `grpa`, and for groups and markers in both, which no released version
        /// has. Also set by GCS_RUP_GROUPS=1 in the environment.
        ProofOptions & set_emit_rup_group_hints(bool g = true)
        {
            emit_rup_group_hints = g;
            emit_rup_group_hints_set_explicitly = true;
            return *this;
        }
    };

    class Proof
    {
    private:
        struct Imp;
        std::unique_ptr<Imp> _imp;

    public:
        explicit Proof(const ProofOptions &);
        ~Proof();

        auto operator=(const Proof &) -> Proof & = delete;
        Proof(const Proof &) = delete;

        /**
         * \brief The proof logger, for writing proof steps.
         *
         * \warning This is a pointer into this Proof, and is valid only for as
         * long as the Proof is alive.
         */
        [[nodiscard]] auto logger() GCS_LIFETIME_BOUND -> innards::ProofLogger *;

        /**
         * \brief The proof model, for writing OPB-level definitions.
         *
         * \warning This is a pointer into this Proof, and is valid only for as
         * long as the Proof is alive.
         */
        [[nodiscard]] auto model() GCS_LIFETIME_BOUND -> innards::ProofModel *;
    };
}

#endif
