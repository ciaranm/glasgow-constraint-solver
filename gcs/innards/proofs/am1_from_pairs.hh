#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_INNARDS_PROOFS_AM1_FROM_PAIRS_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_INNARDS_PROOFS_AM1_FROM_PAIRS_HH

#include <gcs/innards/proofs/proof_line.hh>
#include <gcs/innards/proofs/proof_logger-fwd.hh>
#include <gcs/innards/proofs/proof_only_variables.hh>

#include <optional>
#include <variant>
#include <vector>

namespace gcs::innards
{
    /**
     * \brief Deliberate corruptions of a clique derivation, for testing only.
     *
     * \ingroup Innards
     */
    namespace am1_from_pairs_mutation
    {
        /// Emit the honest derivation.
        struct None
        {
        };
        /// Claim the members are all inactive rather than at most one active
        /// --- the "bound + 1 must fail" check for a rule whose content is a
        /// number.
        struct ClaimOneMore
        {
        };
    }

    using Am1FromPairsMutation = std::variant<am1_from_pairs_mutation::None, am1_from_pairs_mutation::ClaimOneMore>;

    /**
     * \brief Merge the pairwise at-most-ones of a clique into the clique
     * inequality: given `~a_p + ~a_q >= 1` for every pair in the database,
     * derive `sum over members of a_p <= 1`.
     *
     * Cutting planes needs an induction for this, growing the clique one member
     * at a time, because summing every pair and dividing once rounds to
     * `ceil(k/2)` rather than `k - 1` from four members on. A `cases` step over
     * the members needs none of that: where some member is active, its
     * at-most-ones propagate every other member inactive, and where none is,
     * the inequality holds trivially. VeriPB settles each member on its own in
     * that order, so the step costs `O(k)` RUP checks and never reaches the
     * brute-force phase, however large the clique. Each member's negative
     * branch fails, and VeriPB's unhinted implication check for it once scanned
     * the whole database, which made Disjunctive's edge-finding on `la01` check
     * over a hundred times slower than with the cutting-planes induction this
     * replaced. Since VeriPB-dev `c43847a8` that check goes through occurrence
     * lists, and `la01` checks in 5.0 s against the induction's 4.1 s.
     *
     * Nothing here cites the at-most-ones, so they need only be in the database
     * when this is called, at whatever level the caller put them. Each must
     * really be the at-most-one for its pair, or something that propagates at
     * least as strongly; with one missing the step is rejected. The caller must
     * also give pairwise distinct members: a repeat is a coefficient-two term,
     * and means something else entirely. Members that are constants are
     * dropped from the case list, and are the caller's to account for.
     *
     * `guard`, if given, is a literal every input at-most-one carries as an
     * extra disjunct --- `~a_p + ~a_q + g >= 1` --- so that what is derived is
     * "at most one of these, *or* the guard": `sum a_p <= 1 + (k-1) g`, written
     * with the guard negated to keep every coefficient positive. The `k - 1` is
     * what the induction used to land on, and callers sum folds over cliques of
     * different sizes relying on it: such a sum carries `sum (k_f - 1)` of the
     * guard, and getting back to a coefficient of one means dividing by exactly
     * that.
     *
     * The returned line is emitted at `level`. Writes only derivations: no
     * ProofModel is reachable from here, so nothing can add to the OPB.
     *
     * \ingroup Innards
     */
    [[nodiscard]] auto recover_am1_from_pairs(ProofLogger &, const std::vector<ProofLiteralOrFlag> & members, ProofLevel,
        const std::optional<ProofLiteralOrFlag> & guard = std::nullopt, Am1FromPairsMutation mutation = am1_from_pairs_mutation::None{}) -> ProofLine;
}

#endif
