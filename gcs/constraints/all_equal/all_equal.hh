#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_ALL_EQUAL_ALL_EQUAL_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_ALL_EQUAL_ALL_EQUAL_HH

#include <gcs/constraint.hh>
#include <gcs/innards/proofs/proof_line.hh>
#include <gcs/variable_id.hh>

#include <utility>
#include <vector>

namespace gcs
{
    /**
     * \brief Constrain that vars[0] = vars[1] = ... = vars[n-1].
     *
     * Each propagator call prunes every variable to the bounds all the
     * variables share and, if any domain has holes, to the intersection of
     * every variable's domain. This is stronger per call than the equivalent
     * chain of binary Equals constraints, where bound and hole removals
     * would have to ripple along the chain via the propagation queue, one
     * step at a time. At its fixpoint it is GAC, but one call need not reach
     * that fixpoint: over holes a bound can land inside another variable's
     * interval and need a second call.
     *
     * A variable may be repeated, plainly or through views. Repeats are decided
     * once, at the root: they either say nothing, or fix the variable, or
     * cannot hold.
     *
     * \ingroup Constraints
     */
    class AllEqual : public Constraint
    {
    private:
        std::vector<IntegerVariableID> _vars;

        // The two halves of each consecutive pair's equality, if there is a proof.
        std::vector<std::pair<innards::ProofLine, innards::ProofLine>> _pair_lines;

        virtual auto prepare(innards::Propagators &, innards::State &, innards::ProofModel * const) -> bool override;
        virtual auto define_proof_model(innards::ProofModel &, const innards::State &) -> void override;
        virtual auto install_propagators(innards::Propagators &) -> void override;

    public:
        explicit AllEqual(std::vector<IntegerVariableID> vars);

        virtual auto clone() const -> std::unique_ptr<Constraint> override;
        [[nodiscard]] virtual auto s_expr(const innards::ProofModel * const) const -> innards::SExpr override;
        [[nodiscard]] virtual auto constraint_type() const -> std::string override;
    };
}

#endif
