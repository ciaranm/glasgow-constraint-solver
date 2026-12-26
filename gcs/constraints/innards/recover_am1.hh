#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_RECOVER_AM1_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_RECOVER_AM1_HH

#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/variable_condition.hh>

#include <vector>

namespace gcs::innards
{
    /**
     * \brief Derive the at-most-one over one variable's values: given atoms
     * <em>x != v_0, ..., x != v_{n-1}</em> (negated, as every caller states
     * them), emit <em>&Sigma; (x != v_k) &ge; n - 1</em>, that is, at most one
     * of <em>x == v_k</em> holds.
     *
     * This is one <code>cases</code> step over the atoms. Where <em>x ==
     * v_k</em>, the variable's own encoding makes every other <em>x == v_j</em>
     * false by unit propagation, and where none holds the line is trivially
     * true, so no pairwise at-most-one lines are needed. (Cutting planes needed
     * them, plus a grow-by-one fold with a division per member; and when two of
     * the atoms were one bit in opposite polarities, which a {0,1}-domain
     * variable gives, the fold came out loose and needed a scheme of its own,
     * issue #557. A <code>cases</code> line has neither problem: such a pair
     * names one case variable, and the target's normal form is exact.)
     *
     * Every atom must be over the same variable: that is what lets the
     * encoding do the work. Two atoms that are false outright (a constant equal
     * to two of the values) make the target unsatisfiable, and the line is
     * then derivable only if the database already contradicts itself, which is
     * what issue #171 relied on.
     *
     * The result line is emitted at the requested <code>ProofLevel</code>
     * (typically <code>Top</code> when the helper is called from an
     * initialiser and the result is cached for reuse, or
     * <code>Temporary</code> when it's derived on demand).
     *
     * \param logger  Proof logger to emit the line through.
     * \param level   Proof level for the emitted at-most-one line.
     * \param atoms   The <em>n</em> atoms participating in the at-most-one.
     *                <em>n &ge; 2</em> is required.
     * \return The line number of the global at-most-one line.
     * \throws UnexpectedException if <code>atoms.size() &lt; 2</code>.
     */
    [[nodiscard]] auto recover_am1(ProofLogger & logger, ProofLevel level, const std::vector<IntegerVariableCondition> & atoms) -> ProofLine;
}

#endif
