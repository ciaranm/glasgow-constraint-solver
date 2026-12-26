#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_IN_HINTS_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_IN_HINTS_HH

#include <gcs/constraint_id.hh>

#include <string_view>

namespace gcs::innards::hints
{
    /**
     * \brief In's base assertion hint: just the owning constraint.
     *
     * Carried by the per-value prunings, both directions: a value dropped from
     * `var` because no source holds it, and a value dropped from the single
     * supporting source because `var` does not hold it. Either way the
     * derivation rules selectors out by `cases` -- one line over all of them
     * for a value of `var`; for a source, one per other selector, after bound
     * lemmas for dom(var)'s wider intervals, then RUP -- and which of the two
     * it is follows from which variable the asserted literal is about -- `var`
     * or a source.
     *
     * \ingroup Innards
     */
    struct In
    {
        ConstraintID originator;
        static constexpr std::string_view hint_name = "in";
    };

    /**
     * \brief In's "not in this interval" hint, for either range pruning.
     *
     * A range literal asserts only order atoms while the selectors' rows are a
     * bit-sum, so a range conclusion is not RUP on its own: its endpoints have
     * to be carried across the selector's equality first. Pruning `var`, that is
     * the guarded ge-layer bound lemmas of justify_not_in_range_across_equality
     * and then a `cases` line over the selectors; pruning the single supporting
     * source, it is a `cases` line on var's two bound atoms
     * (case_variables_across_equality) once the other selectors are ruled out.
     * Without this subhint either would wear the same wire form as the
     * per-value prunings above -- and telling them apart by noticing that the
     * asserted literal is spelled as a range is keying off literal spelling,
     * which is what the hint vocabulary exists to avoid (issue #866).
     *
     * One subhint for both range prunings, for the same reason the base hint
     * covers both per-value ones: the asserted literal's variable says which,
     * and the two derivations carry the same endpoints across the equality,
     * one in each direction.
     * Nothing beyond the subhint -- the emission is a lambda at the call site,
     * and an external justifier gets the interval, the operands and the
     * selectors from the asserted literal and the reason.
     *
     * \ingroup Innards
     */
    struct InNotInRange : In
    {
        static constexpr std::string_view subhint_name = "not_in_range";
    };
}

#endif
