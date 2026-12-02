#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_JUSTIFY_NOT_IN_RANGE_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_JUSTIFY_NOT_IN_RANGE_HH

#include <gcs/innards/proofs/proof_logger.hh>

#include <optional>
#include <vector>

namespace gcs::innards
{
    // Make a `~[pruned in lo..hi]` conclusion derivable across an equality between
    // `pruned` and `other`. A range literal asserts only order atoms, never bits,
    // so on its own the conclusion cannot cross the bit-sum equality; this emits
    // the two ge-layer bound lemmas
    //
    //     pruned >= lo          ->  other >= other_lo
    //     other >= other_hi + 1 ->  pruned >= hi + 1
    //
    // each of which is RUP by Theorem 2.9 of Matthew's thesis (contradictory
    // constraints on binary sums): its negation supplies a *lower* bound on one
    // operand against an *upper* bound on the other, across a row that is their
    // difference, which always unit propagates to contradiction. Their
    // *conclusions* mention no range literal, which is what lets any literal
    // sharing these endpoints reuse them; the emitted lines are still written
    // under the caller's reason, which does name the range literal, and are
    // Temporary, so they do not persist past the conclusion.
    //
    // [other_lo, other_hi] are the bounds the range forces on `other` through the
    // equality; for a plain `pruned = other` they are [lo, hi].
    //
    // **The pairing is the hypothesis, and a sign-flipped link does not satisfy
    // it.** Against `pruned = -other` the row is a sum rather than a difference,
    // the negation supplies two bounds on the same side, and the configuration is
    // outside the theorem -- with a measured non-propagating instance, see the
    // Theorem 2.9 section of dev_docs/large-domains.md. Abs' negative branch is
    // that case and uses pol instead (abs/justify.cc); do not reach for this
    // helper with a mirrored pairing and expect it to hold.
    //
    // Either operand may be a view, and a wrap does not disturb that hypothesis.
    // The lemmas name no bit vector, only order conditions on the two operands, so
    // they are emitted over whichever encoded variable each operand resolves to --
    // a registered view's own, matching the representation the model states the
    // equality in (dev_docs/view-proof-logging.md invariant 1). The sign that has
    // to match is the one on the link between the two *operands*, not the one on
    // either view's wrap: a negated view has the matching negation in the model's
    // own equality line, so `pruned = other` stays a difference row however either
    // side is wrapped.
    //
    // `other` must be equality-linked to `pruned` in the proof model. Pass the same
    // reason the caller hands to infer_not_in_range.
    //
    // `under` is for a link that holds only under a guard, which is what an
    // equality that is one arm of a choice looks like: In's `V_i = var` holds
    // only when V_i's selector is true, and so does ArrayMinMax's
    // `result = var_i`. The guard rides along as one more `!flag` term on each
    // lemma. That weakens both without disturbing what makes them RUP: the
    // negation sets the flag, and the model's half-reified rows then supply the
    // same pair of opposing bounds --- across the same difference --- that the
    // unconditional case gets outright.
    auto justify_not_in_range_across_equality(ProofLogger & logger, const ReasonLiterals & reason, const IntegerVariableID & pruned, Integer lo,
        Integer hi, IntegerVariableID other, Integer other_lo, Integer other_hi, const std::optional<ProofFlag> & under = std::nullopt) -> void;

    // The same conclusion as one `cases` step, for an equality that holds
    // outright (or, as for In and ArrayMinMax, once the caller's earlier steps
    // have forced its selector): split on [other >= other_lo] and
    // [other >= other_hi + 1]. Each of the lemmas above was there only to fix
    // the polarity of one of these order atoms, because the reason's range
    // literal is a disjunction of them and unit propagation cannot split on it.
    // In each branch the negated conclusion puts pruned inside [lo, hi], and the
    // branch's bound on other then opposes it across the difference row: the
    // same Theorem 2.9 configuration the lemmas rest on, or, with other inside
    // [other_lo, other_hi], the reason's range literal is falsified.
    //
    // Not for a guarded link (`under`): there the atoms matter only under the
    // guard, and listed alongside the caller's own case variables they would
    // be split on in every other branch too.
    [[nodiscard]] auto case_variables_across_equality(const IntegerVariableID & other, Integer other_lo, Integer other_hi)
        -> std::vector<ProofLiteralOrFlag>;
}

#endif
