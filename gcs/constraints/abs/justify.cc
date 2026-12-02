#include <gcs/constraints/abs/justify.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/pol_builder.hh>

#include <util/overloaded.hh>

using namespace gcs;
using namespace gcs::innards;

using std::holds_alternative;
using std::variant;
using std::visit;

namespace
{
    // The pol-side item defining a literal: a proof line when the atom has a
    // reified definition, or the literal itself when the atom is primitive
    // (say, the bound coincides with the variable's declared domain boundary,
    // or a 0/1 variable's own bit). The helpers below resolve with either;
    // grabbing the ProofLine alternative unconditionally was issue #446.
    using PolItem = variant<ProofLine, XLiteral>;

    auto add_item(PolBuilder & builder, const PolItem & item, const NamesAndIDsTracker & tracker) -> void
    {
        visit(overloaded{
                  [&](const ProofLine & l) { builder.add(l); },        //
                  [&](const XLiteral & x) { builder.add(x, tracker); } //
              },
            item);
    }

    // PB resolution: sum the operand proof lines (or literal axioms) and
    // saturate, eliminating any literals whose coefficients cancel.
    auto emit_resolution(ProofLogger & logger, const PolItem & a, const PolItem & b, const PolItem & c) -> void
    {
        auto & tracker = logger.names_and_ids_tracker();
        PolBuilder builder;
        add_item(builder, a, tracker);
        add_item(builder, b, tracker);
        add_item(builder, c, tracker);
        builder.saturate().emit(logger, ProofLevel::Temporary);
    }
}

auto gcs::innards::justify_abs_hole_range(ProofLogger & logger, const ReasonLiterals & reason, const IntegerVariableID & v1,
    const IntegerVariableID & v2, Integer lo, Integer hi, ProofLine, ProofLine, ProofLine abs_neg_le, ProofLine) -> void
{
    auto & ids = logger.names_and_ids_tracker();

    // The one crossing unit propagation cannot make: in the v1 < 0 branch,
    // abs_neg_le is v2 <= -v1, a sum row, and v2 >= lo carrying to v1 <= -lo
    // is B = -1 (Theorem 2.9 does not apply). So that resolution stays as a
    // lemma: the model half plus the defining items of the two atoms.
    emit_resolution(logger, abs_neg_le, ids.need_pol_item_defining_literal(v2 >= lo), ids.need_pol_item_defining_literal(v1 >= -lo + 1_i));

    // Then by cases on v1's sign and, for v1 >= 0, on which side of [lo, hi]
    // it lies. With v1 >= 0 the halves are v2 <= v1 and v2 >= v1, difference
    // rows: v1 below lo crosses the first against v2 >= lo, and v1 above hi
    // (what the reason's first range literal leaves) crosses the second against
    // v2 <= hi, both B = 0. With v1 < 0 the lemma gives v1 <= -lo, the reason's
    // second range literal then leaves v1 < -hi, and v2 >= -v1 read as
    // v2 - ~v1 >= 1 crosses that against v2 <= hi (B = 1). Spelled with the
    // two order atoms rather than the range literal, so no range flag has to
    // be defined for this line.
    const ProofLiteralOrFlag splits[] = {ProofLiteral{Literal{v1 >= 0_i}}, ProofLiteral{Literal{v1 >= lo}}};
    logger.emit_cases_proof_line_under_reason(reason, WPBSum{} + 1_i * (v2 < lo) + 1_i * (v2 >= hi + 1_i) >= 1_i, splits, ProofLevel::Temporary);
}

auto gcs::innards::justify_abs_preimage_range(ProofLogger & logger, const ReasonLiterals & reason, const IntegerVariableID & v1,
    const IntegerVariableID & v2, Integer lo, Integer hi, ProofLine, ProofLine, ProofLine abs_neg_le, ProofLine) -> void
{
    auto & ids = logger.names_and_ids_tracker();

    // The negated conclusion puts v1 in [lo, hi], which lies on one side of
    // zero, so one of its two atoms fixes v1's sign bit and enables one pair of
    // halves. The reason, v2 outside abs([lo, hi]), is a disjunction of two
    // order atoms on v2, so this is by cases on the lower one.
    Integer image_lo = lo;
    if (hi < 0_i) {
        // v1 < 0: v1 >= lo carrying to v2 <= -lo crosses v2 <= -v1, a sum row,
        // with B = -1, so that resolution stays as a lemma. The other side,
        // v1 <= hi to v2 >= -hi, is v2 >= -v1 read as v2 - ~v1 >= 1 (B = 1).
        emit_resolution(logger, abs_neg_le, ids.need_pol_item_defining_literal(v1 >= lo), ids.need_pol_item_defining_literal(v2 >= -lo + 1_i));
        image_lo = -hi;
    }
    // (v1 >= 0: the halves v2 <= v1 and v2 >= v1 are difference rows, and
    // both sides are B = 0 crossings, so no lemma is needed.)
    const ProofLiteralOrFlag v2_side[] = {ProofLiteral{Literal{v2 >= image_lo}}};
    logger.emit_cases_proof_line_under_reason(reason, WPBSum{} + 1_i * not_in_range(v1, lo, hi) >= 1_i, v2_side, ProofLevel::Temporary);
}

auto gcs::innards::justify_abs_v2_le_big_m(ProofLogger & logger, IntegerVariableID v1, IntegerVariableID v2, Integer v1_lb, Integer v1_ub,
    Integer big_m, ProofLine abs_nonneg_le, ProofLine abs_neg_le, const ReasonLiterals & reason) -> void
{
    if (holds_alternative<ConstantIntegerVariableID>(v1))
        return;

    auto & ids = logger.names_and_ids_tracker();
    auto v2_ge_M_plus_1 = ids.need_pol_item_defining_literal(v2 > big_m);

    // The v1 bounds are emitted in VIEW form (no deview): abs_nonneg_le /
    // abs_neg_le carry v1 in its view encoding (the OPB holds the view form
    // post-#237), so the resolution only cancels v1's terms if the operand
    // bound is in that same encoding. A deviewed (underlying-variable) bound
    // wouldn't cancel against the view-form halves, leaving v1 terms behind
    // and stranding the closing RUP. Unlike the other consequence-bound
    // helpers -- whose final inference is on the *other* variable, so the
    // auto-RUP closes via the view link regardless -- this bound is on v2 and
    // needs both sign halves to resolve to a clean v2 bound.
    auto v1_upper = logger.emit_rup_proof_line_under_reason(reason, WPBSum{} + 1_i * v1 <= v1_ub, ProofLevel::Temporary);
    emit_resolution(logger, abs_nonneg_le, v1_upper, v2_ge_M_plus_1);

    auto v1_lower = logger.emit_rup_proof_line_under_reason(reason, WPBSum{} + -1_i * v1 <= -v1_lb, ProofLevel::Temporary);
    emit_resolution(logger, abs_neg_le, v1_lower, v2_ge_M_plus_1);
}
