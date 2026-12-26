#include <gcs/innards/proofs/am1_from_pairs.hh>
#include <gcs/innards/proofs/proof_error.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/pseudo_boolean.hh>

#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

using namespace gcs;
using namespace gcs::innards;

using std::move;
using std::to_string;
using std::vector;

auto gcs::innards::recover_am1_from_pairs(ProofLogger & logger, const vector<ProofLiteralOrFlag> & members, ProofLevel level,
    const std::optional<ProofLiteralOrFlag> & guard, Am1FromPairsMutation mutation) -> ProofLine
{
    auto k = members.size();
    if (k < 2)
        throw ProofError{"a clique needs at least two members, not " + to_string(k)};

    auto claim_one_more = std::holds_alternative<am1_from_pairs_mutation::ClaimOneMore>(mutation);

    logger.emit_proof_comment("clique at-most-one over " + to_string(k) + " members" + (guard ? ", or the guard" : ""));

    // A guarded fold concludes `sum a_p <= 1 + (k-1) g`, stated over `~g` so
    // that no coefficient is negative: `(k-1) ~g = (k-1) - (k-1) g`, which is
    // the same constraint with `k - 1` added to both sides.
    WPBSum clique;
    for (const auto & member : members)
        add_term_to(clique, 1_i, member);
    auto bound = claim_one_more ? 0_i : 1_i;
    if (guard) {
        add_term_to(clique, Integer{static_cast<long long>(k) - 1}, ! *guard);
        bound += Integer{static_cast<long long>(k) - 1};
    }

    // By cases on the members. Where one is active its at-most-ones propagate
    // every other member inactive (and, guarded, the negated conclusion
    // propagates the guard false first); where none is, there is nothing to
    // show.
    return logger.emit_cases_proof_line_under_reason({}, move(clique) <= bound, members, level);
}
