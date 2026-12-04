#include <gcs/constraints/innards/recover_am1.hh>
#include <gcs/exception.hh>

#include <gcs/proof.hh>

using namespace gcs;
using namespace gcs::innards;

using std::vector;

auto gcs::innards::recover_am1(ProofLogger & logger, ProofLevel level, const vector<IntegerVariableCondition> & atoms) -> ProofLine
{
    if (logger.get_assertion_level() > AssertionLevel::Off)
        return ProofLine{};

    if (atoms.size() < 2)
        // An at-most-one over fewer than two atoms is vacuous; the caller should
        // handle it directly. Needing at least two atoms is part of the helper's
        // API, not something we expect to relax, so this is unexpected rather
        // than unimplemented.
        throw UnexpectedException{"recover_am1 needs at least two atoms"};

    // By cases on the atoms: in the branch where x == v_k, the encoding makes
    // every other x == v_j false by unit propagation, and with none of them
    // holding the target is satisfied outright. The case list names each atom's
    // variable, and an atom that folds to a constant is left out of it.
    WPBSum at_most_one;
    vector<ProofLiteralOrFlag> case_variables;
    for (const auto & atom : atoms) {
        at_most_one += 1_i * atom;
        case_variables.emplace_back(ProofLiteral{Literal{atom}});
    }
    return logger.emit_cases_proof_line_under_reason({}, move(at_most_one) >= Integer(atoms.size() - 1), case_variables, level);
}
