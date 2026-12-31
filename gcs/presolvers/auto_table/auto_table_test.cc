/* The AutoTable presolver, and specifically the size of the table it installs.
 *
 * #809 gave the tabulated extensional propagators access to the compact-table
 * arm, through ExtensionalCompactTable::create_for_auto(), which hands one back
 * only for a table of at least ExtensionalCompactTable::min_tuples --- 64 ---
 * entries. #835 then measured what the suite actually reaches on the AutoTable
 * half of that: 29 tabulations across four tests, the largest 22 tuples, none
 * of them eligible. Replacing that call site with a literal null and running
 * the whole of ctest confirms it: all 801 other tests pass.
 *
 * The fixture below is the one that notices. Three variables of an AllDifferent
 * over 0..7 tabulate to 268 tuples, comfortably the other side of the
 * threshold, and cheaply enough that the subproblem search finding them is not
 * worth measuring.
 *
 * Two things are pinned here, and they are different depths. That the table is
 * *offered* the compact algorithm is what AutoTableStats::compact_table says,
 * and it is what the null above breaks. That the propagator then *takes* it is
 * decided during search --- table::Auto watches 32 wakes first --- and no
 * figure reports it, so it was established by measurement instead: this fixture
 * decides at wake 32 on a mean live set of 28 and adopts. Sabotaging
 * seed_compact_table_from_live_set() to keep one tuple makes the enumeration
 * below disagree with the plain model, which is the standing consequence: the
 * compact filtering runs here, so breaking it fails this test.
 */

#include <gcs/constraints/all_different.hh>
#include <gcs/constraints/comparison.hh>
#include <gcs/constraints/difference.hh>
#include <gcs/constraints/equals.hh>
#include <gcs/constraints/extensional_utils.hh>
#include <gcs/constraints/innards/constraints_test_utils.hh>
#include <gcs/constraints/linear.hh>
#include <gcs/constraints/table.hh>
#include <gcs/presolvers/auto_table.hh>
#include <gcs/presolvers/difference_logic.hh>
#include <gcs/problem.hh>
#include <gcs/solve.hh>

#include <catch2/catch_test_macros.hpp>

#include <fstream>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace gcs;
using namespace gcs::test_innards;

using std::make_optional;
using std::make_shared;
using std::move;
using std::nullopt;
using std::optional;
using std::set;
using std::shared_ptr;
using std::string;
using std::vector;

namespace
{
    /// Six variables over 0..`domain` - 1, two disjoint AllDifferents, a total,
    /// and an ordering to break the symmetry between the two triples. The
    /// tabulated scope is the first AllDifferent's, so the table has one entry
    /// per ordered triple of distinct values that the rest of the model does not
    /// rule out at the root.
    struct Instance
    {
        Integer domain;
        Integer total;
    };

    /// 268 tuples, measured: of the 336 ordered triples of distinct values over
    /// 0..7, that is how many have a completion --- three more distinct values,
    /// the first of them above v[0], totalling 21 with them. The tabulation is
    /// exact here rather than a superset, which is worth knowing when reading
    /// the number but is not what the tests below rest on: they need only that
    /// it is the far side of 64.
    constexpr Instance big{8_i, 21_i};

    /// The same shape over half the domain, and 16 tuples of a possible 24, so
    /// that what separates the two outcomes below is the size of the table and
    /// nothing else about the model.
    constexpr Instance small{4_i, 9_i};

    struct Outcome
    {
        set<vector<long long>> solutions;
        shared_ptr<AutoTableStats> block = make_shared<AutoTableStats>();
    };

    auto enumerate(const Instance & instance, bool presolve, const optional<string> & proof_name) -> Outcome
    {
        Outcome outcome;

        Problem p;
        auto v = p.create_integer_variable_vector(6, 0_i, instance.domain - 1_i, "v");
        p.post(AllDifferent{vector<IntegerVariableID>{v[0], v[1], v[2]}});
        p.post(AllDifferent{vector<IntegerVariableID>{v[3], v[4], v[5]}});
        p.post(WeightedSum{} + 1_i * v[0] + 1_i * v[1] + 1_i * v[2] //
                + 1_i * v[3] + 1_i * v[4] + 1_i * v[5] ==
            instance.total);
        p.post(LessThan{v[0], v[3]});

        if (presolve)
            p.add_presolver(AutoTable{vector<IntegerVariableID>{v[0], v[1], v[2]}, outcome.block});

        solve(
            p,
            [&](const CurrentState & s) -> bool {
                vector<long long> solution;
                for (const auto & var : v)
                    solution.push_back(s(var).raw_value);
                outcome.solutions.emplace(move(solution));
                return true;
            },
            proof_name ? make_optional<ProofOptions>(*proof_name) : nullopt);

        return outcome;
    }
}

TEST_CASE("AutoTable tabulates past the compact table's threshold")
{
    auto tabulated = enumerate(big, true, nullopt);

    // The point of the fixture: below this, create_for_auto() hands back a null
    // and the propagator has only ever had the live-set arm.
    CHECK(tabulated.block->tuples >= innards::ExtensionalCompactTable::min_tuples);
    CHECK(tabulated.block->compact_table);

    // And the answers are the ones the model has without the presolver, which is
    // what says taking the arm was safe: the tabulation, the compact table's
    // support masks and its incremental live-word update all sit between this
    // enumeration and the plain one.
    auto plain = enumerate(big, false, nullopt);
    CHECK(! plain.solutions.empty());
    CHECK(tabulated.solutions == plain.solutions);
}

TEST_CASE("AutoTable below the compact table's threshold gets the live-set arm")
{
    // The same model over half the domain, so that the figure checked above is
    // reporting the size of the table rather than being true of every table.
    auto tabulated = enumerate(small, true, nullopt);

    CHECK(tabulated.block->tuples > 0);
    CHECK(tabulated.block->tuples < innards::ExtensionalCompactTable::min_tuples);
    CHECK(! tabulated.block->compact_table);

    auto plain = enumerate(small, false, nullopt);
    CHECK(! plain.solutions.empty());
    CHECK(tabulated.solutions == plain.solutions);
}

TEST_CASE("A proof of a tabulation past the threshold verifies")
{
    // The tabulation half of #809 is proof-checked through odd_even_sum, which
    // run_test_and_verify.bash runs; this is the AutoTable half of the same
    // thing. The presolver's own derivation is a pair of redundance lines per
    // tuple, and the propagator it installs takes NoHint, so every inference it
    // then makes has to be RUP against them --- including the ones the compact
    // arm is responsible for, which is what is new here.
    const auto proof_name = "auto_table_presolver_compact_arm_test";

    auto tabulated = enumerate(big, true, proof_name);
    REQUIRE(tabulated.block->compact_table);
    CHECK(verify_proof_and_dispose(proof_name));
}

TEST_CASE("Each tuple is named only by the backtrack clauses above it")
{
    // A clause that also named the tuples found before its node was still
    // correct, so no proof check would notice, but the proof then grew with the
    // square of the number of tuples (#1379).
    const auto proof_name = "auto_table_presolver_clause_size_test";
    auto tabulated = enumerate(big, true, proof_name);

    unsigned long long selector_literals = 0;
    {
        std::ifstream proof{string{proof_name} + ".pbp"};
        REQUIRE(proof);
        const string selector = "intr_autotable]";
        for (string line; getline(proof, line);)
            if (line.starts_with("rup "))
                for (auto pos = line.find(selector); pos != string::npos; pos = line.find(selector, pos + 1))
                    ++selector_literals;
    }

    // At most one clause per level of the subproblem's search, which decides at
    // most three variables and so has at most four levels.
    CHECK(selector_literals >= tabulated.block->tuples);
    CHECK(selector_literals <= 4 * tabulated.block->tuples);
    CHECK(verify_proof_and_dispose(proof_name));
}

TEST_CASE("A reused stats block describes the latest run, even one that finds no tuple")
{
    // #1387: a run that finds no tuple returned before deciding compact_table,
    // so a block reused from a run that did get the compact arm still said so.
    auto tabulated = enumerate(big, true, nullopt);
    REQUIRE(tabulated.block->compact_table);

    Problem p;
    auto x = p.create_integer_variable(0_i, 1_i, "x");
    auto y = p.create_integer_variable(0_i, 1_i, "y");
    auto z = p.create_integer_variable(0_i, 1_i, "z");
    p.post(NotEquals{x, y});
    p.post(NotEquals{y, z});
    p.post(NotEquals{x, z});
    p.add_presolver(AutoTable{vector<IntegerVariableID>{x, y, z}, tabulated.block});
    auto solutions = 0;
    solve(
        p,
        [&](const CurrentState &) -> bool {
            ++solutions;
            return true;
        },
        nullopt);

    CHECK(solutions == 0);
    CHECK(tabulated.block->ran);
    CHECK(tabulated.block->tuples == 0);
    CHECK(! tabulated.block->compact_table);
}

// The presolver searches inside an epoch that it then backtracks, so a propagator
// whose first call was in there would lose what it inferred but not its record of
// having been called. AutoTable propagates at the real root first, so that none
// is (#1378). The incremental difference propagator is one that notices: it throws
// if its first call is below a guess. Its own audit is on, since the alternative
// to throwing was a quiet loss of propagation.
TEST_CASE("AutoTable does not disturb the incremental difference propagator")
{
    enum class Donor
    {
        Posted,
        Presolver
    };

    auto run = [](Donor donor, bool autotable, const optional<string> & proof_name) -> Stats {
        Problem p;
        auto x = p.create_integer_variable(0_i, 5_i, "x");
        auto y = p.create_integer_variable(0_i, 5_i, "y");
        auto z = p.create_integer_variable(0_i, 5_i, "z");
        if (donor == Donor::Posted)
            p.post(DifferenceConstraints{{{x, y, -1_i}, {y, z, -1_i}}}.auditing_incremental_propagation(true));
        else {
            p.post(LessThan{x, y});
            p.post(LessThan{y, z});
            p.add_presolver(DifferenceLogic{}.auditing_incremental_propagation(true));
        }
        if (autotable)
            p.add_presolver(AutoTable{{x, z}});

        return solve(p, [](const CurrentState &) { return true; }, proof_name ? make_optional<ProofOptions>(*proof_name) : nullopt);
    };

    for (auto donor : {Donor::Posted, Donor::Presolver}) {
        const auto proof_name = "auto_table_presolver_difference_test";
        auto plain = run(donor, false, nullopt);
        auto tabulated = run(donor, true, proof_name);
        CHECK(plain.solutions == 20);
        CHECK(tabulated.solutions == 20);
        CHECK(tabulated.recursions <= plain.recursions + 1);
        CHECK(verify_proof_and_dispose(proof_name));
    }
}

// As above, for the other propagator that notices. A Table trims each domain to
// the values its column holds once, on its first call, and without that removes
// everything else one value at a time: 360,000 lines of proof here rather than a
// few hundred. The table is not the one being tabulated, and z is unrelated.
TEST_CASE("AutoTable does not lose another table's root trim")
{
    const auto proof_name = "auto_table_presolver_wide_table_test";

    Problem p;
    auto x = p.create_integer_variable(0_i, 10000_i, "x");
    auto y = p.create_integer_variable(0_i, 4_i, "y");
    auto z = p.create_integer_variable(0_i, 1_i, "z");
    p.post(Table{{x, y}, SimpleTuples{{1_i, 0_i}, {2500_i, 1_i}, {5000_i, 2_i}, {7500_i, 3_i}}});
    p.post(LessThan{z, 2_c});
    p.add_presolver(AutoTable{{z}});
    auto stats = solve(p, [](const CurrentState &) { return true; }, make_optional<ProofOptions>(proof_name));
    CHECK(stats.solutions == 8);

    auto lines = 0;
    {
        std::ifstream proof{string{proof_name} + ".pbp"};
        string line;
        while (getline(proof, line))
            ++lines;
    }
    CHECK(lines > 0);
    // Checking a proof that did grow with the width would take minutes.
    REQUIRE(lines < 1000);
    CHECK(verify_proof_and_dispose(proof_name));
}

TEST_CASE("AutoTable on a model that root propagation refutes")
{
    const auto proof_name = "auto_table_presolver_root_refuted_test";

    Problem p;
    auto x = p.create_integer_variable(0_i, 3_i, "x");
    auto y = p.create_integer_variable(0_i, 3_i, "y");
    auto z = p.create_integer_variable(0_i, 3_i, "z");
    p.post(LessThan{x, y});
    p.post(LessThan{y, z});
    p.post(LessThan{z, x});
    auto block = make_shared<AutoTableStats>();
    p.add_presolver(AutoTable{{x, y}, block});
    auto stats = solve(p, [](const CurrentState &) { return true; }, make_optional<ProofOptions>(proof_name));
    CHECK(stats.solutions == 0);
    CHECK(block->ran);
    CHECK(block->tuples == 0);
    CHECK(block->search_nodes == 0);
    CHECK(verify_proof_and_dispose(proof_name));
}
