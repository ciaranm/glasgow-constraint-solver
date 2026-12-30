#include <gcs/constraints/all_different.hh>
#include <gcs/constraints/circuit.hh>
#include <gcs/constraints/comparison.hh>
#include <gcs/constraints/difference.hh>
#include <gcs/constraints/divide.hh>
#include <gcs/constraints/element.hh>
#include <gcs/constraints/equals.hh>
#include <gcs/constraints/in.hh>
#include <gcs/constraints/innards/constraints_test_utils.hh>
#include <gcs/constraints/inverse.hh>
#include <gcs/constraints/linear.hh>
#include <gcs/constraints/modulus.hh>
#include <gcs/constraints/plus.hh>
#include <gcs/constraints/power.hh>
#include <gcs/constraints/table.hh>
#include <gcs/expression.hh>
#include <gcs/presolver.hh>
#include <gcs/presolvers/auto_table.hh>
#include <gcs/problem.hh>
#include <gcs/solve.cc>

#include <catch2/catch_test_macros.hpp>

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <map>
#include <memory>
#include <optional>
#include <ranges>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using namespace gcs;
using namespace gcs::innards;
using namespace gcs::test_innards;

using std::function;
using std::getline;
using std::nullopt;
using std::optional;
using std::pair;
using std::string;
using std::vector;

namespace
{
    // Toggle the GCS_LEARNED_NOGOODS_SCAN env var (read by solve.cc to select the
    // legacy whole-store-scan nogood path) portably: MSVC has no POSIX setenv /
    // unsetenv, and on Windows _putenv_s(name, "") removes the variable.
    auto set_learned_nogoods_scan(bool on) -> void
    {
#if defined(_WIN32)
        _putenv_s("GCS_LEARNED_NOGOODS_SCAN", on ? "1" : "");
#else
        if (on)
            setenv("GCS_LEARNED_NOGOODS_SCAN", "1", 1);
        else
            unsetenv("GCS_LEARNED_NOGOODS_SCAN");
#endif
    }
}

// Every proving case below uses its own proof basename rather than a shared
// one. verify_proof_and_dispose() keeps the files when a proof fails to verify,
// but Catch2's CHECK is non-fatal, so the run carries on into the next case: a
// shared basename would have that case's solve() overwrite the failing proof
// microseconds later, leaving artifacts belonging to whichever case ran last.
// Distinct names also make GCS_PRESERVE_PROOF_FILES=1 yield a usable set from
// this binary rather than a single file.
TEST_CASE("Solve unsat")
{
    const auto proof_name = "solve_test_unsat";

    Problem p;
    auto v = p.create_integer_variable(0_i, 100_i);
    p.post(WeightedSum{} + 1_i * v >= 200_i);

    bool found_solution = false;
    solve(
        p,
        [&](const CurrentState &) -> bool {
            found_solution = true;
            return false;
        },
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(verify_proof_and_dispose(proof_name));
}

TEST_CASE("Solve unsat by model optimisation")
{
    const auto proof_name = "solve_test_unsat_model_optimisation";

    Problem p;
    auto v = p.create_integer_variable(0_i, 100_i);
    p.post(LessThan{1_c, 0_c});
    p.maximise(v);

    bool found_solution = false;
    solve(
        p,
        [&](const CurrentState &) -> bool {
            found_solution = true;
            return false;
        },
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(verify_proof_and_dispose(proof_name));
}

// One wide domain gives us a long descent without the quadratic domain-copy
// storage of thousands of Boolean variables. Rejecting one value at a time
// used to exhaust the C++ call stack well before reaching the first solution.
TEST_CASE("Deep search descends and unwinds without recursion")
{
    Problem p;
    const auto depth = 50000_i;
    auto x = p.create_integer_variable(0_i, depth);
    bool enumerate = false;
    optional<RestartSchedule> restarts;
    SECTION("Stop at the first solution")
    {
    }
    SECTION("Stop with a deep reduced nogood prefix")
    {
        restarts = RestartSchedule::luby(1);
    }
    SECTION("Enumerate through every suspended branch")
    {
        enumerate = true;
    }

    auto expected = depth;
    bool completed = false;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
                           CHECK(s(x) == expected);
                           --expected;
                           return enumerate;
                       },
            .branch = branch_with(variable_order::in_order({x}), value_order::smallest_out()),
            .completed = [&] { completed = true; },
            .restarts = restarts});

    CHECK(stats.max_depth == static_cast<unsigned long long>(depth.raw_value));
    CHECK(stats.solutions == (enumerate ? static_cast<unsigned long long>(depth.raw_value) + 1 : 1));
    CHECK(stats.failures == 0);
    CHECK(completed == enumerate);
}

TEST_CASE("Stopping deep search restores every epoch")
{
    Problem p;
    const auto depth = 20000_i;
    auto x = p.create_integer_variable(0_i, depth + 1_i);
    atomic<bool> abort{false};
    bool stop_by_flag = false;
    SECTION("Trace callback")
    {
    }
    SECTION("Abort flag")
    {
        stop_by_flag = true;
    }

    auto branch = branch_with(variable_order::in_order({x}), value_order::smallest_out());
    unsigned long long backtracks = 0;
    bool completed = false;
    auto stats = solve_with(p,
        SolveCallbacks{.trace = [&](const CurrentState & s) -> bool {
                           if (s.lower_bound(x) != depth)
                               return true;
                           abort = stop_by_flag;
                           return stop_by_flag;
                       },
            .branch = [&](const Problem & problem, State & state, Propagators & propagators) -> BranchCallback {
                auto next = branch(problem, state, propagators);
                return [&, next](const CurrentState & s, const Propagators & props) {
                    auto lower = s.lower_bound(x);
                    if (lower > 0_i)
                        state.on_backtrack([&, lower] {
                            CHECK(state.lower_bound(x) == lower - 1_i);
                            ++backtracks;
                        });
                    return next(s, props);
                };
            },
            .completed = [&] { completed = true; }},
        nullopt, &abort);

    CHECK(stats.max_depth == static_cast<unsigned long long>(depth.raw_value));
    CHECK(backtracks == static_cast<unsigned long long>(depth.raw_value));
    CHECK(stats.solutions == 0);
    CHECK(! completed);
}

TEST_CASE("Suspended branchers see restored state across nested searches")
{
    Problem outer;
    auto x = outer.create_integer_variable(0_i, 200_i);
    auto expected = 200_i;
    auto stats = solve_with(outer,
        SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
                           CHECK(s(x) == expected);
                           Problem inner;
                           auto y = inner.create_integer_variable(0_i, 2_i);
                           auto inner_stats = solve(inner, [&](const CurrentState & t) {
                               CHECK(t(y) >= 0_i);
                               CHECK(t(y) <= 2_i);
                               CHECK(s(x) == expected);
                               return true;
                           });
                           CHECK(inner_stats.solutions == 3);
                           CHECK(s(x) == expected);
                           --expected;
                           return true;
                       },
            .branch = [x](const Problem &, State &, Propagators &) -> BranchCallback {
                return [x](const CurrentState & s, const Propagators &) -> std::generator<IntegerVariableCondition> {
                    if (s.has_single_value(x))
                        co_return;
                    auto lower = s.lower_bound(x);
                    co_yield x != lower;
                    // Read the same CurrentState reference again after the
                    // child search and its nested solves, not just at begin().
                    CHECK(s.lower_bound(x) == lower);
                    co_yield x == lower;
                };
            }});
    CHECK(stats.solutions == 201);
    CHECK(expected == -1_i);
}

// Four variables over three values, pairwise different: unsatisfiable, and
// posted as weak pairwise NotEquals (no Hall pruning) so search must branch and
// hit conflicts rather than wiping out at the root. A luby(1) schedule then
// restarts after almost every conflict, so the search only terminates because
// the growing cutoff eventually exceeds the whole tree --- exercising the
// restart loop and that the proof stays balanced across many restarts.
TEST_CASE("Solve unsat with restarts")
{
    const auto proof_name = "solve_test_unsat_restarts";

    Problem p;
    vector<IntegerVariableID> xs;
    for (int i = 0; i < 4; ++i)
        xs.push_back(p.create_integer_variable(0_i, 2_i));
    for (unsigned i = 0; i < xs.size(); ++i)
        for (unsigned j = i + 1; j < xs.size(); ++j)
            p.post(NotEquals{xs[i], xs[j]});

    bool found_solution = false;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState &) -> bool {
                           found_solution = true;
                           return false;
                       },
            .restarts = RestartSchedule::luby(1)},
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(stats.restarts > 0);
    // Restarts learn nogoods from the refuted regions, and the proof verifies
    // those learned clauses (an unsound one would fail RUP).
    CHECK(stats.learned_nogoods > 0);
    CHECK(verify_proof_and_dispose(proof_name));
}

// As "Solve unsat with restarts" but with binary (2-way) branching:
// value_order::smallest_in yields x==v then x!=v, and the right branch x!=v is
// the negation of the left. Reduced nld-nogoods drop that refutation-flip from
// the recorded path, so this exercises the reduced-extraction code that the
// d-way default branching above leaves untouched. The proof still verifies --- an
// unsound reduction (dropping a literal that is not re-derivable) fails RUP.
TEST_CASE("Solve unsat with restarts and binary branching")
{
    const auto proof_name = "solve_test_unsat_restarts_binary";

    Problem p;
    vector<IntegerVariableID> xs;
    for (int i = 0; i < 5; ++i)
        xs.push_back(p.create_integer_variable(0_i, 3_i));
    for (unsigned i = 0; i < xs.size(); ++i)
        for (unsigned j = i + 1; j < xs.size(); ++j)
            p.post(NotEquals{xs[i], xs[j]});

    bool found_solution = false;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState &) -> bool {
                           found_solution = true;
                           return false;
                       },
            .branch = branch_with(variable_order::dom(p), value_order::smallest_in()),
            .restarts = RestartSchedule::luby(4)},
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(stats.restarts > 0);
    CHECK(stats.learned_nogoods > 0);
    CHECK(verify_proof_and_dispose(proof_name));
}

// As above but with interval (bound-split) branching: value_order::
// split_smallest_first yields x<=v then x>v, and x>v is the negation of x<=v
// (both are order literals, not equalities). The reduced nld-nogoods drop that
// flip just as for the equality case, exercising the bound-literal path of the
// extraction and the entailment 2WL. The proof still verifies.
TEST_CASE("Solve unsat with restarts and interval branching")
{
    const auto proof_name = "solve_test_unsat_restarts_interval";

    Problem p;
    vector<IntegerVariableID> xs;
    for (int i = 0; i < 5; ++i)
        xs.push_back(p.create_integer_variable(0_i, 3_i));
    for (unsigned i = 0; i < xs.size(); ++i)
        for (unsigned j = i + 1; j < xs.size(); ++j)
            p.post(NotEquals{xs[i], xs[j]});

    bool found_solution = false;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState &) -> bool {
                           found_solution = true;
                           return false;
                       },
            .branch = branch_with(variable_order::dom(p), value_order::split_smallest_first()),
            .restarts = RestartSchedule::luby(4)},
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(stats.restarts > 0);
    CHECK(stats.learned_nogoods > 0);
    CHECK(verify_proof_and_dispose(proof_name));
}

// As above but with reject-interval branching: value_order::reject_random_interval
// yields genuine range-condition decisions --- x not_in [lo..hi] then x in [lo..hi],
// the in/out interval-literal vocabulary the range-literal foundation added. Unlike
// the equality, order and bound-split cases above, this drives the whole restart +
// nogood pipeline (guess -> learned-nogood extraction -> reduced-nld -> RUP, plus the
// refined per-literal 2WL watching the learned store) on InRange / NotInRange
// literals, confirming the nogood machinery's test_literal-based watching is range-
// operator-agnostic. The proof must still verify.
TEST_CASE("Solve unsat with restarts and reject-interval branching")
{
    const auto proof_name = "solve_test_unsat_restarts_reject_interval";

    Problem p;
    vector<IntegerVariableID> xs;
    for (int i = 0; i < 5; ++i)
        xs.push_back(p.create_integer_variable(0_i, 3_i));
    for (unsigned i = 0; i < xs.size(); ++i)
        for (unsigned j = i + 1; j < xs.size(); ++j)
            p.post(NotEquals{xs[i], xs[j]});

    bool found_solution = false;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState &) -> bool {
                           found_solution = true;
                           return false;
                       },
            .branch = branch_with(variable_order::dom(p), value_order::reject_random_interval(1)),
            .restarts = RestartSchedule::luby(4)},
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(stats.restarts > 0);
    CHECK(stats.learned_nogoods > 0);
    CHECK(verify_proof_and_dispose(proof_name));
}

// Optimisation with restarts: the incumbent bound persists across restarts, so
// each pass only finds strictly better solutions and the final pass proves
// optimality. Objective-bound dead-ends count as conflicts, so a luby(1)
// schedule restarts here too.
TEST_CASE("Optimise with restarts")
{
    const auto proof_name = "solve_test_optimise_restarts";

    Problem p;
    auto x = p.create_integer_variable(0_i, 2_i);
    auto y = p.create_integer_variable(0_i, 2_i);
    auto z = p.create_integer_variable(0_i, 2_i);
    p.post(NotEquals{x, y});
    p.post(NotEquals{x, z});
    p.post(NotEquals{y, z});
    p.maximise(x);

    optional<Integer> best = nullopt;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
                           best = s(x);
                           return true;
                       },
            .restarts = RestartSchedule::luby(1)},
        ProofOptions{proof_name});

    CHECK(best == optional<Integer>{2_i});
    CHECK(stats.restarts > 0);
    CHECK(verify_proof_and_dispose(proof_name));
}

// Scan-vs-refined differential for the engine-owned learned-nogood store (issue
// #335, stage C-2). The refined per-literal-watch path (the default) must explore
// the identical search and learn the identical nogoods as the legacy whole-store-
// scan path (selected by GCS_LEARNED_NOGOODS_SCAN), since the conversion is
// semantics-preserving. We drive a pigeonhole UNSAT (6 values into 5) with a
// luby(1) schedule -- many restarts, a growing nogood store, and the growable
// catch-up exercised at every restart root -- under deterministic, domain-based
// (degree-independent) branching, and require byte-identical search statistics.
// A missed or spurious inference on the refined path would change the tree.
TEST_CASE("Learned nogoods: refined matches scan under restarts")
{
    auto run = [](bool scan) -> Stats {
        set_learned_nogoods_scan(scan);

        Problem p;
        vector<IntegerVariableID> xs;
        for (int i = 0; i < 6; ++i)
            xs.push_back(p.create_integer_variable(0_i, 4_i));
        for (unsigned i = 0; i < xs.size(); ++i)
            for (unsigned j = i + 1; j < xs.size(); ++j)
                p.post(NotEquals{xs[i], xs[j]});

        return solve_with(p,
            SolveCallbacks{.branch = branch_with(variable_order::dom(p), value_order::smallest_in()), .restarts = RestartSchedule::luby(1)}, nullopt);
    };

    auto refined = run(false);
    auto scan = run(true);
    set_learned_nogoods_scan(false);

    // The instance must actually restart and learn, or the differential is vacuous.
    CHECK(refined.restarts > 0);
    CHECK(refined.learned_nogoods > 0);

    CHECK(refined.recursions == scan.recursions);
    CHECK(refined.failures == scan.failures);
    CHECK(refined.restarts == scan.restarts);
    CHECK(refined.learned_nogoods == scan.learned_nogoods);
    CHECK(refined.solutions == scan.solutions);
}

// The same differential, over a model that contains an idempotence claimant.
//
// The pigeonhole above does not: NotEquals never claims, so every round ends on
// the claim-free replay path, and the claim-gated one -- which for a long time
// fired no refined watches at all -- was never reached. Element claims, so this
// instance reaches it, and on the engine before issue #889 refined and scan part
// company here: 30 restarts and 45 learned nogoods against 29 and 43. It is a
// small copy of `langford --size=11 --restarts=100`, where the same gap is
// 259,103 recursions against 258,670.
//
// Same rules as above: deterministic branching, so the trees can only differ
// through propagation, and the instance has to restart and learn or the
// differential says nothing. dom_then_deg is safe here despite reading degree,
// because the two paths declare the same scope, every variable: the scan path by
// its coarse triggers, and the refined path by scope_only.
TEST_CASE("Learned nogoods: refined matches scan under restarts, with a claimant")
{
    auto run = [](bool scan) -> Stats {
        set_learned_nogoods_scan(scan);

        Problem p;
        const int k = 6;
        vector<IntegerVariableID> position, solution;
        for (int i = 0; i < 2 * k; ++i) {
            position.emplace_back(p.create_integer_variable(0_i, Integer{2 * k - 1}));
            solution.emplace_back(p.create_integer_variable(1_i, Integer{k}));
        }
        p.post(AllDifferent{position});
        for (int i = 0; i < k; ++i) {
            auto i_var = p.create_integer_variable(Integer{i + 1}, Integer{i + 1});
            p.post(Element{i_var, position[i], &solution});
            p.post(Element{i_var, position[i + k], &solution});
            p.post(Plus{position[i + k], constant_variable(Integer{i + 2}), position[i]});
        }

        return solve_with(p,
            SolveCallbacks{
                .branch = branch_with(variable_order::dom_then_deg(p), value_order::smallest_first()), .restarts = RestartSchedule::luby(1)},
            nullopt);
    };

    auto refined = run(false);
    auto scan = run(true);
    set_learned_nogoods_scan(false);

    CHECK(refined.restarts > 0);
    CHECK(refined.learned_nogoods > 0);

    CHECK(refined.recursions == scan.recursions);
    CHECK(refined.failures == scan.failures);
    CHECK(refined.restarts == scan.restarts);
    CHECK(refined.learned_nogoods == scan.learned_nogoods);
    CHECK(refined.solutions == scan.solutions);
}

// The same differential, for optimisation. A pass that follows an improved
// incumbent tightens the objective at its root, and that used to seed the root's
// queue from the objective alone, so the refined store did not arm the nogoods
// learned since the last full root run, and the two paths explored different
// trees (issue #1390). A small quadratic assignment problem, whose incumbent
// improves over several passes.
TEST_CASE("Learned nogoods: refined matches scan under restarts, optimising")
{
    const int n = 6;
    const auto proof_name = "solve_test_optimise_restarts_refined";

    vector<vector<Integer>> distances(n, vector<Integer>(n, 0_i));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            distances[i][j] = distances[j][i] = Integer{1 + (j * 7 + i * 5) % 11};

    auto run = [&](bool scan, optional<ProofOptions> proof_options) -> pair<Stats, optional<Integer>> {
        set_learned_nogoods_scan(scan);

        Problem p;
        auto xs = p.create_integer_variable_vector(n, 0_i, Integer{n - 1});
        p.post(AllDifferent{xs});

        WeightedSum total;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j) {
                auto d = p.create_integer_variable(0_i, 11_i);
                p.post(Element2DConstantArray{d, xs[i], xs[j], &distances});
                total += Integer{1 + (i * 3 + j * 4) % 7} * d;
            }
        auto cost = p.create_integer_variable(0_i, 2000_i);
        total += -1_i * cost;
        p.post(LinearEquality{total, 0_i});
        p.minimise(cost);

        optional<Integer> best;
        auto stats = solve_with(p,
            SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
                               best = s(cost);
                               return true;
                           },
                .branch = branch_with(variable_order::dom(xs), value_order::smallest_in()),
                .restarts = RestartSchedule::luby(5)},
            move(proof_options));
        return pair{stats, best};
    };

    auto [refined, refined_best] = run(false, ProofOptions{proof_name});
    CHECK(verify_proof_and_dispose(proof_name));
    auto [scan, scan_best] = run(true, nullopt);
    set_learned_nogoods_scan(false);

    CHECK(refined.restarts > 0);
    CHECK(refined.learned_nogoods > 0);
    CHECK(refined.solutions > 1);

    CHECK(refined_best == scan_best);
    CHECK(refined.recursions == scan.recursions);
    CHECK(refined.failures == scan.failures);
    CHECK(refined.restarts == scan.restarts);
    CHECK(refined.learned_nogoods == scan.learned_nogoods);
    CHECK(refined.solutions == scan.solutions);
}

// The learned store constrains whatever its nogoods mention, so every variable is
// in its scope, on both paths. dom/wdeg depends on that: it credits a conflict to
// the constraint, and a variable reads the credit of the constraints it is
// adjacent to, so a store with no scope would weight nothing (issue #1392). This
// checks the scope rather than comparing trees, because the two paths can meet a
// wipeout in different propagators, and so weight different constraints and
// branch differently, without either being wrong.
TEST_CASE("Learned nogoods: every variable is in the store's scope")
{
    const auto proof_name = "solve_test_learned_nogoods_scope";

    auto run = [](bool scan, optional<ProofOptions> proof_options) -> pair<Stats, vector<long>> {
        set_learned_nogoods_scan(scan);

        Problem p;
        auto xs = p.create_integer_variable_vector(6, 0_i, 4_i);
        for (unsigned i = 0; i < xs.size(); ++i)
            for (unsigned j = i + 1; j < xs.size(); ++j)
                p.post(NotEquals{xs[i], xs[j]});

        vector<long> degrees;
        auto brancher = branch_with(variable_order::dom_wdeg(p), value_order::smallest_in());
        auto stats = solve_with(p,
            SolveCallbacks{.branch = [&](const Problem & problem, State & state, Propagators & propagators) -> BranchCallback {
                               for (const auto & x : xs)
                                   degrees.push_back(propagators.degree_of(x));
                               return brancher(problem, state, propagators);
                           },
                .restarts = RestartSchedule::luby(1)},
            move(proof_options));
        return pair{stats, degrees};
    };

    auto [refined, refined_degrees] = run(false, ProofOptions{proof_name});
    CHECK(verify_proof_and_dispose(proof_name));
    auto [scan, scan_degrees] = run(true, nullopt);
    set_learned_nogoods_scan(false);

    CHECK(refined.restarts > 0);
    CHECK(refined.learned_nogoods > 0);
    CHECK(refined.solutions == 0);
    CHECK(scan.solutions == 0);

    // Five disequalities, and the store.
    CHECK(refined_degrees == vector<long>(6, 6));
    CHECK(refined_degrees == scan_degrees);
}

// An unsatisfiable Langford-pairing instance (size 5): rich enough that
// AllDifferent and Element prune at the root, so the root node emits
// guess-independent propagation that later restart passes do not re-derive.
// This guards the fix that keeps that root reasoning (proof level 1) across
// restarts; the NotEquals cases above have too little root propagation to
// exercise it. The luby scale is chosen so a couple of restarts fire before the
// growing cutoff exhausts the tree.
TEST_CASE("Solve unsat with restarts and root propagation")
{
    const auto proof_name = "solve_test_unsat_restarts_root_propagation";

    Problem p;
    const int k = 5;
    vector<IntegerVariableID> position, solution;
    for (int i = 0; i < 2 * k; ++i) {
        position.emplace_back(p.create_integer_variable(0_i, Integer{2 * k - 1}));
        solution.emplace_back(p.create_integer_variable(1_i, Integer{k}));
    }
    p.post(AllDifferent{position});
    for (int i = 0; i < k; ++i) {
        auto i_var = p.create_integer_variable(Integer{i + 1}, Integer{i + 1});
        p.post(Element{i_var, position[i], &solution});
        p.post(Element{i_var, position[i + k], &solution});
        p.post(Plus{position[i + k], constant_variable(Integer{i + 2}), position[i]}.with_consistency(consistency::Tabulated{}));
    }

    bool found_solution = false;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState &) -> bool {
                           found_solution = true;
                           return false;
                       },
            .restarts = RestartSchedule::luby(10)},
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(stats.restarts > 0);
    CHECK(verify_proof_and_dispose(proof_name));
}

// Enumerate every solution while restarting. b, c, d are a pairwise-distinct
// triangle (a permutation of {1,2,3}) and a (domain 1..4) must differ from all
// three, forcing a = 4 --- so there are six solutions. But a branched to 1/2/3
// early leaves b, c, d needing three distinct values in the two that remain: a
// dead end. Random branching hits those, so a luby(1) schedule restarts
// part-way through enumeration. Each solution must still be reported exactly
// once: the nld nogoods, sound because solx excludes the solutions already
// found, stop a later pass re-entering an exhausted region. The proof must
// conclude a complete enumeration of six.
TEST_CASE("Enumerate all solutions with restarts")
{
    const auto proof_name = "solve_test_enumerate_restarts";

    Problem p;
    auto a = p.create_integer_variable(1_i, 4_i);
    auto b = p.create_integer_variable(1_i, 3_i);
    auto c = p.create_integer_variable(1_i, 3_i);
    auto d = p.create_integer_variable(1_i, 3_i);
    p.post(NotEquals{a, b});
    p.post(NotEquals{a, c});
    p.post(NotEquals{a, d});
    p.post(NotEquals{b, c});
    p.post(NotEquals{b, d});
    p.post(NotEquals{c, d});

    std::set<std::tuple<int, int, int, int>> solutions;
    unsigned long long callbacks = 0;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
                           ++callbacks;
                           solutions.emplace(s(a).raw_value, s(b).raw_value, s(c).raw_value, s(d).raw_value);
                           return true;
                       },
            .branch = branch_with(variable_order::random(p, 1234), value_order::random_out(5678)),
            .restarts = RestartSchedule::luby(1)},
        ProofOptions{proof_name});

    CHECK(solutions.size() == 6);
    CHECK(callbacks == 6); // each solution reported exactly once, no re-counting
    CHECK(stats.solutions == 6);
    CHECK(stats.restarts > 0); // restarts actually fired during enumeration
    CHECK(stats.learned_nogoods > 0);
    CHECK(verify_proof_and_dispose(proof_name));
}

namespace
{
    // The lines of a proof the solver has just written, for a test that wants to
    // assert on its shape rather than only on whether VeriPB accepts it.
    [[nodiscard]] auto read_proof_lines(const string & proof_name) -> vector<string>
    {
        std::ifstream proof{proof_name + ".pbp"};
        REQUIRE(proof);
        vector<string> lines;
        for (string line; getline(proof, line);)
            lines.push_back(line);
        return lines;
    }

    // A proof line with its leading indent (subproofs indent theirs) removed.
    [[nodiscard]] auto undented(const string & line) -> string
    {
        return line.substr(std::min(line.find_first_not_of(' '), line.size()));
    }

    // Whether this line is a rule that adds exactly one constraint, and so moves
    // VeriPB's id counter on by one. Deletions, `core` moves, the `e` sanity
    // check and comments do not.
    [[nodiscard]] auto adds_a_constraint(const string & line) -> bool
    {
        auto text = undented(line);
        for (const auto & rule : {"pol ", "rup ", "rup;", "rup>", "ia ", "a ", "red ", "solx ", "solx;", "soli "})
            if (text.starts_with(rule))
                return true;
        return false;
    }

    // Whether a `del id X;` or `del range A B;` command --- with X, A and B the
    // negative, relative ids the solver always emits --- takes out constraint
    // `relative_id`. `range` is half-open.
    [[nodiscard]] auto deletion_covers(const string & line, long long relative_id) -> bool
    {
        std::istringstream parse{undented(line)};
        string del, kind;
        if (! (parse >> del >> kind) || del != "del")
            return false;
        if (kind == "id") {
            long long id{};
            return (parse >> id) && id == relative_id;
        }
        else if (kind == "range") {
            long long from{}, to{};
            return (parse >> from >> to) && from <= relative_id && relative_id < to;
        }
        return false;
    }
}

// The blocking clause a `solx` adds is a *core* constraint in VeriPB, so it stays
// live --- slowing every later unit propagation down --- until something deletes
// it, which needs a deletion check, which needs a core constraint that implies
// it. The solver arranges one: the backtrack clause for the subtree the solution
// was found in, moved across with `core id`. Losing any part of that leaves every
// proof still verifying, just with a core set that grows once per solution, so
// nothing else in the suite would notice. This pins the shape.
TEST_CASE("Enumeration deletes its solution-excluding clauses")
{
    const auto proof_name = "solve_test_enumeration_deletes_solx";

    Problem p;
    auto a = p.create_integer_variable(1_i, 3_i);
    auto b = p.create_integer_variable(1_i, 3_i);
    p.post(NotEquals{a, b});

    unsigned long long solutions = 0;
    solve(
        p,
        [&](const CurrentState &) -> bool {
            ++solutions;
            return true;
        },
        ProofOptions{proof_name});
    CHECK(solutions == 6);

    auto lines = read_proof_lines(proof_name);

    // A variable's encoding goes into core as it is written, not once some
    // solution has shown up to need it: there are `core id` lines before the
    // first solution is even logged, and each sits directly after the line that
    // produced the constraint it names, rather than being batched up behind
    // state saying what a later flush should sweep.
    bool cored_before_any_solution = false;
    for (std::size_t i = 1; i != lines.size(); ++i) {
        if (lines[i].starts_with("solx"))
            break;
        if (undented(lines[i]).starts_with("core id"))
            cored_before_any_solution = true;
    }
    CHECK(cored_before_any_solution);

    for (std::size_t i = 1; i != lines.size(); ++i)
        if (undented(lines[i]).starts_with("core id"))
            CHECK(adds_a_constraint(lines[i - 1]));

    unsigned long long excluded = 0;
    for (std::size_t i = 0; i != lines.size(); ++i) {
        if (! lines[i].starts_with("solx"))
            continue;
        ++excluded;

        // Rendering the backtrack clause can introduce literals, whose
        // definitions land between the solution and the clause; count them, so
        // we know how far back the blocking clause has ended up by the time the
        // clause is out. A subproof in there would consume ids of its own and
        // throw the count off --- there is no reason for one, so require its
        // absence rather than quietly miscount.
        long long constraints_after_solx = 0;
        std::size_t clause = i + 1;
        for (; clause != lines.size() && ! undented(lines[clause]).starts_with("core id"); ++clause) {
            REQUIRE(! lines[clause].contains("subproof"));
            if (adds_a_constraint(lines[clause]))
                ++constraints_after_solx;
        }
        REQUIRE(clause != lines.size());

        // The backtrack clause is the last of those, and sits at -1, so the
        // blocking clause is one further back for every definition in between.
        auto blocking_clause = -1 - constraints_after_solx;

        // The deletions the clause pays for follow it immediately, one of them
        // taking the blocking clause out.
        bool deleted = false;
        for (auto del = clause + 1; del != lines.size() && undented(lines[del]).starts_with("del "); ++del)
            if (deletion_covers(lines[del], blocking_clause))
                deleted = true;
        CHECK(deleted);
    }
    CHECK(excluded == solutions);

    CHECK(verify_proof_and_dispose(proof_name));
}

// The counterpart for optimisation. A `soli` objective-improving constraint is
// core too, and one accumulates per solution found; each is implied outright by
// the next, strictly better one, so the next one's arrival is where the old one
// goes. Largest-first values make the incumbent improve once per value rather
// than landing on the optimum straight away.
TEST_CASE("Optimisation deletes its superseded objective bounds")
{
    const auto proof_name = "solve_test_optimisation_deletes_soli";

    Problem p;
    auto v = p.create_integer_variable(1_i, 5_i);
    p.minimise(v);

    unsigned long long solutions = 0;
    solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState &) -> bool {
                           ++solutions;
                           return true;
                       },
            .branch = branch_with(variable_order::dom_then_deg(p), value_order::largest_first())},
        ProofOptions{proof_name});
    CHECK(solutions == 5);

    auto lines = read_proof_lines(proof_name);

    // Each `soli` is followed by the `e` line the proof trimmer wants and the
    // `objective < value` atom, and then --- for every solution but the first ---
    // by the deletion of the pair the previous solution left behind: its
    // objective-improving constraint and its atom.
    unsigned long long improved = 0, superseded = 0;
    for (std::size_t i = 0; i != lines.size(); ++i) {
        if (! lines[i].starts_with("soli"))
            continue;
        REQUIRE(i + 4 < lines.size());
        CHECK(lines[i + 1].starts_with("e "));
        CHECK(lines[i + 2].starts_with("rup "));
        if (improved++ == 0) {
            // Nothing to supersede yet.
            CHECK(! undented(lines[i + 3]).starts_with("del "));
            continue;
        }
        CHECK(undented(lines[i + 3]).starts_with("del id "));
        CHECK(undented(lines[i + 4]).starts_with("del id "));
        ++superseded;
    }
    CHECK(improved == solutions);
    CHECK(superseded == solutions - 1);

    CHECK(verify_proof_and_dispose(proof_name));
}

TEST_CASE("Solve unsat optimisation presolving")
{
    const auto proof_name = "solve_test_unsat_optimisation_presolving";

    Problem p;
    auto v = p.create_integer_variable(0_i, 100_i);
    p.post(WeightedSum{} + 1_i * v >= 200_i);
    p.add_presolver(AutoTable{vector<IntegerVariableID>{v}});

    bool found_solution = false;
    solve(
        p,
        [&](const CurrentState &) -> bool {
            found_solution = true;
            return false;
        },
        ProofOptions{proof_name});

    CHECK(! found_solution);
    CHECK(verify_proof_and_dispose(proof_name));
}

namespace
{
    // A presolver that installs initialisers, to pin that they run: a presolver
    // may install a constraint, and a constraint does its once-only work ---
    // introducing a proof-only variable, say --- in an initialiser. Before
    // this, one installed from a presolver was dropped without a word, because
    // solve() had already run the initialisers by the time presolvers were
    // called.
    struct InitialiserInstallingPresolver : Presolver
    {
        std::shared_ptr<unsigned> ran;
        std::shared_ptr<unsigned> ran_before_next_presolver;
        bool contradict = false;
        bool install_another = false;

        [[nodiscard]] auto run(Problem &, innards::Propagators & propagators, innards::State &, innards::ProofLogger * const) -> bool override
        {
            propagators.install_initialiser([ran = ran, contradict = contradict, install_another = install_another, &propagators](
                                                const innards::State &, auto & inference, innards::ProofLogger * const logger) -> void {
                ++*ran;
                if (logger)
                    logger->emit_proof_comment("initialiser installed by a presolver");
                if (install_another)
                    propagators.install_initialiser([ran = ran](const innards::State &, auto &, innards::ProofLogger * const) -> void { ++*ran; },
                        innards::InitialiserPriority::SimpleDefinition);
                if (contradict)
                    inference.contradiction(logger, JustifyUsingRUP{}, NoReason{});
            });
            return true;
        }

        [[nodiscard]] auto clone() const -> std::unique_ptr<Presolver> override
        {
            return std::make_unique<InitialiserInstallingPresolver>(*this);
        }
    };

    // Runs second, and records what the first one's initialiser had done by
    // then.
    struct ObservingPresolver : Presolver
    {
        std::shared_ptr<unsigned> ran;
        std::shared_ptr<unsigned> observed;

        [[nodiscard]] auto run(Problem &, innards::Propagators &, innards::State &, innards::ProofLogger * const) -> bool override
        {
            *observed = *ran;
            return true;
        }

        [[nodiscard]] auto clone() const -> std::unique_ptr<Presolver> override
        {
            return std::make_unique<ObservingPresolver>(*this);
        }
    };
}

TEST_CASE("An initialiser installed by a presolver runs")
{
    const auto proof_name = "solve_test_presolver_initialiser";
    auto ran = std::make_shared<unsigned>(0);

    Problem p;
    auto v = p.create_integer_variable(0_i, 3_i);
    p.post(WeightedSum{} + 1_i * v >= 0_i);

    InitialiserInstallingPresolver presolver;
    presolver.ran = ran;
    p.add_presolver(presolver);

    unsigned solutions = 0;
    solve(
        p,
        [&](const CurrentState &) -> bool {
            ++solutions;
            return true;
        },
        ProofOptions{proof_name});

    CHECK(*ran == 1); // exactly once: not dropped, and not re-run per node
    CHECK(solutions == 4);
    CHECK(verify_proof_and_dispose(proof_name)); // and what it wrote is part of a verifiable proof
}

TEST_CASE("A presolver's initialiser runs before the next presolver")
{
    auto ran = std::make_shared<unsigned>(0);
    auto observed = std::make_shared<unsigned>(0);

    Problem p;
    auto v = p.create_integer_variable(0_i, 3_i);
    p.post(WeightedSum{} + 1_i * v >= 0_i);

    InitialiserInstallingPresolver first;
    first.ran = ran;
    p.add_presolver(first);

    ObservingPresolver second;
    second.ran = ran;
    second.observed = observed;
    p.add_presolver(second);

    solve(p, [&](const CurrentState &) -> bool { return true; });

    CHECK(*observed == 1); // the second presolver saw a fully initialised problem
}

TEST_CASE("An initialiser installed by an initialiser runs")
{
    auto ran = std::make_shared<unsigned>(0);

    Problem p;
    auto v = p.create_integer_variable(0_i, 3_i);
    p.post(WeightedSum{} + 1_i * v >= 0_i);

    InitialiserInstallingPresolver presolver;
    presolver.ran = ran;
    presolver.install_another = true;
    p.add_presolver(presolver);

    solve(p, [&](const CurrentState &) -> bool { return true; });

    CHECK(*ran == 2); // the one the presolver installed, and the one that installed
}

TEST_CASE("A presolver's initialiser can report unsatisfiability")
{
    const auto proof_name = "solve_test_presolver_initialiser_contradiction";
    auto ran = std::make_shared<unsigned>(0);

    // Genuinely unsatisfiable, so the contradiction the initialiser raises is
    // one reverse unit propagation can reach: two constraints that are each
    // fine on their own, so nothing detects it before the presolver runs.
    Problem p;
    auto a = p.create_integer_variable(0_i, 3_i);
    auto b = p.create_integer_variable(0_i, 3_i);
    p.post(WeightedSum{} + 1_i * a + 1_i * b >= 5_i);
    p.post(WeightedSum{} + 1_i * a + 1_i * b <= 1_i);

    InitialiserInstallingPresolver presolver;
    presolver.ran = ran;
    presolver.contradict = true;
    p.add_presolver(presolver);

    bool found_solution = false;
    solve(
        p,
        [&](const CurrentState &) -> bool {
            found_solution = true;
            return false;
        },
        ProofOptions{proof_name});

    CHECK(*ran == 1);
    CHECK(! found_solution); // a contradiction there ends the solve, rather than being lost
    CHECK(verify_proof_and_dispose(proof_name));
}

namespace
{
    /// The number of fields in a stats block, worked out from its size.
    ///
    /// Every field of these blocks is eight bytes wide --- a `std::size_t`, an
    /// `Integer`, a nested block of `std::size_t`s, or a `bool` that pads out to
    /// the next one --- and the only other thing in the object is the vtable
    /// pointer this design's base class brings. So `sizeof` counts the fields,
    /// and a field added without a matching `entries()` line moves one side of
    /// the comparison below and not the other. That is the rot this design can
    /// grow: a figure that exists, is filled in, and reaches nobody.
    ///
    /// The one way to defeat this rather than trip it: two `bool`s declared next
    /// to each other share a slot, and then `sizeof` undercounts. Keep them
    /// apart, as AutoTableStats does.
    template <typename Block_>
    [[nodiscard]] auto field_count() -> std::size_t
    {
        static_assert(0 == (sizeof(Block_) - sizeof(void *)) % sizeof(std::size_t),
            "this block has a field that is not eight bytes wide, so "
            "counting its fields needs doing another way");
        return (sizeof(Block_) - sizeof(void *)) / sizeof(std::size_t);
    }

    /// A recording StatsReportCallback. Tests assert on the notes rather than on
    /// rendered output, because a note's *level* is what rendering throws away
    /// and a level quietly drifting down to Detailed is what would undo this
    /// channel with nothing else noticing.
    struct Recorder
    {
        std::shared_ptr<std::vector<StatsNote>> notes = std::make_shared<std::vector<StatsNote>>();

        [[nodiscard]] auto callback() const -> StatsReportCallback
        {
            return [notes = notes](const StatsNote & note) -> void { notes->push_back(note); };
        }

        [[nodiscard]] auto at_level(StatsLevel level) const -> std::vector<StatsNote>
        {
            std::vector<StatsNote> result;
            for (const auto & note : *notes)
                if (note.level == level)
                    result.push_back(note);
            return result;
        }
    };

    [[nodiscard]] auto component_named(const Stats & stats, const std::string & name) -> std::shared_ptr<const ComponentStats>
    {
        for (const auto & component : stats.components())
            if (component->component_name() == name)
                return component;
        return nullptr;
    }
}

TEST_CASE("A note is rendered with its component label, except at Important")
{
    // The component label is for someone who knows what the component is, and
    // an Important note is written for someone who does not.
    CHECK(render(StatsNote{StatsLevel::General, "auto_table", nullopt, "did a thing"}) == "auto_table: did a thing");
    CHECK(render(StatsNote{StatsLevel::Important, "auto_table", nullopt, "did a thing"}) == "did a thing");

    // The ConstraintID is on the note rather than baked into the text, so that
    // a caller can filter and a test can assert; putting it into words is the
    // renderer's job.
    CHECK(render(StatsNote{StatsLevel::General, "auto_table", ConstraintID{NumberedConstraint{7}}, "did a thing"}) == "auto_table: did a thing (_7)");
}

TEST_CASE("Stats accumulates notes and forwards them as they happen")
{
    Stats stats;

    std::vector<StatsLevel> seen;
    stats.set_report_handler([&](const StatsNote & note) -> void { seen.push_back(note.level); });

    stats.report(StatsNote{StatsLevel::Debug, "a", nullopt, "one"});
    stats.report(StatsNote{StatsLevel::Important, "a", nullopt, "two"});

    // Forwarded at the moment of reporting, in order, and kept.
    CHECK(seen == std::vector<StatsLevel>{StatsLevel::Debug, StatsLevel::Important});
    CHECK(stats.notes().size() == 2);

    // The default callback filters by level rather than reporting everything.
    std::ostringstream captured;
    auto old = std::cerr.rdbuf(captured.rdbuf());
    auto reporter = default_stats_report();
    reporter(StatsNote{StatsLevel::General, "a", nullopt, "quiet"});
    reporter(StatsNote{StatsLevel::Important, "a", nullopt, "loud"});
    std::cerr.rdbuf(old);
    CHECK(captured.str() == "loud\n");
}

TEST_CASE("Registering the same component block twice reports it once")
{
    // A constraint installed many times, or a presolver whose block is shared
    // with a caller who also registered it, should be one line and not N.
    struct Block final : ComponentStats
    {
        [[nodiscard]] auto component_name() const -> std::string override
        {
            return "block";
        }
        [[nodiscard]] auto summary() const -> std::string override
        {
            return "nothing";
        }
        [[nodiscard]] auto entries() const -> std::vector<StatsEntry> override
        {
            return {};
        }
    };

    Stats stats;
    auto block = std::make_shared<Block>();
    stats.add_component(block);
    stats.add_component(block);
    CHECK(stats.components().size() == 1);
}

TEST_CASE("AutoTable reports what it did, with no stats block asked for")
{
    // Default-constructed, deliberately: the always-allocate path is the whole
    // of #662's fix for this presolver, and it is the part with no other
    // observable effect. Before it, the only record that AutoTable ran at all
    // was three proof comments, so with proofs off --- which is here --- a
    // presolver that had quietly stopped firing looked exactly like one that
    // had fired.
    Problem p;
    auto a = p.create_integer_variable(0_i, 3_i);
    auto b = p.create_integer_variable(0_i, 3_i);
    p.post(WeightedSum{} + 1_i * a + 1_i * b == 3_i);
    p.add_presolver(AutoTable{vector<IntegerVariableID>{a, b}});

    Recorder recorder;
    auto stats = solve_with(p, SolveCallbacks{.solution = [](const CurrentState &) -> bool { return true; }, .stats_report = recorder.callback()});

    auto component = component_named(stats, "auto_table");
    REQUIRE(component);
    CHECK(! component->summary().empty());

    // And that it is the block the presolver actually filled in, rather than a
    // fresh one: Problem::add_presolver stores a *clone*, and run() happens on
    // that, so a clone allocating its own block would leave a summary saying
    // nothing while the tabulation went ahead.
    auto entries = component->entries();
    CHECK(entries.size() == field_count<AutoTableStats>());

    std::map<std::string, long long> by_name;
    for (const auto & entry : entries)
        by_name.emplace(entry.name, entry.value);
    CHECK(by_name["ran"] == 1);
    CHECK(by_name["variables"] == 2);
    CHECK(by_name["tuples"] == 4); // a + b == 3, over 0..3
    CHECK(by_name["search_nodes"] > 0);
    // Four tuples fit in one word, so the compact table is not on offer. The
    // other side of that threshold is auto_table_test.cc, which is where the
    // presolver's compact arm gets exercised at all.
    CHECK(by_name["compact_table"] == 0);
}

TEST_CASE("A caller's AutoTable stats block is the one that gets filled in and reported")
{
    // Problem::add_presolver stores a *clone*, and run() is called on that, so
    // a clone allocating a fresh block instead of sharing this one would leave
    // the caller's handle reading zero for ever --- while everything visible
    // through Stats::components() carried on looking exactly right, since what
    // is registered there is whatever the clone happens to hold. Pointer
    // identity is what says the two are the same block.
    auto block = std::make_shared<AutoTableStats>();

    Problem p;
    auto a = p.create_integer_variable(0_i, 3_i);
    auto b = p.create_integer_variable(0_i, 3_i);
    p.post(WeightedSum{} + 1_i * a + 1_i * b == 3_i);
    p.add_presolver(AutoTable{vector<IntegerVariableID>{a, b}, block});

    auto stats = solve(p, [](const CurrentState &) -> bool { return true; });

    CHECK(block->ran);
    CHECK(block->tuples == 4);
    CHECK(component_named(stats, "auto_table").get() == static_cast<const ComponentStats *>(block.get()));
}

TEST_CASE("A constraint that is trivially unsatisfiable at install time says which one, and why")
{
    // Ten sites --- thirteen constraints --- work out while installing that what
    // they encode is the empty relation, and install a contradiction initialiser
    // instead of a propagator. Each has always passed an explanation of what was
    // wrong with it; the parameter that took it was unnamed and dropped it
    // (#722), so the whole visible consequence of `x div 0` was an unsatisfiable
    // answer that looks exactly like a model whose constraints genuinely
    // conflict.
    //
    // Divide and Modulus share install_propagators_divide_modulus; the three
    // AllDifferent-family constraints share
    // install_clique_duplicate_contradiction_initialiser, which is why they were
    // not in #722's census -- that was a grep for install_initial_contradiction,
    // and this one goes through the same wrapper only since #767. Circuit,
    // SubCircuit and Inverse joined with #1047, when a repeated variable stopped
    // being rejected at construction; Inverse reports its own note, since its
    // contradiction needs a justification written with the proof logger to hand.
    struct Case
    {
        string component;
        string mentions;
        function<auto(Problem &, IntegerVariableID, IntegerVariableID)->void> post;
    };

    const vector<Case> cases{
        {"table", "no tuples", [](Problem & p, IntegerVariableID x, IntegerVariableID y) { p.post(Table{{x, y}, SimpleTuples{}}); }},
        {"in", "no values", [](Problem & p, IntegerVariableID x, IntegerVariableID) { p.post(In{x, vector<Integer>{}}); }},
        {"element", "zero-length dimension",
            [](Problem & p, IntegerVariableID x, IntegerVariableID y) { p.post(Element{x, y, vector<IntegerVariableID>{}}); }},
        {"power", "overflow", [](Problem & p, IntegerVariableID x, IntegerVariableID) { p.post(Power{0_c, constant_variable(-1_i), x}); }},
        {"divide", "divisor of constant zero", [](Problem & p, IntegerVariableID x, IntegerVariableID y) { p.post(Divide{x, 0_c, y}); }},
        {"modulus", "divisor of constant zero", [](Problem & p, IntegerVariableID x, IntegerVariableID y) { p.post(Modulus{x, 0_c, y}); }},
        {"difference", "strictly less than itself",
            [](Problem & p, IntegerVariableID x, IntegerVariableID) {
                p.post(DifferenceConstraints{vector<DifferenceEdge>{DifferenceEdge{x, x, -1_i}}});
            }},
        {"all_different", "same variable more than once",
            [](Problem & p, IntegerVariableID x, IntegerVariableID) { p.post(AllDifferent{vector<IntegerVariableID>{x, x}}); }},
        // With no excluded values, and only then: with any, the duplicate is a
        // propagation route rather than an install-time verdict.
        {"all_different_except", "no excluded values",
            [](Problem & p, IntegerVariableID x, IntegerVariableID) {
                p.post(AllDifferentExcept{vector<IntegerVariableID>{x, x}, vector<Integer>{}});
            }},
        {"symmetric_all_different", "same variable more than once",
            [](Problem & p, IntegerVariableID x, IntegerVariableID) { p.post(SymmetricAllDifferent{vector<IntegerVariableID>{x, x}}); }},
        // Rejected at construction until #1047, which MiniZinc reached by giving
        // two equated entries one variable.
        {"circuit", "same variable more than once",
            [](Problem & p, IntegerVariableID x, IntegerVariableID) { p.post(Circuit{vector<IntegerVariableID>{x, x}}); }},
        {"subcircuit", "same variable more than once",
            [](Problem & p, IntegerVariableID x, IntegerVariableID) { p.post(SubCircuit{vector<IntegerVariableID>{x, x}}); }},
        {"inverse", "same variable more than once", [](Problem & p, IntegerVariableID x, IntegerVariableID y) {
             p.post(Inverse{vector<IntegerVariableID>{x, x}, vector<IntegerVariableID>{y, 0_c}});
         }}};

    for (const auto & c : cases) {
        INFO("constraint type " << c.component);

        Problem p;
        auto x = p.create_integer_variable(0_i, 3_i);
        auto y = p.create_integer_variable(0_i, 3_i);
        c.post(p, x, y);

        Recorder recorder;
        auto stats =
            solve_with(p, SolveCallbacks{.solution = [](const CurrentState &) -> bool { return true; }, .stats_report = recorder.callback()});

        CHECK(0 == stats.solutions);

        // Exactly one note, and Important: the reader it is for is the
        // non-expert who cannot otherwise tell "your constraints conflict" from
        // "one of them was empty", and who is reading a solve that got no
        // further than installing this constraint.
        auto important = recorder.at_level(StatsLevel::Important);
        REQUIRE(important.size() == 1);
        CHECK(important[0].component == c.component);
        CHECK(important[0].constraint == ConstraintID{NumberedConstraint{1}});

        // The text names what kind of constraint it was and what was wrong with
        // it, since at Important the component label is not rendered; the
        // consequence is there too, because "unsatisfiable" is the thing the
        // reader is trying to account for. The identity is the note's own field
        // rather than words, and render() is what puts it into the line.
        CHECK(important[0].text.contains(c.mentions));
        CHECK(important[0].text.ends_with(", so the model is unsatisfiable before search starts"));
        CHECK(render(important[0]).ends_with(" (_1)"));
    }
}

TEST_CASE("A row too large to render says so, rather than failing as bare arithmetic")
{
    // Writing a pseudo-Boolean row sums the positive contributions of every term
    // to size a half-reified row's reification constant, negates weights to turn
    // <= into >=, and folds constants into the right-hand side. Any of those can
    // exceed an Integer, and used to surface as a bare "Integer overflow" from
    // deep inside model writing --- with the OPB already half written and nothing
    // naming what was being emitted (issue #852).
    //
    // Variable domains are capped at Integer::max_bounded_value() so the ordinary
    // routes cannot get here; large coefficients, though in range themselves,
    // still can, which is what this uses. The point is the diagnosis, not the refusal: the row genuinely does
    // not fit, and refusing it is right.
    Problem p;
    auto a = p.create_integer_variable(0_i, 1024_i), b = p.create_integer_variable(0_i, 1024_i);
    auto r = p.create_integer_variable(0_i, 1_i);
    p.post(LinearEqualityIff{WeightedSum{} + Integer::max_bounded_value() * a + Integer::max_bounded_value() * b, 0_i, r == 1_i});

    auto proof_name = "solve_test_row_too_large";
    CHECK_THROWS_AS(solve_with(p, SolveCallbacks{.solution = [](const CurrentState &) { return false; }, .stats_report = silent_stats_report()},
                        ProofOptions{proof_name}),
        IntegerOverflow);
}
