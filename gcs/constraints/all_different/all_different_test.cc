#include <gcs/constraints/all_different.hh>
#include <gcs/constraints/all_different/vc_all_different.hh>
#include <gcs/constraints/innards/constraints_test_utils.hh>
#include <gcs/exception.hh>
#include <gcs/problem.hh>
#include <gcs/solve.hh>

#include <util/enumerate.hh>

#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
#include <tuple>
#include <utility>
#include <vector>

#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/core.h>
#include <fmt/ostream.h>
#include <fmt/ranges.h>
#endif

using std::cerr;
using std::flush;
using std::make_optional;
using std::mt19937;
using std::nullopt;
using std::pair;
using std::set;
using std::string;
using std::tuple;
using std::variant;
using std::vector;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::print;
using std::println;
#else
using fmt::print;
using fmt::println;
#endif

using namespace gcs;
using namespace gcs::test_innards;

enum class Level
{
    GAC,
    StagedGAC,
    BC,
    VC
};

auto level_label(Level level) -> string
{
    switch (level) {
    case Level::GAC: return "";
    case Level::StagedGAC: return "staged";
    case Level::BC: return "bc";
    case Level::VC: return "vc";
    }
    throw NonExhaustiveSwitch{};
}

// GAC AllDifferent only runs its staged propagator when variables times values is
// at least 256, and the reference solutions here come from brute force, which
// cannot cope with a scope that big. So make a small scope big by adding more
// variables, each fixed to a value that nothing else can take. They change no
// solution and take no search, but they are in the scope, as constants and as
// variables that are fixed before the constraint is posted (#1023).
//
// Fourteen is enough even for a scope that is otherwise six copies of one value.
constexpr int n_padding_for_staging = 14;

auto padding_for_staging(Problem & p) -> vector<IntegerVariableID>
{
    vector<IntegerVariableID> result;
    for (int i = 0; i < n_padding_for_staging; ++i) {
        auto value = Integer{100 + i};
        result.push_back(0 == i % 2 ? constant_variable(value) : p.create_integer_variable(value, value));
    }
    return result;
}

auto run_all_different_test(bool proofs, Level level, const ViewWrapConfig & view_cfg, variant<int, pair<int, int>> v1_range,
    variant<int, pair<int, int>> v2_range, variant<int, pair<int, int>> v3_range, variant<int, pair<int, int>> v4_range,
    variant<int, pair<int, int>> v5_range, variant<int, pair<int, int>> v6_range) -> void
{
    auto wraps = wraps_for_positions(view_cfg, 6);
    // if this crashes your compiler, implement print for variant instead...
    visit(
        [&](auto v1, auto v2, auto v3, auto v4, auto v5, auto v6) {
            print(cerr, "all_different{} [{}] {} {} {} {} {} {} {}", level == Level::GAC ? "" : " " + level_label(level),
                view_wrap_config_label(view_cfg), v1, v2, v3, v4, v5, v6, proofs ? " with proofs:" : ":");
        },
        v1_range, v2_range, v3_range, v4_range, v5_range, v6_range);
    cerr << flush;

    auto is_satisfying = [](int a, int b, int c, int d, int e, int f) {
        return a != b && a != c && a != d && a != e && a != f && b != c && b != d && b != e && b != f && c != d && c != e && c != f && d != e &&
            d != f && e != f;
    };

    set<tuple<int, int, int, int, int, int>> expected, actual;
    build_expected(expected, is_satisfying, v1_range, v2_range, v3_range, v4_range, v5_range, v6_range);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    auto v1 = visit([&](auto b) { return create_integer_variable_or_constant_with_view(p, b, wraps.at(0)); }, v1_range);
    auto v2 = visit([&](auto b) { return create_integer_variable_or_constant_with_view(p, b, wraps.at(1)); }, v2_range);
    auto v3 = visit([&](auto b) { return create_integer_variable_or_constant_with_view(p, b, wraps.at(2)); }, v3_range);
    auto v4 = visit([&](auto b) { return create_integer_variable_or_constant_with_view(p, b, wraps.at(3)); }, v4_range);
    auto v5 = visit([&](auto b) { return create_integer_variable_or_constant_with_view(p, b, wraps.at(4)); }, v5_range);
    auto v6 = visit([&](auto b) { return create_integer_variable_or_constant_with_view(p, b, wraps.at(5)); }, v6_range);
    auto proof_name = proofs
        ? make_optional(string{"all_different_test_"} + (level == Level::GAC ? "" : level_label(level) + "_") + view_wrap_config_label(view_cfg))
        : nullopt;
    if (level == Level::BC) {
        // Bounds(Z): each bound has a support among the other variables'
        // bounds, holes ignored, which is what the Hall interval algorithm
        // promises and all it promises.
        p.post(AllDifferent{vector<IntegerVariableID>{v1, v2, v3, v4, v5, v6}}.with_consistency(consistency::BC{}));
        solve_for_tests_checking_consistency(p, proof_name, expected, actual,
            tuple{pair{v1, CheckConsistency::BC}, pair{v2, CheckConsistency::BC}, pair{v3, CheckConsistency::BC}, pair{v4, CheckConsistency::BC},
                pair{v5, CheckConsistency::BC}, pair{v6, CheckConsistency::BC}});
    }
    else if (level == Level::VC) {
        // Value consistency promises forward checking and nothing more: at
        // every node, a fixed variable's value is in no other variable's
        // domain. Nothing weaker than that can pass, and nothing stronger is
        // asked for.
        vector<IntegerVariableID> vars{v1, v2, v3, v4, v5, v6};
        p.post(AllDifferent{vars}.with_consistency(consistency::VC{}));
        solve_for_tests_with_callbacks(
            p, proof_name,
            [&](const CurrentState & s) -> bool {
                actual.emplace(s(v1).raw_value, s(v2).raw_value, s(v3).raw_value, s(v4).raw_value, s(v5).raw_value, s(v6).raw_value);
                return true;
            },
            [&](const CurrentState & s) -> bool {
                for (const auto & [i, fixed] : enumerate(vars)) {
                    if (! s.has_single_value(fixed))
                        continue;
                    for (const auto & [j, other] : enumerate(vars))
                        if (i != j && s.in_domain(other, s(fixed))) {
                            println(cerr, "vc not achieved in test: var {} is fixed to {}, which var {} still has", i, s(fixed), j);
                            throw UnexpectedException{"consistency not achieved"};
                        }
                }
                return true;
            });
    }
    else {
        vector<IntegerVariableID> vars{v1, v2, v3, v4, v5, v6};
        if (level == Level::StagedGAC)
            for (const auto & v : padding_for_staging(p))
                vars.push_back(v);
        p.post(AllDifferent{vars});
        solve_for_tests_checking_gac(p, proof_name, expected, actual, tuple{v1, v2, v3, v4, v5, v6});
    }

    check_results(proof_name, expected, actual);
}

// Nothing above can tell whether the padding really does switch staging on, and
// it would stop doing so if the threshold went up. A staged propagator whose first
// stage removes something asks to be run again before it does the rest, but one
// that is not staged does everything at once, so count how often it runs.
auto run_staging_happens_test() -> void
{
    auto propagations_at_root = [](bool padded) {
        Problem p;
        vector<IntegerVariableID> vars{constant_variable(3_i)};
        for (int i = 0; i < 5; ++i)
            vars.push_back(p.create_integer_variable(1_i, 6_i));
        if (padded)
            for (const auto & v : padding_for_staging(p))
                vars.push_back(v);
        p.post(AllDifferent{vars});
        return solve_with(p, SolveCallbacks{.trace = [](const CurrentState &) -> bool { return false; }}).propagations;
    };

    auto without = propagations_at_root(false), with = propagations_at_root(true);
    println(cerr, "all_different staging: {} propagations without padding, {} with", without, with);
    if (without != 1 || with != 2)
        throw UnexpectedException{"all_different staging: expected one propagation without padding and two with. Either the padding no longer "
                                  "switches on staged GAC, so that nothing in this lane tests it, or its first stage no longer asks to be run again"};
}

// AllDifferent with the same variable in two positions is unsatisfiable
// (the constraint requires `x != x`). Exercise both the GAC and VC
// flavours: the consequence-contradiction path runs the standard
// clique-of-not-equals encoding (which emits a self-contradicting
// half-reified pair for the duplicated variable) and a contradiction
// initialiser that derives false by plain RUP.
auto run_alldiff_dup_test(bool proofs, const vector<vector<int>> & unique_domains, const vector<int> & positions, const string & flavour,
    AllDifferentConsistency level) -> void
{
    print(cerr, "all_different_dup [{}] domains {} positions {}{}", flavour, unique_domains, positions, proofs ? " with proofs:" : ":");
    cerr << flush;

    set<tuple<vector<int>>> expected, actual;
    println(cerr, " expecting 0 solutions");

    Problem p;
    vector<IntegerVariableID> unique_vars;
    for (const auto & d : unique_domains) {
        vector<Integer> vals;
        for (int v : d)
            vals.push_back(Integer(v));
        unique_vars.push_back(p.create_integer_variable(vals));
    }
    vector<IntegerVariableID> posted_vars;
    for (auto pos : positions)
        posted_vars.push_back(unique_vars[pos]);
    p.post(AllDifferent{posted_vars}.with_consistency(level));

    auto proof_name = proofs ? make_optional("all_different_test") : nullopt;
    solve_for_tests(p, proof_name, actual, tuple{unique_vars});
    check_results(proof_name, expected, actual);
}

// issue #254: AllDifferent over a degenerate collection — the empty array and
// the single-element array (both trivially satisfiable), plus tiny all-constant
// arrays in both the distinct (SAT) and duplicate (UNSAT) directions. Guards
// against UB on empty containers and proof steps referencing absent variables.
auto run_alldiff_collection_test(bool proofs, const string & label, const vector<variant<int, pair<int, int>>> & specs) -> void
{
    print(cerr, "all_different_collection [{}] {}{}", label, specs, proofs ? " with proofs:" : ":");
    cerr << flush;

    auto is_satisfying = [](const vector<int> & vs) {
        for (std::size_t i = 0; i < vs.size(); ++i)
            for (std::size_t j = i + 1; j < vs.size(); ++j)
                if (vs[i] == vs[j])
                    return false;
        return true;
    };

    set<tuple<vector<int>>> expected, actual;
    build_expected(expected, is_satisfying, specs);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    vector<IntegerVariableID> vars;
    for (const auto & s : specs)
        vars.push_back(visit([&](auto b) { return create_integer_variable_or_constant(p, b); }, s));
    p.post(AllDifferent{vars});

    auto proof_name = proofs ? make_optional("all_different_test_collection") : nullopt;
    solve_for_tests(p, proof_name, actual, tuple{vars});
    check_results(proof_name, expected, actual);
}

// Two positions that are views of one variable. u is {3, 5}, e is fixed to
// -2, and the scope is (1 - u, -1 - u, e), so the only solution is u = 5. GAC
// deletes 1 - u = -2, whose reason is e = -2, and -1 - u = -4, whose reason is
// 1 - u = -4: both say u != 3, in batches for two different components. Run
// sinks first, as the propagator must, the first line is logged and the second
// is already entailed. Run the other way, the second is logged with a reason,
// u = 5, that only its own inference makes true, the first is then skipped as
// entailed, and nothing left in the proof derives u != 3, so the proof is
// rejected. It is the smallest instance on which the batch order is visible to
// VeriPB; see the ordering comment in propagate_gac_all_different.
auto run_alldiff_aliased_views_test(bool proofs) -> void
{
    print(cerr, "all_different_aliased_views{}", proofs ? " with proofs:" : ":");
    cerr << flush;

    set<tuple<vector<int>>> expected, actual;
    for (int u : {3, 5})
        if (1 - u != -2 && -1 - u != -2)
            expected.emplace(vector<int>{u, -2});
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    auto u = p.create_integer_variable(vector<Integer>{3_i, 5_i}, "u");
    auto e = p.create_integer_variable(vector<Integer>{-2_i}, "e");
    p.post(AllDifferent{vector<IntegerVariableID>{-u + 1_i, -u + -1_i, e}});

    auto proof_name = proofs ? make_optional("all_different_test_aliased_views") : nullopt;
    solve_for_tests(p, proof_name, actual, tuple{vector<IntegerVariableID>{u, e}});
    check_results(proof_name, expected, actual);
}

auto main(int argc, char * argv[]) -> int
{
    establish_and_announce_seed(argc, argv);

    // The consistency level is the first non-flag argument, "gac" (the default),
    // "staged" (which is GAC on a scope big enough to be staged), "bc" or "vc";
    // --view-* flags may follow.
    auto level = Level::GAC;
    for (int i = 1; i < argc; ++i) {
        string a = argv[i];
        if (! a.starts_with("--")) {
            if (a == "staged")
                level = Level::StagedGAC;
            else if (a == "bc")
                level = Level::BC;
            else if (a == "vc")
                level = Level::VC;
            else if (a != "gac") {
                println(cerr, "all_different_test: unknown level {}", a);
                return EXIT_FAILURE;
            }
            break;
        }
    }

    auto view_cfg = parse_view_wrap_config_from_argv(argc, argv);

    constexpr int n_positions = 6;
    if (view_cfg.single_position && (*view_cfg.single_position < 0 || *view_cfg.single_position >= n_positions)) {
        println(cerr, "all_different view sweep: position {} out of range for n_positions = {}; skipping", *view_cfg.single_position, n_positions);
        return EXIT_SUCCESS;
    }

    // The duplicate and degenerate cases already cover every level, and write
    // fixed proof basenames, so only the default lane runs them: two lanes
    // writing one basename at once corrupt each other's proofs (issue #961).
    bool run_dup = view_wrap_config_is_effectively_bare(view_cfg, n_positions) && level == Level::GAC;

    vector<tuple<variant<int, pair<int, int>>, variant<int, pair<int, int>>, variant<int, pair<int, int>>, variant<int, pair<int, int>>,
        variant<int, pair<int, int>>, variant<int, pair<int, int>>>>
        data = {{pair{1, 6}, pair{1, 6}, pair{1, 6}, pair{1, 6}, pair{1, 6}, pair{1, 6}}, //
            {pair{0, 5}, pair{1, 6}, pair{2, 7}, pair{3, 8}, pair{4, 9}, pair{5, 6}},     //
            // issue #108: constants in hall set crash prove_matching_is_too_small
            {pair{-2, 3}, 5, pair{3, 5}, pair{3, 6}, 3, pair{3, 5}}, //
            // issue #108: constants in hall set crash prove_deletion_using_sccs
            {pair{1, 2}, pair{1, 2}, 3, pair{3, 4}, pair{4, 5}, pair{5, 6}}, //
            // issue #254: fully all-constant arguments (genuine
            // ConstantIntegerVariableIDs), both directions.
            {1, 2, 3, 4, 5, 6},  // all distinct constants (tautology)
            {1, 1, 3, 4, 5, 6},  // two equal constants (contradiction)
            {7, 7, 7, 7, 7, 7}}; // all equal constants (contradiction)

    mt19937 rand(*get_seed());
    for (int x = 0; x < 10; ++x)
        generate_random_data(rand, data, random_bounds(-10, 10, 2, 5), random_bounds(-10, 10, 2, 5), random_bounds(-10, 10, 2, 5),
            random_bounds(-10, 10, 2, 5), random_bounds(-10, 10, 2, 5), random_bounds(-10, 10, 2, 5));

    for (int x = 0; x < 10; ++x)
        generate_random_data(rand, data, random_bounds(-10, 10, 2, 5), random_constant(-10, 10), random_bounds(-10, 10, 2, 5),
            random_bounds(-10, 10, 2, 5), random_bounds(-10, 10, 2, 5), random_bounds(-10, 10, 2, 5));

    for (int x = 0; x < 10; ++x)
        generate_random_data(rand, data, random_bounds(-10, 10, 2, 5), random_constant(-10, 10), random_bounds(-10, 10, 2, 5),
            random_bounds(-10, 10, 2, 5), random_constant(-10, 10), random_bounds(-10, 10, 2, 5));

    for (int x = 0; x < 10; ++x)
        generate_random_data(rand, data, random_constant(-10, 10), random_constant(-10, 10), random_constant(-10, 10), random_constant(-10, 10),
            random_constant(-10, 10), random_constant(-10, 10));

    for (bool proofs : {false, true}) {
        if (proofs && ! can_run_veripb())
            continue;
        for (auto & [r1, r2, r3, r4, r5, r6] : data)
            run_all_different_test(proofs, level, view_cfg, r1, r2, r3, r4, r5, r6);

        // Duplicate-variable cases for both flavours: smallest non-trivial
        // pair, a duplicate among more variables, and two duplicate runs.
        if (run_dup) {
            for (auto & [unique_domains, positions] : vector<pair<vector<vector<int>>, vector<int>>>{{{{0, 1}}, {0, 0}}, //
                     {{{0, 3}, {0, 3}}, {0, 0, 1}},                                                                      //
                     {{{0, 3}, {0, 3}}, {0, 0, 1, 1}}}) {
                run_alldiff_dup_test(proofs, unique_domains, positions, "gac", consistency::GAC{});
                run_alldiff_dup_test(proofs, unique_domains, positions, "bc", consistency::BC{});
                run_alldiff_dup_test(proofs, unique_domains, positions, "vc", consistency::VC{});
            }

            // Degenerate collections (issue #254).
            run_alldiff_collection_test(proofs, "empty", {});
            run_alldiff_collection_test(proofs, "single_var", {pair{0, 2}});
            run_alldiff_collection_test(proofs, "single_const", {5});
            run_alldiff_collection_test(proofs, "const_distinct", {1, 2, 3});
            run_alldiff_collection_test(proofs, "const_dup", {1, 2, 1});

            run_alldiff_aliased_views_test(proofs);
        }
    }

    if (level == Level::StagedGAC)
        run_staging_happens_test();

    return EXIT_SUCCESS;
}
