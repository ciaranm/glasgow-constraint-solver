#include <gcs/constraints/innards/constraints_test_utils.hh>
#include <gcs/constraints/mdd/mdd.hh>
#include <gcs/exception.hh>
#include <gcs/problem.hh>
#include <gcs/search_heuristics.hh>
#include <gcs/solve.hh>

#include <cstdlib>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>
#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/core.h>
#include <fmt/ostream.h>
#endif

using std::cerr;
using std::flush;
using std::make_optional;
using std::nullopt;
using std::pair;
using std::set;
using std::string;
using std::tuple;
using std::unordered_map;
using std::vector;
using std::ranges::find;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::print;
using std::println;
#else
using fmt::print;
using fmt::println;
#endif

using namespace gcs;
using namespace gcs::test_innards;

auto run_mdd_test(bool proofs, const string & desc, vector<pair<int, int>> var_ranges, vector<vector<unordered_map<Integer, long>>> layer_transitions,
    vector<long> nodes_per_layer, vector<long> accepting_terminals) -> void
{
    print(cerr, "mdd {} {} vars{}", desc, var_ranges.size(), proofs ? " with proofs:" : ":");
    cerr << flush;

    auto mdd_accepts = [&](const vector<int> & seq) -> bool {
        long node = 0;
        for (size_t i = 0; i < seq.size(); ++i) {
            auto it = layer_transitions[i][node].find(Integer{seq[i]});
            if (it == layer_transitions[i][node].end())
                return false;
            node = it->second;
        }
        return find(accepting_terminals, node) != accepting_terminals.end();
    };

    set<tuple<vector<int>>> expected, actual;
    build_expected(expected, [&](vector<int> seq) { return mdd_accepts(seq); }, var_ranges);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    vector<IntegerVariableID> vars;
    for (const auto & [lo, hi] : var_ranges)
        vars.push_back(p.create_integer_variable(Integer(lo), Integer(hi)));
    p.post(MDD{vars, layer_transitions, nodes_per_layer, accepting_terminals});

    auto proof_name = proofs ? make_optional("mdd_test") : nullopt;
    solve_for_tests_checking_gac(p, proof_name, expected, actual, tuple{vars});
    check_results(proof_name, expected, actual);
}

auto run_all_tests(bool proofs) -> void
{
    // 3-variable MDD over {0,1,2}.
    // Layer 0 (root): node 0 -> 0 via val 0, val 1, val 2 to layer-1 nodes 0, 1, 2 respectively.
    // Layer 1: each of {0,1,2} -> single layer-2 node depending on value.
    //   node 0 takes val 2 -> node 0 (in layer 2); node 1 takes val 2 -> node 0; node 2 takes val 0 -> node 1.
    // Layer 2: node 0 takes val 0 -> terminal 0; node 1 takes val 0 -> terminal 0.
    // Only accepting terminal is 0; accepts 3 sequences: (0,2,0), (1,2,0), (2,0,0).
    run_mdd_test(proofs, "xcsp3 example", {{0, 2}, {0, 2}, {0, 2}},
        {{{{0_i, 0}, {1_i, 1}, {2_i, 2}}}, {{{2_i, 0}}, {{2_i, 0}}, {{0_i, 1}}}, {{{0_i, 0}}, {{0_i, 0}}}}, {1, 3, 2, 1}, {0});

    // 4-variable boolean MDD: accept iff exactly one 1 appears.
    // Layer i state = number of 1s seen so far (0, 1, 2+). Last state is dead.
    run_mdd_test(proofs, "exactly one 1", {{0, 1}, {0, 1}, {0, 1}, {0, 1}},
        {{{{0_i, 0}, {1_i, 1}}}, {{{0_i, 0}, {1_i, 1}}, {{0_i, 1}, {1_i, 2}}}, {{{0_i, 0}, {1_i, 1}}, {{0_i, 1}, {1_i, 2}}, {}},
            {{{0_i, 0}, {1_i, 1}}, {{0_i, 1}, {1_i, 2}}, {}}},
        {1, 2, 3, 3, 3}, {1});

    // Layered MDD with non-uniform layer widths: tests proper per-layer indexing.
    // 3 vars over {0,1,2}.
    // Layer 0: 1 node. Layer 1: 2 nodes. Layer 2: 3 nodes. Layer 3: 1 node (terminal).
    // Layer 0 transitions: val 0 -> L1 node 0; val 1 -> L1 node 1; val 2 -> L1 node 1.
    // Layer 1 transitions: L1 node 0: val 0,1 -> L2 node 0, val 2 -> L2 node 1.
    //                      L1 node 1: val 0 -> L2 node 2.
    // Layer 2 transitions: L2 node 0: val 0 -> terminal; L2 node 1: val 1 -> terminal;
    //                      L2 node 2: val 2 -> terminal.
    run_mdd_test(proofs, "non-uniform widths", {{0, 2}, {0, 2}, {0, 2}},
        {{{{0_i, 0}, {1_i, 1}, {2_i, 1}}}, {{{0_i, 0}, {1_i, 0}, {2_i, 1}}, {{0_i, 2}}}, {{{0_i, 0}}, {{1_i, 0}}, {{2_i, 0}}}}, {1, 2, 3, 1}, {0});

    // GAC-forced pruning: 3 boolean vars; MDD accepts (1,0,1) and (0,1,0) only.
    // After posting at root, both must be free; but for each pair of fixed extremes,
    // GAC should be derivable.
    run_mdd_test(proofs, "two paths", {{0, 1}, {0, 1}, {0, 1}}, {{{{0_i, 0}, {1_i, 1}}}, {{{1_i, 0}}, {{0_i, 1}}}, {{{0_i, 0}}, {{1_i, 0}}}},
        {1, 2, 2, 1}, {0});

    // Unsatisfiable: no accepting terminals.
    run_mdd_test(proofs, "no accepting terminals", {{0, 1}, {0, 1}, {0, 1}},
        {{{{0_i, 0}, {1_i, 1}}}, {{{0_i, 0}, {1_i, 1}}, {{0_i, 1}, {1_i, 0}}}, {{{0_i, 0}, {1_i, 1}}, {{0_i, 1}, {1_i, 0}}}}, {1, 2, 2, 2}, {});

    // Variable domains narrower than the MDD alphabet: the transitions on 2
    // are outside every domain, so since #1409 they get no row at all, as in
    // cake's encoding, and GAC must still verify without them.
    run_mdd_test(proofs, "narrow domains vs alphabet", {{0, 1}, {0, 1}, {0, 1}},
        {{{{0_i, 0}, {1_i, 1}, {2_i, 1}}}, {{{0_i, 0}, {1_i, 0}, {2_i, 1}}, {{0_i, 0}}}, {{{0_i, 0}}, {{1_i, 0}}}}, {1, 2, 2, 1}, {0});

    // No variables: the empty sequence is accepted exactly when the root is an
    // accepting terminal (#1329).
    run_mdd_test(proofs, "no variables, root accepting", {}, {}, {1}, {0});
    run_mdd_test(proofs, "no variables, root not accepting", {}, {}, {1}, {});
}

// Malformed indices are refused when the constraint is built (#1333). Before,
// an out-of-range target, final state or count went straight into a vector in
// the propagator or the proof model: a segfault, a ProofError, or a silently
// accepted constraint, depending on the shape and the strategy.
auto run_malformed_tests() -> bool
{
    Problem p;
    auto x = p.create_integer_variable(0_i, 1_i, "x");
    auto y = p.create_integer_variable(0_i, 1_i, "y");

    bool ok = true;
    auto expect = [&](const string & label, bool refused, auto && build) {
        try {
            build();
            if (refused) {
                println(cerr, "malformed {}: accepted, expected InvalidProblemDefinitionException", label);
                ok = false;
            }
        }
        catch (const InvalidProblemDefinitionException &) {
            if (! refused) {
                println(cerr, "well-formed {}: refused", label);
                ok = false;
            }
        }
    };

    using Layers = vector<vector<unordered_map<Integer, long>>>;
    vector<IntegerVariableID> xy{x, y};
    auto mdd = [&](const string & label, bool refused, const Layers & t, const vector<long> & npl, const vector<long> & terminals) {
        expect(label, refused, [&] { [[maybe_unused]] MDD m{xy, t, npl, terminals}; });
    };

    // One node per layer, both values to node 0, as the base shape.
    mdd("target past the next layer", true, {{{{0_i, 0L}, {1_i, 3L}}}, {{{0_i, 0L}, {1_i, 0L}}}}, {1, 1, 1}, {0});
    // Exactly one past the last node, so that a check of > where >= is meant
    // does not pass (#1482).
    mdd("target at the next layer's node count", true, {{{{0_i, 0L}, {1_i, 1L}}}, {{{0_i, 0L}, {1_i, 0L}}}}, {1, 1, 1}, {0});
    mdd("terminal at the last layer's node count", true, {{{{0_i, 0L}}}, {{{0_i, 0L}}}}, {1, 1, 1}, {0, 1});
    mdd("negative target other than -1", true, {{{{0_i, -2L}}}, {{{0_i, 0L}}}}, {1, 1, 1}, {0});
    mdd("terminal past the last layer", true, {{{{0_i, 0L}}}, {{{0_i, 0L}}}}, {1, 1, 1}, {0, 5});
    mdd("negative terminal", true, {{{{0_i, 0L}}}, {{{0_i, 0L}}}}, {1, 1, 1}, {-1});
    mdd("negative node count", true, {{{{0_i, 0L}}}, {}}, {1, -1, 1}, {0});
    mdd("more node maps than nodes", true, {{{{0_i, 0L}}}, {{{0_i, 0L}}, {{0_i, 0L}}}}, {1, 1, 1}, {0});
    expect("terminal with no variables past the only node", true, [&] { [[maybe_unused]] MDD m{{}, {}, {1}, {1}}; });

    // -1 is "no transition", as a missing entry is, and an empty later layer
    // is unsatisfiable rather than malformed.
    mdd("-1 target", false, {{{{0_i, -1L}, {1_i, 0L}}}, {{{0_i, 0L}}}}, {1, 1, 1}, {0});
    mdd("empty later layer", false, {{{{0_i, -1L}}}, {}}, {1, 0, 1}, {0});

    return ok;
}

// Variables declared far wider than anything the diagram reads, and a search
// afterwards. The cost per node used to follow the declared width, too (#1339),
// though nothing here measures that.
auto run_wide_alphabet_test() -> bool
{
    // An even number of ones, over zeroes and ones.
    constexpr int n = 8;
    vector<vector<unordered_map<Integer, long>>> layers(n, {{{0_i, 0}, {1_i, 1}}, {{0_i, 1}, {1_i, 0}}});
    layers[0].pop_back();
    vector<long> nodes_per_layer(n + 1, 2);
    nodes_per_layer[0] = 1;

    Problem p;
    auto vars = p.create_integer_variable_vector(n, -5000_i, 5000_i, "x");
    p.post(MDD{vars, layers, nodes_per_layer, {0}});
    bool all_even = true;
    auto stats = solve(p, [&](const CurrentState & s) -> bool {
        auto ones = 0_i;
        for (const auto & v : vars) {
            all_even = all_even && (s(v) == 0_i || s(v) == 1_i);
            ones += s(v);
        }
        all_even = all_even && ones % 2_i == 0_i;
        return true;
    });
    if (all_even && stats.solutions == (1 << (n - 1)))
        return true;
    println(cerr, "MDD wide alphabet: {} solutions, all even: {}", stats.solutions, all_even);
    return false;
}

// The first decision leaves one of two paths through a very long, narrow graph,
// so everything on the other dies in one cascade as deep as the sequence is
// long. When the cascade was recursive this overflowed the native stack (#1351).
// Deciding the first position sends it forwards, and the last, backwards.
auto run_long_cascade_test(const string & name, bool decide_first, const auto & post) -> bool
{
    constexpr int n = 100000;
    Problem p;
    auto vars = p.create_integer_variable_vector(n, 0_i, 1_i, "x");
    post(p, vars);

    set<pair<Integer, Integer>> ends;
    auto stats = solve_with(p,
        SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
                           ends.emplace(s(vars.front()), s(vars.back()));
                           return true;
                       },
            .branch = branch_with(
                variable_order::in_order(vector<IntegerVariableID>{decide_first ? vars.front() : vars.back()}), value_order::smallest_first())});

    if (stats.solutions != 2 || stats.recursions != 3 || ends != set<pair<Integer, Integer>>{{0_i, 0_i}, {1_i, 1_i}}) {
        println(cerr, "{} long cascade, deciding the {} position: {} solutions in {} recursions", name, decide_first ? "first" : "last",
            stats.solutions, stats.recursions);
        return false;
    }
    return true;
}

auto run_long_cascade_tests() -> bool
{
    auto post = [](Problem & p, const auto & vars) {
        // Accepts all zeroes and all ones, with a node for each after the root.
        vector<vector<unordered_map<Integer, long>>> layers(vars.size(), {{{0_i, 0}}, {{1_i, 1}}});
        layers[0] = {{{0_i, 0}, {1_i, 1}}};
        vector<long> nodes_per_layer(vars.size() + 1, 2);
        nodes_per_layer[0] = 1;
        p.post(MDD{vars, layers, nodes_per_layer, {0, 1}});
    };

    bool ok = true;
    for (bool decide_first : {true, false})
        ok = run_long_cascade_test("MDD", decide_first, post) && ok;
    return ok;
}

auto main(int argc, char * argv[]) -> int
{
    establish_and_announce_seed(argc, argv);

    if (! run_malformed_tests() || ! run_wide_alphabet_test() || ! run_long_cascade_tests())
        return EXIT_FAILURE;

    for (bool proofs : {false, true}) {
        if (proofs && ! can_run_veripb())
            continue;
        run_all_tests(proofs);
    }

    return EXIT_SUCCESS;
}
