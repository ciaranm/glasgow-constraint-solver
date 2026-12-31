#include <gcs/constraints/innards/constraints_test_utils.hh>
#include <gcs/constraints/regular/regex.hh>
#include <gcs/constraints/regular/regular.hh>
#include <gcs/constraints/regular/regular_bacchus.hh>
#include <gcs/constraints/regular/regular_legacy.hh>
#include <gcs/exception.hh>
#include <gcs/problem.hh>
#include <gcs/search_heuristics.hh>
#include <gcs/solve.hh>

#include <algorithm>
#include <cstddef>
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
using std::cmp_less;
using std::flush;
using std::make_optional;
using std::move;
using std::nullopt;
using std::pair;
using std::set;
using std::string;
using std::tuple;
using std::unordered_map;
using std::vector;
using std::ranges::any_of;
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

auto run_regular_test(bool proofs, const ViewWrapConfig & view_cfg, const string & desc, vector<pair<int, int>> var_ranges, long num_states,
    vector<unordered_map<Integer, long>> transitions, vector<long> final_states) -> void
{
    auto wraps = wraps_for_positions(view_cfg, static_cast<int>(var_ranges.size()));
    print(cerr, "regular [{}] {} {} vars{}", view_wrap_config_label(view_cfg), desc, var_ranges.size(), proofs ? " with proofs:" : ":");
    cerr << flush;

    auto dfa_accepts = [&](const vector<int> & seq) -> bool {
        long state = 0;
        for (int val : seq) {
            auto it = transitions[state].find(Integer(val));
            if (it == transitions[state].end() || it->second == -1L)
                return false;
            state = it->second;
        }
        return find(final_states, state) != final_states.end();
    };

    set<tuple<vector<int>>> expected, actual;
    build_expected(expected, [&](vector<int> seq) { return dfa_accepts(seq); }, var_ranges);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    vector<IntegerVariableID> vars;
    for (std::size_t i = 0; i < var_ranges.size(); ++i)
        vars.push_back(create_integer_variable_or_constant_with_view(p, var_ranges.at(i), wraps.at(i)));
    p.post(Regular{vars, num_states, transitions, final_states});

    auto proof_name = proofs ? make_optional("regular_test_" + view_wrap_config_label(view_cfg)) : nullopt;
    solve_for_tests_checking_gac(p, proof_name, expected, actual, tuple{vars});
    check_results(proof_name, expected, actual);
}

// Dup-variable test: Regular with the same handle at several positions.
// Each position is processed independently by the DFA; aliasing forces
// those positions to take the same letter. Consistency isn't checked
// on dup runs; see dev_docs/constraints.md (the new-constraint checklist, item 7).
auto run_dup_regular_test(bool proofs, const string & label, const vector<pair<int, int>> & unique_domains, const vector<int> & positions,
    long num_states, vector<unordered_map<Integer, long>> transitions, vector<long> final_states) -> void
{
    print(cerr, "regular dup {} unique_doms={} positions={}{}", label, unique_domains, positions, proofs ? " with proofs:" : ":");
    cerr << flush;

    auto dfa_accepts = [&](const vector<int> & seq) -> bool {
        long state = 0;
        for (int val : seq) {
            auto it = transitions[state].find(Integer(val));
            if (it == transitions[state].end() || it->second == -1L)
                return false;
            state = it->second;
        }
        return find(final_states, state) != final_states.end();
    };

    set<tuple<vector<int>>> expected, actual;
    build_expected(
        expected,
        [&](const vector<int> & unique_vals) -> bool {
            vector<int> seq;
            for (auto pos : positions)
                seq.push_back(unique_vals.at(pos));
            return dfa_accepts(seq);
        },
        unique_domains);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    vector<IntegerVariableID> unique_vars;
    for (const auto & [lo, hi] : unique_domains)
        unique_vars.push_back(p.create_integer_variable(Integer(lo), Integer(hi)));
    vector<IntegerVariableID> vars;
    for (auto pos : positions)
        vars.push_back(unique_vars.at(pos));
    p.post(Regular{vars, num_states, transitions, final_states});

    auto proof_name = proofs ? make_optional("regular_test_dup_" + label) : nullopt;
    solve_for_tests(p, proof_name, actual, tuple{unique_vars});
    check_results(proof_name, expected, actual);
}

// Regex-string form of the constraint. The oracle is the independent reference
// matcher from regular/regex.hh, given the same contiguous min..max alphabet
// that Regular::prepare derives from the variable domains.
auto run_regular_regex_test(bool proofs, const string & label, const string & regex, const vector<pair<int, int>> & var_ranges,
    const string & same_regex_but_small = "") -> void
{
    print(cerr, "regular regex {} \"{}\" {} vars{}", label, regex, var_ranges.size(), proofs ? " with proofs:" : ":");
    cerr << flush;

    int lo = var_ranges.front().first, hi = var_ranges.front().second;
    for (const auto & [a, b] : var_ranges) {
        lo = a < lo ? a : lo;
        hi = b > hi ? b : hi;
    }
    IntervalSet<Integer> alphabet{Integer(lo), Integer(hi)};

    auto accepts = [&](const vector<int> & seq) -> bool {
        vector<Integer> as_integers;
        for (int v : seq)
            as_integers.push_back(Integer(v));
        return gcs::innards::regex_reference_accepts(same_regex_but_small.empty() ? regex : same_regex_but_small, alphabet, as_integers);
    };

    set<tuple<vector<int>>> expected, actual;
    build_expected(expected, [&](vector<int> seq) { return accepts(seq); }, var_ranges);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    vector<IntegerVariableID> vars;
    for (const auto & [a, b] : var_ranges)
        vars.push_back(p.create_integer_variable(Integer(a), Integer(b)));
    p.post(Regular{vars, regex});

    auto proof_name = proofs ? make_optional("regular_regex_test_" + label) : nullopt;
    solve_for_tests_checking_gac(p, proof_name, expected, actual, tuple{vars});
    check_results(proof_name, expected, actual);
}

// run_regular_nfa_test's proofs at the assertion levels, where a strategy's
// scaffolding is mostly not written, but the solution lines still need what is
// left to fix every state flag (issue #1332). The variables are declared by
// their values, because above Links unit propagation cannot recover the bounds
// of every range, such as 1..6 (#1330).
auto run_regular_nfa_assertion_levels_test(const string & label, const vector<pair<int, int>> & var_ranges,
    const vector<unordered_map<Integer, set<long>>> & transitions, const vector<long> & final_states) -> void
{
    for (const auto & [strategy_name, strategy] :
        vector<pair<string, RegularProofStrategy>>{{"upfront", proof_strategy::Upfront{}}, {"percall", proof_strategy::PerCall{}}})
        for (const auto & [level_name, level] : vector<pair<string, AssertionLevel>>{
                 {"definitions", AssertionLevel::Definitions}, {"links", AssertionLevel::Links}, {"inferences", AssertionLevel::Inferences}}) {
            println(cerr, "regular nfa {} {} at assertion level {}", label, strategy_name, level_name);

            Problem p;
            vector<IntegerVariableID> vars;
            for (const auto & [a, b] : var_ranges) {
                vector<Integer> values;
                for (int v = a; v <= b; ++v)
                    values.push_back(Integer(v));
                vars.push_back(p.create_integer_variable(values));
            }
            p.post(Regular{vars, static_cast<long>(transitions.size()), transitions, final_states}.with_proof_strategy(strategy));

            auto proof_name = "regular_nfa_levels_test_" + label + "_" + strategy_name + "_" + level_name;
            auto options = ProofOptions{ProofFileNames{proof_name}};
            options.set_assertion_level(level);
            solve_with(p, SolveCallbacks{.solution = [](const CurrentState &) -> bool { return true; }, .stats_report = silent_stats_report()},
                make_optional(options));
            if (! run_veripb(veripb_checked_deletion_flag, proof_name + ".opb", proof_name + ".pbp"))
                throw UnexpectedException{"veripb verification failed"};
            dispose_of_proof_files(proof_name);
        }
}

// A non-deterministic automaton through the public constructor that takes
// one, under the strategies that accept one. The oracle simulates the
// automaton directly.
auto run_regular_nfa_test(bool proofs, const string & label, const vector<pair<int, int>> & var_ranges,
    const vector<unordered_map<Integer, set<long>>> & transitions, const vector<long> & final_states) -> void
{
    auto accepts = [&](const vector<int> & seq) -> bool {
        set<long> active{0};
        for (int val : seq) {
            set<long> next;
            for (auto q : active)
                if (cmp_less(q, transitions.size()))
                    if (auto it = transitions[q].find(Integer(val)); it != transitions[q].end())
                        next.insert(it->second.begin(), it->second.end());
            active = move(next);
        }
        return any_of(final_states, [&](long f) { return active.contains(f); });
    };

    for (const auto & [strategy_name, strategy] :
        vector<pair<string, RegularProofStrategy>>{{"upfront", proof_strategy::Upfront{}}, {"percall", proof_strategy::PerCall{}}}) {
        print(cerr, "regular nfa {} {} {} vars{}", label, strategy_name, var_ranges.size(), proofs ? " with proofs:" : ":");
        cerr << flush;

        set<tuple<vector<int>>> expected, actual;
        build_expected(expected, [&](vector<int> seq) { return accepts(seq); }, var_ranges);
        println(cerr, " expecting {} solutions", expected.size());

        Problem p;
        vector<IntegerVariableID> vars;
        for (const auto & [a, b] : var_ranges)
            vars.push_back(p.create_integer_variable(Integer(a), Integer(b)));
        p.post(Regular{vars, static_cast<long>(transitions.size()), transitions, final_states}.with_proof_strategy(strategy));

        auto proof_name = proofs ? make_optional("regular_nfa_test_" + label + "_" + strategy_name) : nullopt;
        solve_for_tests_checking_gac(p, proof_name, expected, actual, tuple{vars});
        check_results(proof_name, expected, actual);
    }

    if (proofs)
        run_regular_nfa_assertion_levels_test(label, var_ranges, transitions, final_states);
}

auto run_all_nfa_tests(bool proofs) -> void
{
    // Two transitions on 0 out of the start, each completed by a different
    // second symbol: the XCSP3 reader used to keep only the first, losing
    // the word 0 0 (issue #1204). Unambiguous, so no canonical run.
    run_regular_nfa_test(proofs, "unambiguous", {{0, 1}, {0, 1}}, //
        {{{0_i, {1, 2}}}, {{1_i, {3}}}, {{0_i, {3}}}, {}}, {3});
    // Reading 1 can end in a final or a non-final state: one accepting run.
    // Every value is accepted, so the propagator prunes nothing and writes no
    // dead-state lines, and PerCall used to leave the non-final state's flag
    // unassigned at the solution line.
    run_regular_nfa_test(proofs, "nonfinal_sibling", {{0, 1}}, //
        {{{0_i, {3}}, {1_i, {1, 2}}}, {}, {}, {}}, {2, 3});
    // Two accepting runs on the word 0 1, ending in different final states.
    run_regular_nfa_test(proofs, "ambiguous", {{0, 1}, {0, 1}}, //
        {{{0_i, {1, 2}}}, {{1_i, {3}}}, {{1_i, {4}}}, {}, {}}, {3, 4});
    // Two accepting runs on the word 0 1 that meet again in the same state.
    run_regular_nfa_test(proofs, "ambiguous_reconverging", {{0, 1}, {0, 1}}, //
        {{{0_i, {1, 2}}}, {{1_i, {3}}}, {{1_i, {3}}}, {}}, {3});
    // "Contains a 1": the guessing automaton, with a run per 1 in the word,
    // over a domain with a value that has no transition at all.
    run_regular_nfa_test(proofs, "contains_a_1", {{0, 2}, {0, 1}, {0, 1}, {0, 1}}, //
        {{{0_i, {0}}, {1_i, {0, 1}}}, {{0_i, {1}}, {1_i, {1}}}}, {1});
    // A start state with many targets, one per value and all of them on 1, which
    // mostly die together whichever variable is decided first (#1352).
    run_regular_nfa_test(proofs, "fanout", {{1, 6}, {0, 1}}, //
        {{{1_i, {1, 2, 3, 4, 5, 6}}, {2_i, {2}}, {3_i, {3}}, {4_i, {4}}, {5_i, {5}}, {6_i, {6}}}, {{0_i, {7}}}, {{1_i, {7}}}, {{1_i, {7}}},
            {{1_i, {7}}}, {{1_i, {7}}}, {{1_i, {7}}}, {}},
        {7});
}

auto run_all_regex_tests(bool proofs) -> void
{
    // Deterministic: a fixed sequence.
    run_regular_regex_test(proofs, "concat", "0 1 0", {{0, 1}, {0, 1}, {0, 1}});
    // The 0*11*0* language from the Pesant example.
    run_regular_regex_test(proofs, "star", "0* 1 1* 0*", {{0, 1}, {0, 1}, {0, 1}, {0, 1}});
    // Genuine non-determinism: after reading a 1 the NFA can be in two states,
    // exercising the disjunctive transition clause in the proof model.
    run_regular_regex_test(proofs, "nfa_fanout", "1 2|1 3", {{1, 3}, {1, 3}});
    // Ambiguous expressions: some word has two accepting runs through the NFA,
    // so the proof pins the state flags to a canonical run (issue #1203).
    run_regular_regex_test(proofs, "ambiguous_union", "0|0", {{0, 1}});
    run_regular_regex_test(proofs, "ambiguous_stars", "0* 0*", {{0, 1}, {0, 1}});
    run_regular_regex_test(proofs, "ambiguous_prefix", "0 1*|0 1", {{0, 1}, {0, 1}});
    run_regular_regex_test(proofs, "contains_a_1", "(0|1)* 1 (0|1)*", {{0, 1}, {0, 1}, {0, 1}, {0, 1}});
    run_regular_regex_test(proofs, "ambiguous_ternary", "(0|1|2)* (1|2) (0|1|2)*|(0|2)*", {{0, 2}, {0, 2}, {0, 2}});
    // Wildcard expands to the domain's min..max.
    run_regular_regex_test(proofs, "wildcard", "0 . 0", {{0, 1}, {0, 1}, {0, 1}});
    // Counted quantifier with a trailing star.
    run_regular_regex_test(proofs, "counted", "0{1,2} 1*", {{0, 1}, {0, 1}, {0, 1}});
    // Negated class over an alphabet with a hole at the top of the range.
    run_regular_regex_test(proofs, "negclass", "[^0] [^0]", {{0, 2}, {0, 2}});
    // Integers far beyond the domains and the length (issue #1227): a class is
    // cut to the alphabet, and a count to how many copies fit. The third has no
    // word short enough, so its automaton has no final state. The reference
    // matcher does not shorten counts, so give it a small equivalent.
    run_regular_regex_test(proofs, "wide_class", "[1-1152921504606846975] [^1-1152921504606846975]", {{0, 2}, {0, 2}}, "[1-2] 0");
    run_regular_regex_test(proofs, "large_count", "(0?){1152921504606846975} 1{1,1152921504606846975}", {{0, 1}, {0, 1}, {0, 1}}, "0* 1 1*");
    run_regular_regex_test(proofs, "count_too_large", "1{1152921504606846975}", {{0, 1}, {0, 1}}, "1 1 1");
}

auto run_all_tests(bool proofs, const ViewWrapConfig & view_cfg, bool run_dup) -> void
{
    // DFA: even number of 0s, binary alphabet {0,1}
    // State 0 (initial, final): 0->1, 1->0
    // State 1: 0->0, 1->1
    run_regular_test(proofs, view_cfg, "even zeros", {{0, 1}, {0, 1}, {0, 1}}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                       //
        {0});

    // The same automaton over the alphabet {1,2} rather than {0,1}. Regular takes
    // the symbol values it is given rather than assuming a 0-based alphabet, and
    // fzn_regular relies on exactly that: FlatZinc regular numbers its alphabet
    // 1..S, so the transition table arrives keyed 1..S and the variables are handed
    // over unshifted. Before that, the redefinition shifted with a comprehension and
    // every explicit-transitions case here started its alphabet at 0, so nothing
    // covered a table whose keys miss zero.
    run_regular_test(proofs, view_cfg, "even ones, 1-based alphabet", {{1, 2}, {1, 2}, {1, 2}}, //
        2, {{{1_i, 1}, {2_i, 0}}, {{1_i, 0}, {2_i, 1}}},                                        //
        {0});

    // A 1-based alphabet with a gap in the middle: symbol 2 has no transition from
    // either state, so every solution must avoid it even though it sits inside the
    // variables' declared range. A bounds-only reading of the table cannot do this.
    run_regular_test(proofs, view_cfg, "1-based alphabet with a hole", {{1, 3}, {1, 3}, {1, 3}}, //
        2, {{{1_i, 1}, {3_i, 0}}, {{1_i, 0}, {3_i, 1}}},                                         //
        {0});

    // DFA: no two consecutive 0s, binary alphabet {0,1}
    // State 0 (initial, final): 0->1, 1->0
    // State 1 (final, last was 0): 0->dead (absent), 1->0
    run_regular_test(proofs, view_cfg, "no consecutive 0s", {{0, 1}, {0, 1}, {0, 1}, {0, 1}}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{1_i, 0}}},                                                //
        {0, 1});

    // DFA: sequence contains at least one 2, ternary alphabet {0,1,2}
    // State 0: 0->0, 1->0, 2->1
    // State 1 (final): all symbols -> 1
    run_regular_test(proofs, view_cfg, "contains 2", {{0, 2}, {0, 2}, {0, 2}}, //
        2, {{{0_i, 0}, {1_i, 0}, {2_i, 1}}, {{0_i, 1}, {1_i, 1}, {2_i, 1}}},   //
        {1});

    // Same DFA: first two variables restricted to {0,1}, last to {0,1,2}.
    // GAC must prune the last variable's domain to {2} at the root, since
    // no accepting path exists unless some variable carries the value 2.
    run_regular_test(proofs, view_cfg, "contains 2, last forced to 2", {{0, 1}, {0, 1}, {0, 2}}, //
        2, {{{0_i, 0}, {1_i, 0}, {2_i, 1}}, {{0_i, 1}, {1_i, 1}, {2_i, 1}}},                     //
        {1});

    // DFA: all symbols in the sequence must be identical, binary alphabet {0,1}
    // State 0 (initial): 0->1, 1->2
    // State 1 (all 0s so far, final): 0->1, 1->dead (absent)
    // State 2 (all 1s so far, final): 0->dead (absent), 1->2
    run_regular_test(proofs, view_cfg, "all same", {{0, 1}, {0, 1}, {0, 1}, {0, 1}}, //
        4, {{{0_i, 1}, {1_i, 2}}, {{0_i, 1}}, {{1_i, 2}}, {}},                       //
        {1, 2});

    // Unsatisfiable: no final states
    run_regular_test(proofs, view_cfg, "no final states", {{0, 1}, {0, 1}, {0, 1}}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                            //
        {});

    // Unsatisfiable: variable domains exclude all accepting paths.
    // "Contains 2" DFA with all variables restricted to {0,1} — 2 is never reachable.
    run_regular_test(proofs, view_cfg, "domain excludes accepting paths", {{0, 1}, {0, 1}, {0, 1}}, //
        2, {{{0_i, 0}, {1_i, 0}, {2_i, 1}}, {{0_i, 1}, {1_i, 1}, {2_i, 1}}},                        //
        {1});

    // Degenerate cases (issue #254). The even-zeros DFA: state 0 (initial) is
    // the "even count of 0s" state; 0 toggles state, 1 keeps it.
    // Empty sequence with the initial state accepting -> the empty word is
    // accepted (zero 0s is even).
    run_regular_test(proofs, view_cfg, "empty seq accepted", {}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},         //
        {0});
    // Empty sequence with only the non-initial state accepting -> the empty
    // word is rejected.
    run_regular_test(proofs, view_cfg, "empty seq rejected", {}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},         //
        {1});
    // Single fixed symbol, both directions.
    run_regular_test(proofs, view_cfg, "single fixed accepted", {{1, 1}}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                  //
        {0});                                                             // [1] has zero 0s: accepted
    run_regular_test(proofs, view_cfg, "single fixed rejected", {{0, 0}}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                  //
        {0});                                                             // [0] has one 0 (odd): rejected
    // Fully fixed multi-symbol accepted word.
    run_regular_test(proofs, view_cfg, "all fixed accepted", {{1, 1}, {0, 0}, {0, 0}}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                               //
        {0});                                                                          // two 0s (even): accepted
    // Mixed fixed + variable: only the middle symbol can make the count even.
    run_regular_test(proofs, view_cfg, "mixed fixed and variable", {{0, 0}, {0, 1}, {0, 0}}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                                     //
        {0});                                                                                // accepted only when the middle symbol is 1

    // Regex-string and dup tests use bare variables; only run them when no
    // wrapping is in effect, to avoid duplicating the bare coverage under
    // every wrap.
    if (! run_dup)
        return;

    run_all_regex_tests(proofs);
    run_all_nfa_tests(proofs);

    // Dup-variable cases: "even zeros" DFA with positions[0] reused.
    // {x, x, y} — two equal letters then y; "even zeros" wants total zeros
    // to be even, so two-of-the-same plus y leaves parity determined by y
    // when x=1, or determined by !y when x=0.
    run_dup_regular_test(proofs, "xxy_even_zeros", {{0, 1}, {0, 1}}, {0, 0, 1}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                        //
        {0});
    // {x, y, x} — non-adjacent dup.
    run_dup_regular_test(proofs, "xyx_even_zeros", {{0, 1}, {0, 1}}, {0, 1, 0}, //
        2, {{{0_i, 1}, {1_i, 0}}, {{0_i, 0}, {1_i, 1}}},                        //
        {0});
    // {x, x} with "all same" DFA: same handle at two positions ⇒ trivially
    // all-same; this just checks the DFA accepts.
    run_dup_regular_test(proofs, "xx_all_same", {{0, 1}}, {0, 0}, //
        4, {{{0_i, 1}, {1_i, 2}}, {{0_i, 1}}, {{1_i, 2}}, {}},    //
        {1, 2});
    // {x, x, y, y} with "all same": requires x == y so the sequence is constant.
    run_dup_regular_test(proofs, "xxyy_all_same", {{0, 1}, {0, 1}}, {0, 0, 1, 1}, //
        4, {{{0_i, 1}, {1_i, 2}}, {{0_i, 1}}, {{1_i, 2}}, {}},                    //
        {1, 2});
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

    using Sparse = vector<unordered_map<Integer, long>>;
    using Dense = vector<vector<long>>;
    using Multi = vector<unordered_map<Integer, set<long>>>;
    vector<IntegerVariableID> xy{x, y};

    // Every constructor that takes an automaton, over the same bad shapes.
    // RegularLegacy and RegularBacchus are internal, but are posted directly by
    // their own tests and by the large-domain audit, so they are held to it too.
    auto all_forms = [&](const string & label, bool refused, long n, const Sparse & sparse, const Dense & dense, const Multi & multi,
                         const vector<long> & finals) {
        expect("Regular sparse " + label, refused, [&] { [[maybe_unused]] Regular r{xy, n, sparse, finals}; });
        expect("Regular dense " + label, refused, [&] { [[maybe_unused]] Regular r{xy, n, dense, finals}; });
        expect("Regular multi " + label, refused, [&] { [[maybe_unused]] Regular r{xy, n, multi, finals}; });
        expect("RegularLegacy sparse " + label, refused, [&] { [[maybe_unused]] RegularLegacy r{xy, n, sparse, finals}; });
        expect("RegularLegacy dense " + label, refused, [&] { [[maybe_unused]] RegularLegacy r{xy, n, dense, finals}; });
        expect("RegularBacchus sparse " + label, refused, [&] { [[maybe_unused]] RegularBacchus r{xy, n, sparse, finals}; });
        expect("RegularBacchus dense " + label, refused, [&] { [[maybe_unused]] RegularBacchus r{xy, n, dense, finals}; });
    };

    all_forms(
        "target past the states", true, 2, {{{0_i, 1}, {1_i, 7}}, {{0_i, 0}}}, {{1, 7}, {0, -1}}, {{{0_i, {1}}, {1_i, {7}}}, {{0_i, {0}}}}, {0});
    all_forms("negative target other than -1", true, 2, {{{0_i, -2}}, {}}, {{-2}, {}}, {{{0_i, {-2}}}, {}}, {0});
    all_forms("final state past the states", true, 2, {{{0_i, 1}}, {{0_i, 0}}}, {{1}, {0}}, {{{0_i, {1}}}, {{0_i, {0}}}}, {0, 5});
    // Exactly one past the last state, so that a check of > where >= is meant
    // does not pass (#1482).
    all_forms("target at num_states", true, 2, {{{0_i, 1}, {1_i, 2}}, {{0_i, 0}}}, {{1, 2}, {0, -1}}, {{{0_i, {1}}, {1_i, {2}}}, {{0_i, {0}}}}, {0});
    all_forms("final state at num_states", true, 2, {{{0_i, 1}}, {{0_i, 0}}}, {{1}, {0}}, {{{0_i, {1}}}, {{0_i, {0}}}}, {0, 2});
    all_forms("negative final state", true, 2, {{{0_i, 1}}, {{0_i, 0}}}, {{1}, {0}}, {{{0_i, {1}}}, {{0_i, {0}}}}, {-1});
    all_forms("no states", true, 0, {}, {}, {}, {});
    all_forms("more rows than states", true, 1, {{{0_i, 0}}, {{0_i, 0}}}, {{0}, {0}}, {{{0_i, {0}}}, {{0_i, {0}}}}, {0});

    // Fewer rows than states is fine: the missing states have no transitions.
    // And -1 is "no transition" in the single-target forms.
    all_forms("fewer rows than states", false, 3, {{{0_i, 1}}}, {{1}}, {{{0_i, {1}}}}, {2});
    expect("Regular sparse -1 target", false, [&] { [[maybe_unused]] Regular r{xy, 2, Sparse{{{0_i, -1}, {1_i, 1}}, {}}, {1}}; });
    expect("Regular dense -1 target", false, [&] { [[maybe_unused]] Regular r{xy, 2, Dense{{-1, 1}, {}}, {1}}; });
    expect("Regular multi -1 target", true, [&] { [[maybe_unused]] Regular r{xy, 2, Multi{{{0_i, {-1}}}, {}}, {1}}; });

    return ok;
}

// Variables declared far wider than anything the automaton reads, and a search
// afterwards. Every other wide case stops at the root. The cost per node used to
// follow the declared width, too (#1339), though nothing here measures that.
auto run_wide_alphabet_tests() -> bool
{
    // An even number of ones, over zeroes and ones.
    vector<unordered_map<Integer, long>> transitions{{{0_i, 0}, {1_i, 1}}, {{0_i, 1}, {1_i, 0}}};
    vector<long> final_states{0};
    constexpr int n = 8;

    auto run = [&](const string & name, const auto & post) -> bool {
        Problem p;
        auto vars = p.create_integer_variable_vector(n, -5000_i, 5000_i, "x");
        post(p, vars);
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
        println(cerr, "{} wide alphabet: {} solutions, all even: {}", name, stats.solutions, all_even);
        return false;
    };

    bool ok = true;
    ok = run("Regular", [&](Problem & p, const auto & vars) { p.post(Regular{vars, 2, transitions, final_states}); }) && ok;
    ok = run("RegularLegacy", [&](Problem & p, const auto & vars) { p.post(RegularLegacy{vars, 2, transitions, final_states}); }) && ok;
    ok = run("RegularBacchus", [&](Problem & p, const auto & vars) { p.post(RegularBacchus{vars, 2, transitions, final_states}); }) && ok;
    return ok;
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
    // Accepts all zeroes and all ones.
    vector<unordered_map<Integer, long>> transitions{{{0_i, 1}, {1_i, 2}}, {{0_i, 1}}, {{1_i, 2}}};
    vector<long> final_states{1, 2};

    bool ok = true;
    for (bool decide_first : {true, false}) {
        ok = run_long_cascade_test(
                 "Regular", decide_first, [&](Problem & p, const auto & vars) { p.post(Regular{vars, 3, transitions, final_states}); }) &&
            ok;
        ok = run_long_cascade_test(
                 "RegularLegacy", decide_first, [&](Problem & p, const auto & vars) { p.post(RegularLegacy{vars, 3, transitions, final_states}); }) &&
            ok;
        ok = run_long_cascade_test("RegularBacchus", decide_first,
                 [&](Problem & p, const auto & vars) { p.post(RegularBacchus{vars, 3, transitions, final_states}); }) &&
            ok;
    }
    return ok;
}

// A variable whose two values are as far apart as they can be. With no proof
// there is nothing to write for the values between them, and this regular
// expression says nothing about them either, so none of them should be visited:
// this used to run out of memory (issue #1227).
auto run_wide_regex_test() -> bool
{
    for (const auto & strategy : vector<RegularProofStrategy>{proof_strategy::Upfront{}, proof_strategy::PerCall{}}) {
        println(cerr, "regular regex over a wide variable");
        Problem p;
        auto x = p.create_integer_variable(vector<Integer>{0_i, Integer::max_bounded_value()});
        auto y = p.create_integer_variable(0_i, 1_i);
        p.post(Regular{{x, y}, "0{1,5} [1-3]|7 (7 7)*"}.with_proof_strategy(strategy));
        vector<pair<Integer, Integer>> solutions;
        solve_with(p, SolveCallbacks{.solution = [&](const CurrentState & s) -> bool {
            solutions.emplace_back(s(x), s(y));
            return true;
        }});
        if (solutions != vector<pair<Integer, Integer>>{{0_i, 1_i}}) {
            println(cerr, "wrong solutions for the regular regex over a wide variable");
            return false;
        }
    }
    return true;
}

auto main(int argc, char * argv[]) -> int
{
    establish_and_announce_seed(argc, argv);

    if (! run_malformed_tests() || ! run_wide_regex_test())
        return EXIT_FAILURE;

    auto view_cfg = parse_view_wrap_config_from_argv(argc, argv);

    // Sequence positions wrapped by the single-position sweep. The fixed
    // data tops out at 4 vars, so a single-position index beyond this would
    // wrap nothing on any test; detect and skip rather than emit a duplicate
    // bare run. mixed/uniform wrap every position.
    constexpr int n_positions = 4;
    if (view_cfg.single_position && (*view_cfg.single_position < 0 || *view_cfg.single_position >= n_positions)) {
        println(cerr, "regular view sweep: position {} out of range for n_positions = {}; skipping", *view_cfg.single_position, n_positions);
        return EXIT_SUCCESS;
    }

    bool run_dup = view_wrap_config_is_effectively_bare(view_cfg, n_positions);

    if (run_dup && (! run_wide_alphabet_tests() || ! run_long_cascade_tests()))
        return EXIT_FAILURE;

    for (bool proofs : {false, true}) {
        if (proofs && ! can_run_veripb())
            continue;
        run_all_tests(proofs, view_cfg, run_dup);
    }

    return EXIT_SUCCESS;
}
