#include <gcs/constraints/comparison.hh>
#include <gcs/constraints/divide.hh>
#include <gcs/constraints/equals.hh>
#include <gcs/constraints/innards/constraints_test_utils.hh>
#include <gcs/constraints/modulus.hh>
#include <gcs/exception.hh>
#include <gcs/problem.hh>

#include <cstdlib>
#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <print>
#else
#include <fmt/core.h>
#include <fmt/ostream.h>
#endif
#include <iostream>
#include <limits>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using std::cerr;
using std::flush;
using std::make_optional;
using std::mt19937;
using std::nullopt;
using std::pair;
using std::set;
using std::string;
using std::tuple;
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

namespace
{
    auto div_ok(int a, int b, int c) -> bool
    {
        return 0 != b && a / b == c;
    }

    auto mod_ok(int a, int b, int c) -> bool
    {
        return 0 != b && a % b == c;
    }

    auto level_name(const DivideConsistency & level) -> string
    {
        return overloaded{                                              //
            [](const consistency::Auto &) -> string { return "auto"; }, //
            [](const consistency::BC &) -> string { return "bc"; },     //
            [](const consistency::Tabulated &) -> string { return "tabulated"; }}
            .visit(level);
    }

    auto post_divmod(Problem & p, bool is_div, IntegerVariableID x, IntegerVariableID y, IntegerVariableID out, const DivideConsistency & level)
        -> void
    {
        if (is_div)
            p.post(Divide{x, y, out}.with_consistency(level));
        else
            p.post(Modulus{x, y, out}.with_consistency(level));
    }
}

// Three distinct variables, optionally through views. The wraps invert the
// underlying domain, so the VISIBLE domains stay x_range / y_range / out_range
// and the expected solution set is the same under every wrap -- only the
// constraint-side encoding differs, which is what the view sweep is for.
string test_proof_suffix = "";

auto run_divmod_test(bool proofs, bool is_div, const DivideConsistency & level, bool check_gac, pair<int, int> x_range, pair<int, int> y_range,
    pair<int, int> out_range, vector<ViewWrap> wraps = {view_none(), view_none(), view_none()}) -> void
{
    print(cerr, "{} {} {} {} {} {} views {} {}", is_div ? "divide" : "modulus", level_name(level), check_gac ? "gac-checked" : "plain", x_range,
        y_range, out_range, view_wraps_label(wraps), proofs ? " with proofs:" : ":");
    cerr << flush;
    set<tuple<int, int, int>> expected, actual;

    auto is_satisfying = [&](int a, int b, int c) { return is_div ? div_ok(a, b, c) : mod_ok(a, b, c); };
    build_expected(expected, is_satisfying, x_range, y_range, out_range);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    auto x = create_integer_variable_or_constant_with_view(p, x_range, wraps.at(0), "x");
    auto y = create_integer_variable_or_constant_with_view(p, y_range, wraps.at(1), "y");
    auto out = create_integer_variable_or_constant_with_view(p, out_range, wraps.at(2), "out");

    post_divmod(p, is_div, x, y, out, level);

    auto proof_name = proofs ? make_optional("divide_modulus_test" + test_proof_suffix) : nullopt;

    if (check_gac)
        solve_for_tests_checking_gac(p, proof_name, expected, actual, tuple{x, y, out});
    else
        solve_for_tests(p, proof_name, actual, tuple{x, y, out});

    check_results(proof_name, expected, actual);
}

// Aliased shapes: x op x = out, x op y = x, and y op x = x.
auto run_divmod_alias_test(bool proofs, bool is_div, const DivideConsistency & level, bool check_gac, const string & shape, pair<int, int> x_range,
    pair<int, int> y_range) -> void
{
    print(cerr, "{} {} {} alias {} {} {} {}", is_div ? "divide" : "modulus", level_name(level), check_gac ? "gac-checked" : "plain", shape, x_range,
        y_range, proofs ? " with proofs:" : ":");
    cerr << flush;

    Problem p;
    auto x = p.create_integer_variable(Integer(x_range.first), Integer(x_range.second), "x");
    auto y = p.create_integer_variable(Integer(y_range.first), Integer(y_range.second), "y");

    auto op_ok = [&](int a, int b, int c) { return is_div ? div_ok(a, b, c) : mod_ok(a, b, c); };

    set<tuple<int, int>> expected, actual;
    if (shape == "xxy") {
        build_expected(expected, [&](int a, int b) { return op_ok(a, a, b); }, x_range, y_range);
        post_divmod(p, is_div, x, x, y, level);
    }
    else if (shape == "xyx") {
        build_expected(expected, [&](int a, int b) { return op_ok(a, b, a); }, x_range, y_range);
        post_divmod(p, is_div, x, y, x, level);
    }
    else if (shape == "yxx") {
        build_expected(expected, [&](int a, int b) { return op_ok(b, a, b); }, x_range, y_range);
        post_divmod(p, is_div, y, x, y, level);
    }
    else
        throw UnexpectedException{"unknown alias shape"};

    println(cerr, " expecting {} solutions", expected.size());

    auto proof_name = proofs ? make_optional("divide_modulus_test" + test_proof_suffix) : nullopt;

    if (check_gac)
        solve_for_tests_checking_gac(p, proof_name, expected, actual, tuple{x, y});
    else
        solve_for_tests(p, proof_name, actual, tuple{x, y});

    check_results(proof_name, expected, actual);
}

// Strength on operands whose sign is open, or decided only weakly (issue
// #1065), forced BC. First the root: after the first propagation every
// slot's bounds must be the hull of the relation over the declared domains.
auto run_divmod_root_hull_test(bool proofs, bool is_div, pair<int, int> x_range, pair<int, int> y_range, pair<int, int> out_range) -> void
{
    print(cerr, "{} bc root hull {} {} {}{}", is_div ? "divide" : "modulus", x_range, y_range, out_range, proofs ? " with proofs:" : ":");
    cerr << flush;

    set<tuple<int, int, int>> expected;
    build_expected(expected, [&](int a, int b, int c) { return is_div ? div_ok(a, b, c) : mod_ok(a, b, c); }, x_range, y_range, out_range);
    if (expected.empty())
        throw UnexpectedException{"a root hull fixture needs a solution"};
    vector<pair<int, int>> hull(3, pair{std::numeric_limits<int>::max(), std::numeric_limits<int>::min()});
    for (const auto & [a, b, c] : expected)
        for (auto [i, v] : vector<pair<int, int>>{{0, a}, {1, b}, {2, c}})
            hull[i] = pair{std::min(hull[i].first, v), std::max(hull[i].second, v)};
    println(cerr, " expecting {}", hull);

    Problem p;
    auto x = p.create_integer_variable(Integer(x_range.first), Integer(x_range.second), "x");
    auto y = p.create_integer_variable(Integer(y_range.first), Integer(y_range.second), "y");
    auto out = p.create_integer_variable(Integer(out_range.first), Integer(out_range.second), "out");
    post_divmod(p, is_div, x, y, out, consistency::BC{});

    auto proof_name = proofs ? make_optional("divide_modulus_test" + test_proof_suffix) : nullopt;
    vector<pair<int, int>> root;
    solve_with(p, SolveCallbacks{.trace = [&](const CurrentState & s) -> bool {
        for (auto & v : {x, y, out})
            root.emplace_back(s.lower_bound(v).raw_value, s.upper_bound(v).raw_value);
        return false;
    }},
        proof_name ? make_optional<ProofOptions>(ProofFileNames{*proof_name}) : nullopt);
    if (proof_name)
        verify_proof_and_clean_up(*proof_name);

    if (root != hull) {
        println(cerr, "root bounds are {}", root);
        throw UnexpectedException{"root bounds are not the hull"};
    }
}

// A hole at 0 that another constraint makes in Divide's sign-open quotient has
// to wake it (issue #1102): no bound of the quotient changes, but its magnitude
// is then at least 1, which decides the signs here. The root must be the same
// hull whether the hole is there before Divide first runs, or is made after, by
// a constraint posted later or at the end of a chain of them.
auto run_divide_quotient_hole_test(
    bool proofs, const string & hole, pair<int, int> x_range, pair<int, int> y_range, pair<int, int> q_range, const ViewWrap & q_wrap) -> void
{
    print(cerr, "divide bc quotient hole {} {} {} {} views {}{}", hole, x_range, y_range, q_range, view_wraps_label({q_wrap}),
        proofs ? " with proofs:" : ":");
    cerr << flush;

    set<tuple<int, int, int>> expected;
    build_expected(expected, [&](int a, int b, int c) { return c != 0 && div_ok(a, b, c); }, x_range, y_range, q_range);
    vector<pair<int, int>> hull(3, pair{std::numeric_limits<int>::max(), std::numeric_limits<int>::min()});
    for (const auto & [a, b, c] : expected)
        for (auto [i, v] : vector<pair<int, int>>{{0, a}, {1, b}, {2, c}})
            hull[i] = pair{std::min(hull[i].first, v), std::max(hull[i].second, v)};
    println(cerr, " expecting {}", hull);

    Problem p;
    auto x = p.create_integer_variable(Integer(x_range.first), Integer(x_range.second), "x");
    auto y = p.create_integer_variable(Integer(y_range.first), Integer(y_range.second), "y");
    auto q = create_integer_variable_or_constant_with_view(p, q_range, q_wrap, "q");

    if (hole == "before")
        p.post(NotEquals{q, 0_c});
    p.post(Divide{x, y, q}.with_consistency(consistency::BC{}));
    if (hole == "after")
        p.post(NotEquals{q, 0_c});
    else if (hole == "chain") {
        auto z1 = p.create_integer_variable(0_i, 3_i, "z1");
        auto z2 = p.create_integer_variable(0_i, 3_i, "z2");
        p.post(NotEquals{q, z1});
        p.post(LessThanEqual{z1, z2});
        p.post(LessThanEqual{z2, 0_c});
    }

    auto proof_name = proofs ? make_optional("divide_modulus_test" + test_proof_suffix) : nullopt;
    vector<pair<int, int>> root;
    solve_with(p, SolveCallbacks{.trace = [&](const CurrentState & s) -> bool {
        for (const IntegerVariableID & v : vector<IntegerVariableID>{x, y, q})
            root.emplace_back(s.lower_bound(v).raw_value, s.upper_bound(v).raw_value);
        return false;
    }},
        proof_name ? make_optional<ProofOptions>(ProofFileNames{*proof_name}) : nullopt);
    if (proof_name)
        verify_proof_and_clean_up(*proof_name);

    if (root != hull) {
        println(cerr, "root bounds are {}", root);
        throw UnexpectedException{"root bounds are not the hull"};
    }
}

// Then under search: the result's bounds are checked at every node, on
// fixtures where the decomposition does reach them. That needs a constant
// divisor: a variable one's own bounds need not be exact (x in [-9, -7], y in
// [1, 3] and q in [-6, -3] leave y = 1 unpruned, and with it q = -6), and a
// dividend whose sign is open needs a case split on it that the propagator
// does not make (x in [-5, 20], y in [3, 4] leaves q in [-6, 6], not [-1, 6]). A
// dividend whose sign is decided only weakly is what is left, and it is the
// shape the quotient-sign rule used to miss.
auto run_divmod_bc_result_test(bool proofs, bool is_div, pair<int, int> x_range, pair<int, int> y_range, pair<int, int> out_range) -> void
{
    print(cerr, "{} bc result-checked {} {} {}{}", is_div ? "divide" : "modulus", x_range, y_range, out_range, proofs ? " with proofs:" : ":");
    cerr << flush;
    set<tuple<int, int, int>> expected, actual;
    build_expected(expected, [&](int a, int b, int c) { return is_div ? div_ok(a, b, c) : mod_ok(a, b, c); }, x_range, y_range, out_range);
    println(cerr, " expecting {} solutions", expected.size());

    Problem p;
    auto x = p.create_integer_variable(Integer(x_range.first), Integer(x_range.second), "x");
    auto y = create_integer_variable_or_constant(p, y_range, "y");
    auto out = p.create_integer_variable(Integer(out_range.first), Integer(out_range.second), "out");
    post_divmod(p, is_div, x, y, out, consistency::BC{});

    auto proof_name = proofs ? make_optional("divide_modulus_test" + test_proof_suffix) : nullopt;
    solve_for_tests_checking_consistency(
        p, proof_name, expected, actual, tuple{pair{x, CheckConsistency::None}, pair{y, CheckConsistency::None}, pair{out, CheckConsistency::BC}});
    check_results(proof_name, expected, actual);
}

// Divisor and result both constants: only the dividend is a variable.
auto run_divmod_two_constant_test(bool proofs, bool is_div, const DivideConsistency & level, int y_const, int out_const, pair<int, int> a_range)
    -> void
{
    print(cerr, "{} {} two constants y={} out={} {} {}", is_div ? "divide" : "modulus", level_name(level), y_const, out_const, a_range,
        proofs ? " with proofs:" : ":");
    cerr << flush;

    Problem p;
    auto a = p.create_integer_variable(Integer(a_range.first), Integer(a_range.second), "a");

    auto op_ok = [&](int av) { return is_div ? div_ok(av, y_const, out_const) : mod_ok(av, y_const, out_const); };

    set<tuple<int>> expected, actual;
    build_expected(expected, op_ok, a_range);
    println(cerr, " expecting {} solutions", expected.size());

    post_divmod(p, is_div, a, constant_variable(Integer{y_const}), constant_variable(Integer{out_const}), level);

    auto proof_name = proofs ? make_optional("divide_modulus_test" + test_proof_suffix) : nullopt;
    solve_for_tests(p, proof_name, actual, tuple{a});
    check_results(proof_name, expected, actual);
}

// One slot is a constant: divisor (including zero and negative), dividend, or
// result.
auto run_divmod_constant_test(bool proofs, bool is_div, const DivideConsistency & level, const string & which, int constant, pair<int, int> a_range,
    pair<int, int> b_range) -> void
{
    print(cerr, "{} {} constant {} c={} {} {} {}", is_div ? "divide" : "modulus", level_name(level), which, constant, a_range, b_range,
        proofs ? " with proofs:" : ":");
    cerr << flush;

    Problem p;
    auto a = p.create_integer_variable(Integer(a_range.first), Integer(a_range.second), "a");
    auto b = p.create_integer_variable(Integer(b_range.first), Integer(b_range.second), "b");
    auto c = constant_variable(Integer{constant});

    auto op_ok = [&](int av, int bv, int cv) { return is_div ? div_ok(av, bv, cv) : mod_ok(av, bv, cv); };

    set<tuple<int, int>> expected, actual;
    if (which == "y") {
        build_expected(expected, [&](int av, int bv) { return op_ok(av, constant, bv); }, a_range, b_range);
        post_divmod(p, is_div, a, c, b, level);
    }
    else if (which == "x") {
        build_expected(expected, [&](int av, int bv) { return op_ok(constant, av, bv); }, a_range, b_range);
        post_divmod(p, is_div, c, a, b, level);
    }
    else if (which == "out") {
        build_expected(expected, [&](int av, int bv) { return op_ok(av, bv, constant); }, a_range, b_range);
        post_divmod(p, is_div, a, b, c, level);
    }
    else
        throw UnexpectedException{"unknown constant slot"};

    println(cerr, " expecting {} solutions", expected.size());

    auto proof_name = proofs ? make_optional("divide_modulus_test" + test_proof_suffix) : nullopt;
    solve_for_tests(p, proof_name, actual, tuple{a, b});
    check_results(proof_name, expected, actual);
}

auto main(int argc, char * argv[]) -> int
{
    establish_and_announce_seed(argc, argv);

    // The view-wrap sweep: wrap each position per the config and run a
    // focused deterministic subset, proof files suffixed per config.
    auto view_cfg = parse_view_wrap_config_from_argv(argc, argv);
    constexpr int n_positions = 3;
    if (view_cfg.single_position && (*view_cfg.single_position < 0 || *view_cfg.single_position >= n_positions)) {
        println(cerr, "divide/modulus view sweep: position {} out of range for n_positions = {}; skipping", *view_cfg.single_position, n_positions);
        return EXIT_SUCCESS;
    }
    if (! view_wrap_config_is_effectively_bare(view_cfg, n_positions)) {
        test_proof_suffix = "_" + view_wrap_config_label(view_cfg);
        auto wraps = wraps_for_positions(view_cfg, n_positions);
        for (bool proofs : {false, true}) {
            if (proofs && ! can_run_veripb())
                break;
            for (bool is_div : {true, false})
                for (const auto & level : vector<DivideConsistency>{consistency::Auto{}, consistency::BC{}, consistency::Tabulated{}}) {
                    bool is_bc = holds_alternative<consistency::BC>(level);
                    bool force_gac = holds_alternative<consistency::Tabulated>(level);
                    // Inside Auto's budget under every wrap (3 * 2 * 4 = 24 for divide, and 24 for
                    // modulus too, against default_tabulation_threshold() = 100), so Auto tabulates
                    // and GAC is checked at every level but BC. Modulus's third factor is the aux
                    // |q| domain, which for max|x| = 2 is [0, 3] -- not the [0, 7] that the two
                    // larger cases below get.
                    run_divmod_test(proofs, is_div, level, ! is_bc, {0, 2}, {1, 2}, {-1, 2}, wraps);
                    // Over Auto's budget (486 and 108 for divide, 432 and 144 for modulus), where Auto
                    // is documented to fall back on the decomposition: soundness and completeness at
                    // every level, GAC only where it is promised.
                    run_divmod_test(proofs, is_div, level, force_gac, {-4, 4}, {-2, 3}, {-4, 4}, wraps);
                    run_divmod_test(proofs, is_div, level, force_gac, {0, 5}, {1, 3}, {0, 5}, wraps);
                }
        }
        return EXIT_SUCCESS;
    }

    vector<DivideConsistency> levels{consistency::Auto{}, consistency::BC{}, consistency::Tabulated{}};

    // Random instances for the forced-BC variant: soundness and completeness
    // against a full enumeration, no per-node claim (the decomposition is
    // weaker than bounds consistency on the division itself). The first
    // generator's divisor range spans zero, exercising the relational
    // divisor != 0 handling; the second keeps it strictly positive.
    mt19937 rand(*get_seed());
    vector<tuple<pair<int, int>, pair<int, int>, pair<int, int>>> random_bc_data;
    for (int x = 0; x < 4; ++x) {
        generate_random_data(rand, random_bc_data, random_bounds(-12, 12, 3, 10), random_bounds(-5, 5, 2, 8), random_bounds(-12, 12, 3, 10));
        generate_random_data(rand, random_bc_data, random_bounds(0, 30, 5, 20), random_bounds(1, 8, 1, 5), random_bounds(-5, 30, 5, 15));
    }

    for (bool proofs : {false, true}) {
        if (proofs && ! can_run_veripb())
            continue;

        for (bool is_div : {true, false}) {
            for (const auto & level : levels) {
                bool force_gac = holds_alternative<consistency::Tabulated>(level);
                bool is_bc = holds_alternative<consistency::BC>(level);

                // Small enough that Auto tabulates (for Modulus the enumeration
                // tree includes the auxiliary quotient magnitude; Divide's
                // enumerates only x, y and q).
                run_divmod_test(proofs, is_div, level, ! is_bc, {0, 2}, {1, 2}, {-1, 2});
                run_divmod_test(proofs, is_div, level, ! is_bc, {-2, 0}, {1, 2}, {-2, 0});

                // Divisor domain spanning zero: only +-1 can support anything,
                // and zero is pruned relationally.
                run_divmod_test(proofs, is_div, level, ! is_bc, {0, 1}, {-1, 1}, {-2, 2});

                // Views on each slot.
                run_divmod_test(proofs, is_div, level, ! is_bc, {0, 2}, {0, 1}, {-1, 2}, {view_offset(-1), view_offset(1), view_neg_offset(1)});

                // Negative divisors, mixed signs: GAC-checked only when
                // forced, since the tree is over the Auto threshold.
                run_divmod_test(proofs, is_div, level, force_gac, {-3, 3}, {-2, 2}, {-3, 3});

                // Strictly negative dividend (x < 0): Divide's cake path works in
                // magnitude space (|q| * |y| = w) and pins sign(q) off the sign
                // clauses. The BC level exercises the pure propagation proof (no
                // tabulation to mask it); the zero-spanning divisor flips sign(q).
                // GAC-checked only when forced (the tree is over the Auto threshold).
                run_divmod_test(proofs, is_div, level, force_gac, {-8, -1}, {1, 3}, {-8, 0});
                run_divmod_test(proofs, is_div, level, force_gac, {-8, -1}, {-3, -1}, {0, 8});
                run_divmod_test(proofs, is_div, level, force_gac, {-6, -1}, {-3, 3}, {-6, 6});

                // Dividend spanning zero (xlo < 0 < xhi): both the x >= 0 and x < 0
                // remainder rows are live, gated on sign(x). No remainder is
                // materialised (the rem rows range x minus the grid sum directly), so the
                // tabulation enumerates only x, y, q; BC exercises the propagation proof.
                run_divmod_test(proofs, is_div, level, force_gac, {-6, 6}, {1, 3}, {-6, 6});
                run_divmod_test(proofs, is_div, level, force_gac, {-5, 5}, {-3, 3}, {-5, 5});

                // Aliased shapes.
                run_divmod_alias_test(proofs, is_div, level, ! is_bc, "xxy", {-2, 2}, {-1, 2});
                run_divmod_alias_test(proofs, is_div, level, force_gac, "xyx", {-2, 2}, {-2, 2});
                run_divmod_alias_test(proofs, is_div, level, force_gac, "yxx", {-2, 2}, {-2, 2});

                // Constants in each slot, both signs, including the relational
                // divide-by-constant-zero case (no solutions, not an error) and
                // a constant zero result (a zero-width quotient magnitude for
                // Divide, a zero remainder for Modulus).
                run_divmod_constant_test(proofs, is_div, level, "y", 3, {-7, 7}, {-3, 3});
                run_divmod_constant_test(proofs, is_div, level, "y", -2, {-5, 5}, {-3, 3});
                run_divmod_constant_test(proofs, is_div, level, "y", 0, {-2, 2}, {-2, 2});
                run_divmod_constant_test(proofs, is_div, level, "x", 7, {-3, 3}, {-7, 7});
                run_divmod_constant_test(proofs, is_div, level, "x", -7, {-3, 3}, {-7, 7});
                run_divmod_constant_test(proofs, is_div, level, "out", 2, {-8, 8}, {-3, 3});
                run_divmod_constant_test(proofs, is_div, level, "out", -2, {-8, 8}, {-3, 3});
                run_divmod_constant_test(proofs, is_div, level, "out", 0, {-5, 5}, {-3, 3});

                // Divisor and result both constants, both signs.
                run_divmod_two_constant_test(proofs, is_div, level, 3, 2, {-7, 7});
                run_divmod_two_constant_test(proofs, is_div, level, -3, -2, {-7, 7});
            }

            // Random instances, forced BC.
            for (const auto & [r1, r2, r3] : random_bc_data)
                run_divmod_test(proofs, is_div, consistency::BC{}, false, r1, r2, r3);

            // Sign-open or weakly signed operands (issue #1065): the root
            // reaches the hull, and with a weakly signed dividend and a
            // constant divisor the result stays bounds consistent at every
            // node.
            run_divmod_root_hull_test(proofs, is_div, {0, 20}, {3, 4}, {-1, 50});
            run_divmod_root_hull_test(proofs, is_div, {-20, 20}, {3, 4}, {-50, 50});
            run_divmod_root_hull_test(proofs, is_div, {-20, 0}, {3, 4}, {-50, 50});
            run_divmod_root_hull_test(proofs, is_div, {0, 20}, {-4, -3}, {-50, 50});
            run_divmod_root_hull_test(proofs, is_div, {-20, 0}, {-4, -3}, {-50, 50});
            run_divmod_root_hull_test(proofs, is_div, {0, 20}, {-4, 4}, {-50, 50});
            run_divmod_root_hull_test(proofs, is_div, {0, 20}, {-7, 9}, {-50, 50});
            if (is_div)
                run_divmod_root_hull_test(proofs, is_div, {0, 6}, {-10, 10}, {5, 6});
            if (is_div)
                for (const string hole : {"before", "after", "chain"})
                    for (const auto & q_wrap : {view_none(), view_offset(3), view_neg_offset(1)}) {
                        run_divide_quotient_hole_test(proofs, hole, {-2, 20}, {3, 4}, {-5, 5}, q_wrap);
                        run_divide_quotient_hole_test(proofs, hole, {-20, 2}, {3, 4}, {-5, 5}, q_wrap);
                    }
            run_divmod_bc_result_test(proofs, is_div, {0, 20}, {3, 3}, {-20, 20});
            run_divmod_bc_result_test(proofs, is_div, {-20, 0}, {3, 3}, {-20, 20});
            run_divmod_bc_result_test(proofs, is_div, {0, 20}, {-3, -3}, {-20, 20});
            run_divmod_bc_result_test(proofs, is_div, {-20, 0}, {-3, -3}, {-20, 20});

            // Wider domains: Auto falls back on the bounds consistent
            // decomposition; soundness and completeness still checked.
            run_divmod_test(proofs, is_div, consistency::Auto{}, false, {-20, 20}, {-6, 6}, {-20, 20});
            run_divmod_test(proofs, is_div, consistency::Auto{}, false, {0, 50}, {1, 9}, {0, 50});
        }
    }

    return EXIT_SUCCESS;
}
