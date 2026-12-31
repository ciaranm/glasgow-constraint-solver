/* The makespan bound search, against one that tries every candidate (issue
 * #1267). makespan_energy_bound leaves out candidates it can tell are not
 * refuted, and the presolver tests that use it would not notice if it left out
 * one too many: a weaker bound is still a sound one, and its proof verifies.
 */

#include <gcs/constraints/innards/constraints_test_utils.hh>
#include <gcs/constraints/innards/makespan_energy.hh>
#include <gcs/constraints/innards/window_energy.hh>
#include <gcs/problem.hh>

#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <optional>
#include <random>
#include <vector>

using namespace gcs;
using namespace gcs::innards;
using namespace gcs::innards::makespan_energy;
using namespace gcs::test_innards;

using std::cerr;
using std::endl;
using std::max;
using std::min;
using std::mt19937;
using std::nullopt;
using std::optional;
using std::size_t;
using std::uniform_int_distribution;
using std::vector;

namespace
{
    struct Instance
    {
        vector<EnergyTask> tasks;
        Integer capacity = 0_i;
        vector<Integer> prefix;
        Integer lo = 0_i, known = 0_i, search_up_to = 0_i;
    };

    // How many of the time points in [lo, mu) have a row.
    auto slots_before(const Instance & inst, Integer mu) -> Integer
    {
        return inst.prefix.at(static_cast<size_t>((mu - inst.lo).raw_value));
    }

    // The definition: the largest candidate whose tasks need more than it supplies.
    auto by_trying_everything(const Instance & inst) -> optional<Integer>
    {
        optional<Integer> result;
        auto last = inst.lo + Integer(static_cast<long long>(inst.prefix.size()) - 1);
        for (auto mu = max(inst.lo, inst.known); mu <= min(inst.search_up_to, last); ++mu) {
            auto energy = 0_i;
            for (const auto & t : inst.tasks)
                energy += t.height *
                    window_energy::window_energy_bound(t.length, t.t_lo, static_cast<size_t>((t.t_hi - t.t_lo + 1_i).raw_value), inst.lo, mu,
                        {t.start_lb, t.link ? min(t.start_ub, mu - t.link->bound) : t.start_ub});
            if (energy > inst.capacity * slots_before(inst, mu))
                result = mu;
        }
        return result;
    }

    auto random_instance(mt19937 & rand, SimpleIntegerVariableID start) -> Instance
    {
        auto pick = [&](long long l, long long u) { return Integer{uniform_int_distribution<long long>{l, u}(rand)}; };

        Instance result;
        result.capacity = pick(1, 4);
        auto horizon = pick(5, 60);

        // Each task's window is its declared one, and its start may since have
        // been tightened. Some windows are short, so that there can be time
        // points between them with no row at all, and some belong to a task
        // that is not counted.
        vector<std::pair<Integer, Integer>> windows;
        for (auto n = pick(1, 6); n > 0_i; --n) {
            auto length = pick(0, 8);
            auto lb = pick(-5, horizon.raw_value), ub = min(lb + (pick(0, 2) == 0_i ? horizon : pick(0, 6)), horizon);
            auto t_hi = ub + max(length, 1_i) - 1_i;
            windows.emplace_back(lb, t_hi);
            if (pick(0, 5) == 0_i)
                continue;
            auto start_lb = min(lb + pick(0, 3), ub), start_ub = max(start_lb, ub - pick(0, 3));
            result.tasks.push_back(EnergyTask{.start = start,
                .length = length,
                .height = pick(0, 4),
                .t_lo = lb,
                .t_hi = t_hi,
                .start_lb = start_lb,
                .start_ub = start_ub,
                .link = pick(0, 3) == 0_i ? nullopt : optional{MakespanLink{max(0_i, length + pick(-2, 2)), nullopt}}});
        }

        result.lo = std::ranges::min(windows).first;
        auto end = result.lo;
        for (const auto & [_, t_hi] : windows)
            end = max(end, t_hi + 1_i);
        result.prefix.push_back(0_i);
        for (auto t = result.lo; t < end; ++t)
            result.prefix.push_back(
                result.prefix.back() + (std::ranges::any_of(windows, [&](const auto & w) { return w.first <= t && t <= w.second; }) ? 1_i : 0_i));

        result.known = pick(result.lo.raw_value - 3, result.lo.raw_value + 15);
        result.search_up_to = pick(0, 2) == 0_i ? pick(result.lo.raw_value - 1, end.raw_value) : end + 5_i;
        return result;
    }
}

auto main(int argc, char * argv[]) -> int
{
    establish_and_announce_seed(argc, argv);
    mt19937 rand(*get_seed());

    Problem p;
    auto start = p.create_integer_variable(0_i, 1_i);

    // How many instances have a bound, and how many have one that is not refuted
    // all the way up to it, which stopping at the first failure would miss.
    int bounded = 0, with_a_gap = 0;
    const int instances = 20000;
    for (int i = 0; i < instances; ++i) {
        auto inst = random_instance(rand, start);
        auto expected = by_trying_everything(inst);
        auto actual = makespan_energy_bound(inst.tasks, inst.capacity, inst.prefix, inst.lo, inst.known, inst.search_up_to);

        if (expected.has_value() != actual.has_value() ||
            (actual && (actual->hi != *expected || actual->bound != *expected + 1_i || actual->lo != inst.lo))) {
            cerr << "instance " << i << ": expected " << (expected ? expected->raw_value : -999) << ", got " << (actual ? actual->hi.raw_value : -999)
                 << endl;
            return EXIT_FAILURE;
        }

        if (actual) {
            ++bounded;
            auto shorter = inst;
            shorter.search_up_to = actual->hi - 1_i;
            auto next = by_trying_everything(shorter);
            if (actual->hi > max(inst.lo, inst.known) && next != optional{actual->hi - 1_i})
                ++with_a_gap;
        }
    }

    cerr << instances << " instances, " << bounded << " with a bound, " << with_a_gap << " with a candidate just below it that is not refuted"
         << endl;
    if (bounded < instances / 20 || bounded > instances - instances / 20 || with_a_gap < instances / 200) {
        cerr << "the random instances have stopped covering the cases that matter" << endl;
        return EXIT_FAILURE;
    }

    return EXIT_SUCCESS;
}
