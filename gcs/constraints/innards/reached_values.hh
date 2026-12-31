#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_REACHED_VALUES_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_REACHED_VALUES_HH

#include <gcs/integer.hh>
#include <gcs/interval_set.hh>

#include <algorithm>
#include <utility>
#include <vector>

namespace gcs::innards
{
    /**
     * \brief What a variable is left with when it must take one of a given list
     * of values: the bounds that list gives, and the runs of its domain strictly
     * between them that no value in the list reaches.
     *
     * \sa values_left_by_reaching()
     * \ingroup Innards
     */
    struct ReachedValues
    {
        Integer lowest, highest;
        std::vector<std::pair<Integer, Integer>> unreached;

        /**
         * \brief Whether some unreached run holds more than one value.
         *
         * Ruling out one value fixes the variable's bits, and so conflicts by
         * unit propagation with a bound stated over them. Ruling out a longer
         * run fixes only its order atoms, so a proof needs each bound it relies
         * upon as an order atom too.
         */
        [[nodiscard]] auto has_run_longer_than_one() const -> bool
        {
            return std::ranges::any_of(unreached, [](const auto & run) { return run.first != run.second; });
        }
    };

    /**
     * \brief Work out what `domain` is left with when only the values in
     * `reached`, which must not be empty but need not be sorted or distinct, can
     * be taken.
     *
     * The unreached runs are closed intervals, in ascending order, and hold only
     * values that are in the domain. Parts of the domain outside the new bounds
     * are not among them. The cost depends upon the number of values reached and
     * the number of intervals in the domain, and not upon the domain's width.
     *
     * \ingroup Innards
     */
    [[nodiscard]] inline auto values_left_by_reaching(const IntervalSet<Integer> & domain, std::vector<Integer> reached) -> ReachedValues
    {
        std::ranges::sort(reached);
        reached.erase(std::unique(reached.begin(), reached.end()), reached.end());
        ReachedValues result{reached.front(), reached.back(), {}};

        IntervalSet<Integer> reached_set;
        for (const auto & v : reached)
            reached_set.insert_at_end(v);

        for (const auto & [lo, hi] : domain.each_interval_minus(reached_set))
            if (lo > result.lowest && hi < result.highest)
                result.unreached.emplace_back(lo, hi);

        return result;
    }
}

#endif
