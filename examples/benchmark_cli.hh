#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_EXAMPLES_BENCHMARK_CLI_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_EXAMPLES_BENCHMARK_CLI_HH

// Shared helpers for the benchmark / example command-line programs: a dom-wdeg
// weighting-scheme name parser (for a `--branch` flag) and a graceful
// `--timeout` / `--node-limit` wrapper around solve_with. Header-only; included by the benchmark
// binaries, not part of the library API.

#include <gcs/problem.hh>
#include <gcs/search_heuristics.hh>
#include <gcs/solve.hh>
#include <gcs/stats.hh>
#include <gcs/variable_weighting.hh>

#include <atomic>
#include <chrono>
#include <optional>
#include <string>
#include <thread>
#include <utility>

namespace gcs::bench
{
    // Map a dom-wdeg variant string to a weighting scheme, matching the langford
    // example's spelling (used by the `--branch dom-wdeg[:VARIANT]` flag).
    [[nodiscard]] inline auto scheme_from_string(const std::string & name) -> std::optional<WeightingScheme>
    {
        using enum WeightingScheme;
        if (name == "classic")
            return Classic;
        if (name == "ia")
            return InitialArity;
        if (name == "ca")
            return CurrentArity;
        if (name == "id")
            return InitialDomain;
        if (name == "cd")
            return CurrentDomain;
        if (name == "ca.cd" || name == "cacd")
            return CurrentArityCurrentDomain;
        if (name == "chs")
            return ConflictHistorySearch;
        return std::nullopt;
    }

    // What solve_with_limits reports besides the solver's own Stats.
    struct LimitedSolveCounts
    {
        // Branches the search took: every guess it recursed on, including those
        // that failed straight away. This is what a node limit counts. Without
        // restarts it is one less than Stats::recursions, which also counts the
        // root.
        unsigned long long branches = 0;
        // Whether the node limit (rather than the end of search, a timeout or
        // a solution callback) is what stopped the search.
        bool node_limit_reached = false;
    };

    // The guesses of `inner`, counted. Once node_limit have been handed out, the
    // next one sets the abort flag before it is yielded: search looks at the
    // flag before it recurses on a guess, so that guess is never explored. A
    // free function rather than a coroutine lambda, whose captures would die
    // with the closure; everything referred to outlives the search node.
    [[nodiscard]] inline auto counted_branches(const BranchCallback & inner, const CurrentState & state, const innards::Propagators & propagators,
        unsigned long long node_limit, LimitedSolveCounts & counts, std::atomic<bool> & abort_flag) -> std::generator<IntegerVariableCondition>
    {
        for (auto guess : inner(state, propagators)) {
            if (node_limit != 0 && counts.branches >= node_limit) {
                counts.node_limit_reached = true;
                abort_flag.store(true);
            }
            else
                ++counts.branches;
            co_yield guess;
        }
    }

    // Run solve_with, setting `abort_flag` after `timeout_seconds` (<= 0 means no
    // time limit). Uses a plain std::thread + atomic stop flag rather than
    // std::jthread / std::stop_token, so it builds on older libc++ (macOS) too.
    [[nodiscard]] inline auto solve_with_abort_timer(double timeout_seconds, Problem & problem, SolveCallbacks callbacks,
        const std::optional<ProofOptions> & proof, std::atomic<bool> & abort_flag) -> Stats
    {
        if (timeout_seconds <= 0.0)
            return solve_with(problem, std::move(callbacks), proof, &abort_flag);

        std::atomic<bool> solve_finished{false};
        std::thread timer([&abort_flag, &solve_finished, timeout_seconds] {
            const auto deadline = std::chrono::steady_clock::now() + std::chrono::duration<double>(timeout_seconds);
            while (! solve_finished.load() && std::chrono::steady_clock::now() < deadline)
                std::this_thread::sleep_for(std::chrono::milliseconds(20));
            if (! solve_finished.load())
                abort_flag.store(true);
        });

        auto stats = solve_with(problem, std::move(callbacks), proof, &abort_flag);
        solve_finished.store(true);
        timer.join();
        return stats;
    }

    // Run solve_with, stopping gracefully after `timeout_seconds` (<= 0 means no
    // time limit) or once search has taken `node_limit` branches (0 means no node
    // limit), so that a capped run still returns the statistics it had reached
    // and, with proof logging, still writes a proof that concludes with the
    // bounds it had established.
    //
    // A timeout is asynchronous: a background timer sets the solver's abort
    // flag, which search notices wherever it next looks, so how far a timed-out
    // search got depends on the machine and its load. A node limit is not: the
    // flag is set from the branching callback, on the search's own thread, so a
    // node-limited solve explores exactly the same tree every time, and with or
    // without proof logging. That is what makes it the budget to use when two
    // runs must be compared.
    //
    // It is every branch that counts, not just every node that survives
    // propagation. A trace callback sees only the latter, and between two of
    // those a search can refute any number of siblings, so a limit on them does
    // not bound the work: a run given the count another reached when it timed
    // out could go on for many times as long.
    //
    // The counting is installed whether or not a node limit is given, so that
    // every run pays the same for it and reports its branches.
    [[nodiscard]] inline auto solve_with_limits(double timeout_seconds, unsigned long long node_limit, Problem & problem, SolveCallbacks callbacks,
        const std::optional<ProofOptions> & proof = std::nullopt, LimitedSolveCounts * counts = nullptr) -> Stats
    {
        LimitedSolveCounts local_counts;
        auto & c = counts ? *counts : local_counts;
        c = LimitedSolveCounts{};
        std::atomic<bool> abort_flag{false};

        auto heuristic = callbacks.branch ? std::move(callbacks.branch) //
                                          : branch_with(variable_order::dom_then_deg(problem), value_order::smallest_first());
        callbacks.branch = [&c, &abort_flag, node_limit, heuristic = std::move(heuristic)](
                               const Problem & p, innards::State & s, innards::Propagators & props) -> BranchCallback {
            return [&c, &abort_flag, node_limit, inner = heuristic(p, s, props)](const CurrentState & state,
                       const innards::Propagators & propagators) { return counted_branches(inner, state, propagators, node_limit, c, abort_flag); };
        };

        return solve_with_abort_timer(timeout_seconds, problem, std::move(callbacks), proof, abort_flag);
    }

    // solve_with, stopping gracefully after `timeout_seconds` (<= 0 means no time
    // limit), and counting nothing.
    [[nodiscard]] inline auto solve_with_timeout(
        double timeout_seconds, Problem & problem, SolveCallbacks callbacks, const std::optional<ProofOptions> & proof = std::nullopt) -> Stats
    {
        if (timeout_seconds <= 0.0)
            return solve_with(problem, std::move(callbacks), proof);

        std::atomic<bool> abort_flag{false};
        return solve_with_abort_timer(timeout_seconds, problem, std::move(callbacks), proof, abort_flag);
    }
}

#endif
