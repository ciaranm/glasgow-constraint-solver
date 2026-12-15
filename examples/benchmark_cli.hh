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
        // Search nodes at which the solver went on to branch: the nodes a
        // node limit counts. A solve that a node limit stopped branched at
        // exactly node_limit of them.
        unsigned long long branch_nodes = 0;
        // Whether the node limit (rather than the end of search, a timeout or
        // a solution callback) is what stopped the search.
        bool node_limit_reached = false;
    };

    // Run solve_with, stopping gracefully after `timeout_seconds` (<= 0 means no
    // time limit) or once search has branched at `node_limit` nodes (0 means no
    // node limit), so that a capped run still returns the statistics it had
    // reached and, with proof logging, still writes a proof that concludes with
    // the bounds it had established.
    //
    // A timeout is asynchronous: a background timer sets the solver's abort
    // flag, which search notices wherever it next looks, so how far a timed-out
    // search got depends on the machine and its load. A node limit is not: it is
    // enforced from the trace callback, which search calls after propagating at
    // a node and before branching there, so a node-limited solve explores
    // exactly the same tree every time, and with or without proof logging. That
    // is what makes it the budget to use when two runs must be compared.
    //
    // The counting trace callback is installed whether or not a node limit is
    // given, so that every run pays the same for it and reports branch_nodes;
    // any trace callback the caller passed in is still called first. Uses a
    // plain std::thread + atomic stop flag rather than std::jthread /
    // std::stop_token, so it builds on older libc++ (macOS) too.
    [[nodiscard]] inline auto solve_with_limits(double timeout_seconds, unsigned long long node_limit, Problem & problem, SolveCallbacks callbacks,
        const std::optional<ProofOptions> & proof = std::nullopt, LimitedSolveCounts * counts = nullptr) -> Stats
    {
        LimitedSolveCounts local_counts;
        auto & c = counts ? *counts : local_counts;
        c = LimitedSolveCounts{};

        callbacks.trace = [&c, node_limit, inner = std::move(callbacks.trace)](const CurrentState & s) -> bool {
            if (inner && ! inner(s))
                return false;
            if (node_limit != 0 && c.branch_nodes >= node_limit) {
                c.node_limit_reached = true;
                return false;
            }
            ++c.branch_nodes;
            return true;
        };

        if (timeout_seconds <= 0.0)
            return solve_with(problem, std::move(callbacks), proof);

        std::atomic<bool> abort_flag{false};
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

    // solve_with_limits with a time limit only.
    [[nodiscard]] inline auto solve_with_timeout(
        double timeout_seconds, Problem & problem, SolveCallbacks callbacks, const std::optional<ProofOptions> & proof = std::nullopt) -> Stats
    {
        return solve_with_limits(timeout_seconds, 0, problem, std::move(callbacks), proof);
    }
}

#endif
