#include <gcs/constraints/nogoods/nogoods.hh>
#include <gcs/exception.hh>
#include <gcs/innards/conflict_observer.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_error.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/proofs/scp_writer.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/state.hh>
#include <gcs/proof.hh>
#include <gcs/search_heuristics.hh>
#include <gcs/solve.hh>

#include <util/enumerate.hh>

#include <cstdlib>
#include <limits>
#include <string>
#include <variant>

using namespace gcs;
using namespace gcs::innards;

using std::atomic;
using std::make_shared;
using std::max;
using std::nullopt;
using std::numeric_limits;
using std::optional;
using std::pair;
using std::shared_ptr;
using std::vector;
using std::chrono::duration_cast;
using std::chrono::microseconds;
using std::chrono::steady_clock;

namespace
{
    /**
     * How a (sub)tree exploration finished, so the caller knows how to unwind.
     * Complete: the subtree was fully explored; carry on with siblings/parent.
     * Stop: stop the whole search (abort flag, or a callback returned false) ---
     * the proof is abandoned, so we return immediately without balancing levels.
     * RestartCutoffHit: the restart cutoff was reached, so abandon this pass; unlike
     * Stop it must unwind through the normal backtrack/forget logging so
     * the proof stays balanced for the restart that follows.
     */
    enum class SearchResult
    {
        Complete,
        Stop,
        RestartCutoffHit
    };

    /**
     * The restart budget shared by the frames: how many conflicts
     * (dead-end nodes) the current run has seen, and the cutoff at which it
     * should abandon the tree and restart. When restarts are disabled the cutoff
     * is "infinite", so the check never fires and search is a single pass.
     */
    struct RestartState
    {
        unsigned long long conflicts_since_restart;
        unsigned long long cutoff;
        bool enabled;
    };

    struct Branches
    {
        std::generator<IntegerVariableCondition> generator;
        decltype(generator.begin()) iter;

        explicit Branches(std::generator<IntegerVariableCondition> g) : generator(move(g)), iter(generator.begin())
        {
        }
    };

    struct SearchFrame
    {
        // The root has no epoch to undo. Each other frame restores its parent's
        // state and reduced prefix when it is popped.
        optional<Timestamp> epoch;
        std::size_t prefix_size;
        bool contains_solution = false;
        optional<Branches> branches = nullopt;
        vector<IntegerVariableCondition> refuted_siblings = {};
    };

    auto propagate_search_node(Problem & problem, Propagators & propagators, State & state, const optional<Literal> & this_branch_guess,
        const optional<Integer> & objective_value, ProofLogger * logger, atomic<bool> * optional_abort_flag) -> bool
    {
        bool objective_failure = false;
        Literals guesses;
        if (this_branch_guess)
            guesses.push_back(*this_branch_guess);
        if (auto objective = problem.optional_objective(); objective && objective_value) {
            auto objective_bound = objective->direction == ObjectiveDirection::Minimise ? objective->variable < *objective_value
                                                                                        : objective->variable >= *objective_value + 1_i;
            switch (state.infer(objective_bound)) {
            case Inference::Contradiction: objective_failure = true; break;
            case Inference::NoChange: break;
            // The branch-and-bound bound tightened the objective variable, so seed the queue with
            // its propagators too. Without this only this_branch_guess seeds the queue, and a
            // propagator that would react to the new objective bound is not re-run here (issue #418).
            //
            // Not at the root of a pass, where there is no guess: leaving guesses empty there runs
            // every propagator, which covers the objective's, and which the learned-nogood store
            // needs, because it arms the nogoods of earlier passes only then (issue #1390).
            case Inference::BoundsChanged:
            case Inference::InteriorValuesChanged:
            case Inference::Instantiated:
                if (this_branch_guess)
                    guesses.push_back(objective_bound);
                break;
            }
        }

        return ! objective_failure && propagators.propagate(guesses, state, logger, optional_abort_flag);
    }

    auto finish_search_node(unsigned long long depth, const SearchFrame & frame, SearchResult result, Problem & problem, State & state,
        ProofLogger * logger, NogoodStore * learned_nogoods, const vector<IntegerVariableCondition> & reduced_prefix) -> void
    {
        // Whether the clause refuting this subtree has to go into VeriPB's core
        // set. It does exactly when the level we are about to forget can hold a
        // core constraint of its own, and there are only two things that put one
        // there: a `solx` blocking clause, recorded by a solution leaf at the
        // level it was found at, and the backtrack clause of a child that
        // needed to be in core for the same reason. Both happen if and only if a
        // solution was found somewhere under here, which is what
        // frame.contains_solution says. An optimisation problem logs
        // `soli` rather than `solx` and deletes its superseded bounds by hand,
        // so nothing core ever lands at a search level and no clause here needs
        // promoting.
        auto backtrack_clause_set = (frame.contains_solution && ! problem.optional_objective()) ? ClauseSet::Core : ClauseSet::Derived;

        // Restart-nogood learning: each sibling refuted at this frame before the
        // cutoff yields a reduced nld-nogood --- the positive decisions on the path
        // to here (reduced_prefix) plus that refuted decision. The clause drops the
        // negative (refutation-flip) path decisions but is still RUP: this is logged
        // during the deep-first unwind, when the ancestor frames' backtrack lemmas
        // (which force exactly those dropped negatives) are still live below Top, so
        // RUP re-derives them. We derive it at Top so it survives the forget below
        // and the whole restart, and feed it to the store for the next pass.
        if (learned_nogoods && result == SearchResult::RestartCutoffHit && ! frame.refuted_siblings.empty()) {
            for (const auto & sibling : frame.refuted_siblings) {
                // The proof line goes out for every refuted sibling, whatever
                // shape its decision has. On this path the frame is about to
                // throw away the level below it without deriving a backtrack
                // clause of its own, so when that level holds a core constraint
                // --- a `solx` blocking clause, or a child's promoted backtrack
                // clause --- this nogood is the only thing left that implies it,
                // and skipping one would leave a deletion with nothing to check
                // it against. It does imply it: dropping the refutation-flip
                // decisions makes the nogood a subset of that sibling's
                // backtrack clause.
                if (logger) {
                    vector<Literal> decisions;
                    decisions.reserve(reduced_prefix.size() + 1);
                    for (const auto & cond : reduced_prefix)
                        decisions.push_back(cond);
                    decisions.push_back(sibling);
                    logger->emit_learned_nogood(decisions, backtrack_clause_set);
                }

                Nogood nogood = reduced_prefix;
                nogood.push_back(sibling);
                learned_nogoods->add(move(nogood));
            }
        }

        if (logger) {
            logger->enter_proof_level(depth);
            if (result == SearchResult::RestartCutoffHit) {
                // We must NOT delete the root node's own guess-independent
                // propagation (proof level 1): the next pass starts from the same
                // root fixpoint, so propagate() re-emits nothing there, and that
                // reasoning has to survive for the next pass's backtracks to remain
                // RUP. So at the root (depth 0) we keep level 1; deeper
                // guess-dependent levels are re-derived next pass.
                if (depth > 0)
                    logger->forget_proof_level(depth + 1);
            }
            else {
                // A normal backtrack: the subtree under these guesses was refuted,
                // so we may assert the negation of the guess set (RUP from the
                // refutation that the forget below then discards).
                vector<Literal> guesses;
                for (const auto & g : state.guesses())
                    guesses.push_back(g);
                logger->backtrack(guesses, backtrack_clause_set);
                logger->forget_proof_level(depth + 1);
            }
        }
    }

    auto solve_with_state(Stats & stats, Problem & problem, Propagators & propagators, State & state, SolveCallbacks & callbacks,
        const BranchCallback & branch_callback, ProofLogger * const logger, bool & this_subtree_contains_solution, Integer & number_of_solutions,
        optional<Integer> & objective_value, RestartState & restart, NogoodStore * const learned_nogoods, atomic<bool> * optional_abort_flag)
        -> SearchResult
    {
        // Branchers are coroutines and retain their CurrentState reference until
        // destroyed. One live view suffices for the whole pass: it always reads
        // state, including after backtracking. Keep it outside the movable frames
        // and alive until every generator has been destroyed.
        auto current_state = state.current();
        vector<SearchFrame> stack;
        vector<IntegerVariableCondition> reduced_prefix;
        stack.push_back(SearchFrame{.epoch = nullopt, .prefix_size = 0, .contains_solution = this_subtree_contains_solution});

        // No result yet means this node has branches to explore. Otherwise it is
        // ready to finish, either normally or as part of a stop/restart unwind.
        auto visit = [&](const optional<Literal> & guess) -> optional<SearchResult> {
            auto depth = stack.size() - 1;
            auto & frame = stack.back();
            stats.max_depth = max<unsigned long long>(stats.max_depth, depth);
            ++stats.recursions;
            if (logger)
                logger->enter_proof_level(depth + 1);

            if (restart.conflicts_since_restart >= restart.cutoff)
                return SearchResult::RestartCutoffHit;

            if (! propagate_search_node(problem, propagators, state, guess, objective_value, logger, optional_abort_flag)) {
                ++restart.conflicts_since_restart;
                return SearchResult::Complete;
            }

            if (optional_abort_flag && optional_abort_flag->load())
                return SearchResult::Stop;

            // The root fixpoint holds under no decision. Its assumptions live at
            // proof level 1, alongside the lines that justify them.
            if (logger && depth == 0)
                logger->assume_current_bounds(state);

            frame.branches.emplace(branch_callback(current_state, propagators));
            if (frame.branches->iter != frame.branches->generator.end()) {
                if (callbacks.trace && ! callbacks.trace(state.current()))
                    return SearchResult::Stop;
                return nullopt;
            }

            if (logger) {
                vector<pair<IntegerVariableID, Integer>> vars_and_values;
                for (const auto & v : problem.all_normal_variables())
                    vars_and_values.emplace_back(v, state(v));
                logger->solution(vars_and_values,
                    problem.optional_objective().transform([&](const Objective & objective) { return pair{objective, state(objective.variable)}; }));
            }

            if (auto objective = problem.optional_objective())
                objective_value = state(objective->variable);

            ++stats.solutions;
            ++number_of_solutions;
            frame.contains_solution = true;
            if (callbacks.solution && ! callbacks.solution(state.current()))
                return SearchResult::Stop;

            // solx excludes this solution, so a fully explored subtree containing
            // solutions can still be refuted and learned on a restart. The
            // learned nogood prevents counting those solutions again next pass.
            return SearchResult::Complete;
        };

        auto result = visit(nullopt);
        while (true) {
            if (! result && optional_abort_flag && optional_abort_flag->load())
                result = SearchResult::Stop;

            auto & frame = stack.back();
            if (! result) {
                auto guess = *frame.branches->iter;
                auto prefix_size = reduced_prefix.size();
                if (learned_nogoods) {
                    // A binary branch's second sibling negates its first. Drop
                    // that refutation flip: the first sibling's recorded nogood
                    // re-derives it next pass. Every other decision is positive.
                    bool negative_flip = frame.refuted_siblings.size() == 1 && guess == ! frame.refuted_siblings.front();
                    if (! negative_flip)
                        reduced_prefix.push_back(guess);
                }

                auto epoch = state.new_epoch();
                state.guess(guess);
                stack.push_back(SearchFrame{.epoch = epoch, .prefix_size = prefix_size});
                result = visit(guess);
            }
            else {
                // As with a recursive return, destroy the brancher before logging
                // this node's completion, then restore the parent's state. Stop
                // abandons the proof; a restart must balance every proof level.
                frame.branches.reset();
                if (*result != SearchResult::Stop)
                    finish_search_node(stack.size() - 1, frame, *result, problem, state, logger, learned_nogoods, reduced_prefix);

                auto contains_solution = frame.contains_solution;
                auto epoch = frame.epoch;
                reduced_prefix.erase(reduced_prefix.begin() + frame.prefix_size, reduced_prefix.end());
                stack.pop_back();
                if (stack.empty()) {
                    this_subtree_contains_solution = contains_solution;
                    return *result;
                }

                auto & parent = stack.back();
                if (contains_solution)
                    parent.contains_solution = true;
                else
                    ++stats.failures;
                state.backtrack(*epoch);

                if (*result == SearchResult::Complete) {
                    // Only a completely explored sibling is available for
                    // restart-nogood learning. Resume its generator only after
                    // backtracking, so it sees the parent's domains again.
                    if (learned_nogoods)
                        parent.refuted_siblings.push_back(*parent.branches->iter);
                    ++parent.branches->iter;
                    if (parent.branches->iter != parent.branches->generator.end())
                        result = nullopt;
                }
            }
        }
    }
}

auto gcs::solve_with(
    Problem & problem, SolveCallbacks callbacks, const optional<ProofOptions> & optional_proof_options, atomic<bool> * optional_abort_flag) -> Stats
{
    Stats stats;

    // Before anything can report: a presolver's decision is said as it is made,
    // and the presolvers run inside this call. Unset does not mean silence
    // here, deliberately --- see SolveCallbacks::stats_report.
    stats.set_report_handler(callbacks.stats_report ? callbacks.stats_report : default_stats_report());

    auto start_time = steady_clock::now();

    optional<Proof> optional_proof;
    if (optional_proof_options) {
        optional_proof.emplace(*optional_proof_options);
    }

    auto state = problem.create_state_for_new_search(optional_proof ? optional_proof->model() : nullptr);

    if (optional_proof) {
        if (auto objective = problem.optional_objective())
            optional_proof->model()->set_objective(*objective);

        optional_proof->model()->preserve(problem.all_normal_variables());

        // Every variable the objective and preserve list mention now exists,
        // so the OPB front matter can go out; the constraint definitions that
        // follow stream straight to the file.
        optional_proof->model()->write_preamble();
    }

    auto propagators = problem.create_propagators(state, stats, optional_proof ? optional_proof->model() : nullptr);

    // With restarts on, search learns nogoods from refuted regions. Install an
    // (initially empty) Nogoods over a store the restart loop grows, subscribed
    // to every variable since a later-learned nogood may mention any. This is
    // engine-owned, not user-posted --- restart nogoods are internal (and, under
    // parallel search, per-thread). Must follow create_propagators (it installs
    // into them) and precede the model finalise below; any model definitions it
    // adds land after the preamble, like every other constraint's.
    shared_ptr<NogoodStore> nogood_store;
    if (callbacks.restarts) {
        nogood_store = make_shared<NogoodStore>();
        // Use refined per-literal watches for the learned-nogood store (issue #335,
        // stage C-2): the propagator wakes only when a learned clause loses a
        // non-entailed literal and visits only the clauses that fired, rather than
        // the coarse wake-on-every-variable-and-scan-the-whole-store path that was
        // the ~13.1M-wasted-propagation cost. Setting GCS_LEARNED_NOGOODS_SCAN picks
        // the legacy scan path, for the scan-vs-refined differential and perf check.
        bool refined_nogoods = (std::getenv("GCS_LEARNED_NOGOODS_SCAN") == nullptr);
        auto nogoods_constraint = nogoods_over_learned_store(nogood_store, problem.all_normal_variables(), refined_nogoods);
        nogoods_constraint.set_constraint_id(NamedConstraint{"learned_nogoods"});
        std::move(nogoods_constraint).install(propagators, state, optional_proof ? optional_proof->model() : nullptr);
    }

    if (optional_proof) {
        optional_proof->model()->finalise();
        optional_proof->model()->names_and_ids_tracker().switch_from_model_to_proof(optional_proof->logger());
        optional_proof->logger()->start_proof(*optional_proof->model());
        optional_proof->model()->names_and_ids_tracker().emit_delayed_proof_steps();

        if (auto & fn = optional_proof_options->proof_file_names.s_expr_file)
            write_scp(*fn, problem, optional_proof->model());
    }

    if (callbacks.after_proof_started)
        callbacks.after_proof_started(state.current());

    auto initialisation_success = propagators.initialise(state, optional_proof ? optional_proof->logger() : nullptr);

    auto presolve_success = initialisation_success;
    if (initialisation_success) {
        for (auto & presolver : problem.each_presolver()) {
            if (! presolver.run(problem, propagators, state, optional_proof ? optional_proof->logger() : nullptr)) {
                presolve_success = false;
                break;
            }

            // Whatever that presolver installed gets initialised before the
            // next one looks at the problem. A presolver can install a
            // constraint, and a constraint can install an initialiser --- that
            // is where one introduces a proof-only variable, for instance ---
            // so without this the constraint would be propagating against
            // definitions that were never written, which shows up as a
            // rejected proof at best. initialise() picks up where it left off,
            // so the first round's initialisers do not run again.
            if (! propagators.initialise(state, optional_proof ? optional_proof->logger() : nullptr)) {
                presolve_success = false;
                break;
            }
        }
    }

    // Now that nothing more will be installed, decide which optional interior
    // prunings anything could observe, and switch the rest to their fallbacks
    // (dev_docs/optional-interior-pruning.md). Not before: a presolver can
    // install a constraint whose propagation is affected by holes nothing else
    // was affected by. Anything that propagated before here, a presolver's
    // probing say, ran with every pruning on, which is only ever stronger. The
    // encoding is unaffected either way, having been written when the
    // constraints were installed.
    if (presolve_success)
        propagators.choose_optional_interior_pruning();

    // The best value the objective could take, as of the root: what a proof
    // that ends without proving optimality can still claim as its bound.
    Integer objective_root_bound_for_proof = 0_i;
    if (auto objective = problem.optional_objective(); optional_proof && objective)
        objective_root_bound_for_proof =
            objective->direction == ObjectiveDirection::Minimise ? state.lower_bound(objective->variable) : state.upper_bound(objective->variable);

    if (initialisation_success && presolve_success) {
        bool child_contains_solution = false;
        Integer number_of_solutions = 0_i;
        optional<Integer> objective_value = nullopt;

        // Run the branching heuristic's per-search setup once, now that
        // propagators (and any presolver-added constraints) are final, so a
        // stateful heuristic sizes and attaches itself correctly; the resulting
        // per-node BranchCallback is reused throughout the search.
        auto branch_heuristic =
            callbacks.branch ? callbacks.branch : branch_with(variable_order::dom_then_deg(problem), value_order::smallest_first());
        auto branch_callback = branch_heuristic(problem, state, propagators);

        // A restart loop around the depth-first search: each pass explores until
        // it has spent its conflict cutoff, then unwinds to the root (proof
        // balanced) and the schedule grows the cutoff for the next pass. Weights
        // and the incumbent objective bound persist across passes, so a later pass
        // searches differently; the growing Luby cutoff eventually exceeds the
        // whole tree, so a final pass completes. Without a schedule the cutoff is
        // infinite and this is a single, exhaustive pass.
        auto restart_schedule = callbacks.restarts;
        RestartState restart{.conflicts_since_restart = 0,
            .cutoff = restart_schedule ? restart_schedule->current_cutoff() : numeric_limits<unsigned long long>::max(),
            .enabled = restart_schedule.has_value()};

        SearchResult search_result;
        do {
            restart.conflicts_since_restart = 0;
            search_result =
                solve_with_state(stats, problem, propagators, state, callbacks, branch_callback, optional_proof ? optional_proof->logger() : nullptr,
                    child_contains_solution, number_of_solutions, objective_value, restart, nogood_store.get(), optional_abort_flag);

            if (search_result == SearchResult::RestartCutoffHit) {
                ++stats.restarts;
                for (auto & observer : propagators.conflict_observers())
                    observer->on_restart();
                restart_schedule->advance();
                restart.cutoff = restart_schedule->current_cutoff();

                // A pass that ends at its cutoff reads the abort flag only if
                // it propagated somewhere first, so check it here too rather
                // than rely on every pass doing so (#1391). The proof is
                // balanced at the root, so stopping here concludes as any
                // other abort does.
                if (optional_abort_flag && optional_abort_flag->load())
                    search_result = SearchResult::Stop;
            }
        } while (search_result == SearchResult::RestartCutoffHit);

        if (search_result == SearchResult::Complete) {
            if (optional_proof) {
                if (auto objective = problem.optional_objective()) {
                    if (objective_value)
                        optional_proof->logger()->conclude_optimality(*objective, *objective_value);
                    else
                        optional_proof->logger()->conclude_unsatisfiable(true);
                }
                else if (child_contains_solution) {
                    optional_proof->logger()->conclude_complete_enumeration(number_of_solutions);
                }
                else
                    optional_proof->logger()->conclude_unsatisfiable(false);
            }

            if (callbacks.completed)
                callbacks.completed();
        }
        else {
            // finished without a full conclusion
            if (optional_proof) {
                if (auto objective = problem.optional_objective()) {
                    if (objective_value)
                        optional_proof->logger()->conclude_bounds(*objective, objective_root_bound_for_proof, *objective_value);
                    else
                        optional_proof->logger()->conclude_none();
                }
                else if (child_contains_solution)
                    optional_proof->logger()->conclude_satisfiable();
                else
                    optional_proof->logger()->conclude_none();
            }
        }
    }
    else {
        if (optional_proof)
            optional_proof->logger()->conclude_unsatisfiable(problem.optional_objective().has_value());
        if (callbacks.completed)
            callbacks.completed();
    }

    if (optional_proof)
        optional_proof->model()->names_and_ids_tracker().finalise();

    stats.solve_time = duration_cast<microseconds>(steady_clock::now() - start_time);
    propagators.fill_in_constraint_stats(stats);
    if (nogood_store)
        stats.learned_nogoods = nogood_store->size();

    // The search is over, so a caller holding the result should not be holding
    // a live callback into it: the notes are all accumulated, and reporting a
    // new one now would be reporting it about nothing.
    stats.set_report_handler(StatsReportCallback{});

    return stats;
}

auto gcs::solve(Problem & problem, SolutionCallback callback, const optional<ProofOptions> & proof_options) -> Stats
{
    return solve_with(problem, SolveCallbacks{.solution = callback}, proof_options);
}
