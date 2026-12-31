#include <gcs/constraints/extensional_utils.hh>
#include <gcs/exception.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/presolvers/auto_table/auto_table.hh>
#include <gcs/search_heuristics.hh>

#include <util/enumerate.hh>

#include <optional>
#include <string>

using namespace gcs;
using namespace gcs::innards;

using std::make_shared;
using std::make_unique;
using std::move;
using std::nullopt;
using std::optional;
using std::shared_ptr;
using std::size_t;
using std::string;
using std::to_string;
using std::unique_ptr;
using std::vector;

AutoTable::AutoTable(const vector<IntegerVariableID> & v, shared_ptr<AutoTableStats> stats) :
    _vars(v),
    // Always a block: these numbers had no home outside a proof file, and the
    // one that matters most is not in the proof file either when proofs are
    // written with assertions on.
    _stats(stats ? move(stats) : make_shared<AutoTableStats>())
{
}

namespace
{
    auto solve_subproblem(unsigned depth, SimpleTuples & tuples, const vector<IntegerVariableID> & vars, Propagators & propagators, State & state,
        const optional<Literal> & this_branch_guess, const BranchCallback & branch_callback, ProofLogger * const logger,
        SimpleIntegerVariableID selector_var_id, size_t & search_nodes) -> void
    {
        ++search_nodes;
        auto tuples_before = tuples.size();

        if (logger && logger->get_assertion_level() == AssertionLevel::Off)
            logger->enter_proof_level(depth + 1);

        Literals guesses;
        if (this_branch_guess)
            guesses.push_back(*this_branch_guess);
        if (propagators.propagate(guesses, state, logger)) {
            // As in solve_with_state: the brancher is a coroutine, so it only stores
            // this reference now and reads it when begin() resumes it. State::current()
            // returns by value, so the CurrentState has to be a named local that
            // outlives the generator rather than a temporary that dies on this line.
            auto current_state = state.current();
            auto brancher = branch_callback(current_state, propagators);
            auto branch_iter = brancher.begin();
            if (branch_iter == brancher.end()) {
                vector<Integer> tuple;
                for (auto & var : vars)
                    tuple.push_back(state(var));

                if (logger && logger->get_assertion_level() == AssertionLevel::Off) {
                    logger->emit_proof_comment("new table entry found");

                    Integer sel_value(tuples.size());
                    logger->names_and_ids_tracker().create_literals_for_introduced_variable_value(selector_var_id, sel_value, "autotable");

                    WPBSum forward_implication, reverse_implication;
                    forward_implication += Integer(vars.size()) * (selector_var_id != sel_value);
                    reverse_implication += 1_i * (selector_var_id == sel_value);

                    for (const auto & [idx, v] : enumerate(vars)) {
                        forward_implication += 1_i * (v == state(v));
                        reverse_implication += 1_i * (v != state(v));
                    }

                    logger->emit_red_proof_line(
                        forward_implication >= Integer(vars.size()), {{selector_var_id == sel_value, FalseLiteral{}}}, ProofLevel::Top);
                    logger->emit_red_proof_line(reverse_implication >= 1_i, {{selector_var_id == sel_value, TrueLiteral{}}}, ProofLevel::Top);
                }

                tuples.emplace_back(move(tuple));
            }
            else {
                for (; branch_iter != brancher.end(); ++branch_iter) {
                    auto timestamp = state.new_epoch();
                    auto branch = *branch_iter;
                    state.guess(branch);
                    solve_subproblem(depth + 1, tuples, vars, propagators, state, branch, branch_callback, logger, selector_var_id, search_nodes);
                    state.backtrack(timestamp);
                }
            }
        }

        if (logger && logger->get_assertion_level() == AssertionLevel::Off) {
            logger->enter_proof_level(depth);
            // Under this node's guesses, one of the tuples found below it is
            // selected. Tuples found before it are not below it, and naming them
            // too would make the proof quadratic in the number of tuples.
            vector<Literal> guesses;
            for (auto t = tuples_before; t != tuples.size(); ++t)
                guesses.push_back(selector_var_id != Integer(t));
            for (const auto & g : state.guesses())
                guesses.push_back(g);
            logger->backtrack(guesses);
            logger->forget_proof_level(depth + 1);
        }
    }
}

auto AutoTable::run(Problem & problem, Propagators & propagators, State & initial_state, ProofLogger * const logger) -> bool
{
    // Before anything else, and unconditionally: a presolver that ran and found
    // nothing is what this block exists to make visible.
    propagators.add_component_stats(_stats);
    _stats->ran = true;
    _stats->variables = _vars.size();
    // Reset here, since a run that finds no tuple returns before deciding it,
    // and a reused block would otherwise keep its previous run's answer beside
    // this run's zero tuples (#1387). tuples and search_nodes are always set.
    _stats->compact_table = false;
    _stats->tuples = 0;
    _stats->search_nodes = 0;

    // The search below runs inside an epoch that is then backtracked, so it must
    // not be where any propagator is called for the first time. One that does
    // something once and for all on its first call, which it may take to be at the
    // root, would have what it inferred there undone but not its record of having
    // done so. The incremental difference propagator refuses to run at all, and
    // an extensional constraint loses the trim that keeps it from walking a wide
    // domain value by value (#1378). So propagate at the real root first.
    if (! propagators.propagate({}, initial_state, logger))
        return false;

    SimpleTuples tuples;

    // dom_then_deg is stateless, so its setup is a no-op; build the per-node
    // callback once and reuse it down the subproblem recursion.
    auto branch_callback = branch_with(variable_order::dom_then_deg(_vars), value_order::smallest_first())(problem, initial_state, propagators);

    auto timestamp = initial_state.new_epoch();
    initial_state.guess(TrueLiteral{});

    // A local rather than the block's field, so that a block shared across two
    // solves reports this run's cost beside this run's tuples rather than one
    // accumulated and the other overwritten.
    size_t search_nodes = 0;
    auto selector_var_id = initial_state.what_variable_id_will_be_created_next();
    solve_subproblem(0, tuples, _vars, propagators, initial_state, nullopt, branch_callback, logger, selector_var_id, search_nodes);

    _stats->tuples = tuples.size();
    _stats->search_nodes = search_nodes;

    initial_state.backtrack(timestamp);

    if (tuples.empty())
        return false;

    auto selector = initial_state.allocate_integer_variable_with_state(0_i, Integer(tuples.size() - 1));
    if (selector != selector_var_id)
        throw UnexpectedException{"something went horribly wrong with variable IDs when autotabulating"};

    // `selector` stays a State variable here only because this presolver's proof
    // derivation introduces its literals lazily; the propagator itself no longer
    // sees a selector at all.
    auto n_tuples = tuples.size();
    // No shared support masks, and that is a decision rather than the default it
    // looks like: the masks Propagators::shared_derived_data() shares are keyed
    // on the address of the tupleset they come from, and this tupleset was built
    // a few lines above and is about to be moved into the one propagator that
    // will ever read it. There is no second holder that could name the key, so
    // sharing would buy a lookup and nothing else. Table::prepare is the caller
    // that does share, because a crossword posts twenty of them over one
    // dictionary.
    auto compact = ExtensionalCompactTable::create_for_auto(initial_state, n_tuples);
    _stats->compact_table = nullptr != compact;
    ExtensionalData data{_vars, move(tuples), ExtensionalLiveTuples::create(initial_state, n_tuples), move(compact)};

    Triggers triggers;
    triggers.on_change = {_vars.begin(), _vars.end()};
    // A presolver-derived propagator has no posted-constraint identity of its own.
    propagators.install(
        CurrentlyUnnamedConstraint{},
        [data = move(data)](const State & state, auto & inference, ProofLogger * const logger) -> PropagatorState {
            return propagate_extensional(data, state, inference, logger);
        },
        triggers);

    return true;
}

auto AutoTable::clone() const -> unique_ptr<Presolver>
{
    return make_unique<AutoTable>(_vars, _stats);
}

auto AutoTableStats::component_name() const -> string
{
    return "auto_table";
}

auto AutoTableStats::summary() const -> string
{
    if (! ran)
        return "did not run";

    if (0 == tuples)
        return "found no satisfying assignment of " + to_string(variables) + " variables, in " + to_string(search_nodes) + " nodes";

    return to_string(tuples) + " tuples over " + to_string(variables) + " variables, found in " + to_string(search_nodes) + " nodes" +
        (compact_table ? ", large enough for the compact table" : "");
}

auto AutoTableStats::entries() const -> vector<StatsEntry>
{
    return {StatsEntry{"ran", ran ? 1 : 0}, StatsEntry{"variables", static_cast<long long>(variables)},
        StatsEntry{"tuples", static_cast<long long>(tuples)}, StatsEntry{"search_nodes", static_cast<long long>(search_nodes)},
        StatsEntry{"compact_table", compact_table ? 1 : 0}};
}
