#include <gcs/constraints/innards/layered_graph_cascade.hh>
#include <gcs/constraints/innards/require_bounded.hh>
#include <gcs/constraints/mdd/hints.hh>
#include <gcs/constraints/mdd/mdd.hh>
#include <gcs/exception.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/s_expr.hh>

#include <gcs/proof.hh>
#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <format>
#else
#include <fmt/core.h>
#endif

#include <algorithm>
#include <any>
#include <memory>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace gcs;
using namespace gcs::innards;

using std::any_cast;
using std::cmp_equal;
using std::cmp_less;
using std::make_shared;
using std::make_unique;
using std::move;
using std::pair;
using std::set;
using std::shared_ptr;
using std::string;
using std::unique_ptr;
using std::unordered_map;
using std::unordered_set;
using std::vector;
using std::ranges::find;
using std::ranges::sort;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::format;
#else
using fmt::format;
#endif

namespace
{
    auto find_transition(const unordered_map<Integer, long> & node_transitions, Integer val) -> long
    {
        auto it = node_transitions.find(val);
        if (it == node_transitions.end())
            return -1L;
        return it->second;
    }

    struct MDDGraph
    {
        // nodes_supporting[i][val] = nodes in layer i that have an outgoing transition on `val`
        // and currently sit on a root-to-accepting path.
        vector<unordered_map<Integer, set<long>>> nodes_supporting;
        // out_edges[i][q] maps target node q' in layer i+1 to the set of values labelling
        // edges q -> q'.
        vector<vector<unordered_map<long, unordered_set<Integer>>>> out_edges;
        vector<vector<long>> out_deg;
        vector<vector<unordered_map<long, unordered_set<Integer>>>> in_edges;
        vector<vector<long>> in_deg;
        // nodes[i] = active nodes in layer i.
        vector<set<long>> nodes;
        bool initialised = false;

        explicit MDDGraph(long num_vars, const vector<long> & nodes_per_layer) :
            nodes_supporting(num_vars), out_edges(num_vars), out_deg(num_vars), in_edges(num_vars + 1), in_deg(num_vars + 1), nodes(num_vars + 1)
        {
            for (long i = 0; i < num_vars; ++i) {
                out_edges[i].assign(nodes_per_layer[i], {});
                out_deg[i].assign(nodes_per_layer[i], 0L);
            }
            for (long i = 0; i <= num_vars; ++i) {
                in_edges[i].assign(nodes_per_layer[i], {});
                in_deg[i].assign(nodes_per_layer[i], 0L);
            }
        }
    };

    // Per-subtree dead-state cache: tracks which `~state[i][q]` proof lines
    // have already been emitted at or above the current search depth, so
    // the per-call propagator skips re-emission. Pre-populated with the
    // statically-dead set (those emitted at Top by the initialiser) so the
    // first per-call sweep doesn't redundantly re-derive them.
    struct DeadCache
    {
        vector<set<long>> dead;
    };

    auto emit_dead_state(ProofLogger * const logger, DeadCache & cache, const vector<vector<ProofFlag>> & state_at_pos_flags, long i, long q,
        const ReasonLiterals & reason) -> void
    {
        if (! logger || logger->get_assertion_level() != AssertionLevel::Off)
            return;
        if (cache.dead[i].contains(q))
            return;
        logger->emit_rup_proof_line_under_reason(reason, WPBSum{} + 1_i * ! state_at_pos_flags[i][q] >= 1_i, ProofLevel::Current);
        cache.dead[i].insert(q);
    }

    auto initialise_graph(MDDGraph & graph, DeadCache & cache, const vector<IntegerVariableID> & vars, const vector<long> & nodes_per_layer,
        const vector<vector<unordered_map<Integer, long>>> & layer_transitions, const vector<long> & accepting_terminals,
        const vector<vector<ProofFlag>> & state_at_pos_flags, const State & state, const ReasonLiterals & reason, ProofLogger * const logger)
    {
        auto num_vars = vars.size();

        // Forward phase: nodes reachable from the root with the current domains.
        graph.nodes[0].insert(0);
        for (size_t i = 0; i < num_vars; ++i) {
            for (auto val : state.each_value_immutable(vars[i])) {
                for (const auto & q : graph.nodes[i]) {
                    auto next_q = find_transition(layer_transitions[i][q], val);
                    if (next_q != -1) {
                        graph.nodes_supporting[i][val].insert(q);
                        graph.nodes[i + 1].insert(next_q);
                    }
                }
            }

            // Nodes at layer i+1 that aren't forward-reachable under current
            // dom get a single ~state[i+1][next_q] line at Current, gated on
            // the cache. The initialiser's backward chains (Top) plus the
            // cached ~state[i][q] lines for parents we already eliminated at
            // earlier layers let UP close this RUP.
            for (long next_q = 0; next_q < nodes_per_layer[i + 1]; ++next_q) {
                if (graph.nodes[i + 1].contains(next_q))
                    continue;
                emit_dead_state(logger, cache, state_at_pos_flags, i + 1, next_q, reason);
            }
        }

        // Restrict the final layer to accepting terminals that are also reachable.
        set<long> reachable_accepting;
        for (auto f : accepting_terminals)
            if (graph.nodes[num_vars].contains(f))
                reachable_accepting.insert(f);

        // Non-accepting terminals are statically dead and already covered by
        // the initialiser's Top emission. Anything reachable under current dom
        // but not accepting was already in `cache.dead` from the static set,
        // so emit_dead_state is a no-op here for normal MDDs; we still call it
        // so cases where the static reduction missed something (it shouldn't,
        // but be safe) are covered.
        for (const auto & q : graph.nodes[num_vars])
            if (! reachable_accepting.contains(q))
                emit_dead_state(logger, cache, state_at_pos_flags, num_vars, q, reason);
        graph.nodes[num_vars] = reachable_accepting;

        // Backward phase: drop nodes with no path forward to an accepting terminal.
        for (long i = num_vars - 1; i >= 0; --i) {
            vector<char> node_is_support(nodes_per_layer[i], 0);

            for (auto val : state.each_value_mutable(vars[i])) {
                // Found rather than indexed, here and when pruning below: indexing
                // would leave an empty entry behind for every value nothing reads,
                // for every later call and copy of the graph to go through.
                auto supporting = graph.nodes_supporting[i].find(val);
                if (supporting == graph.nodes_supporting[i].end())
                    continue;
                set<long> nodes_for_val = supporting->second;
                for (const auto & q : nodes_for_val) {
                    auto next_q = find_transition(layer_transitions[i][q], val);
                    if (next_q != -1 && graph.nodes[i + 1].contains(next_q)) {
                        graph.out_edges[i][q][next_q].emplace(val);
                        graph.out_deg[i][q]++;
                        graph.in_edges[i + 1][next_q][q].emplace(val);
                        graph.in_deg[i + 1][next_q]++;
                        node_is_support[q] = 1;
                    }
                    else {
                        graph.nodes_supporting[i][val].erase(q);
                    }
                }
            }

            set<long> gn = graph.nodes[i];
            for (const auto & q : gn) {
                if (! node_is_support[q]) {
                    graph.nodes[i].erase(q);
                    emit_dead_state(logger, cache, state_at_pos_flags, i, q, reason);
                }
            }
        }

        graph.initialised = true;
    }

    auto decrement_outdeg(MDDGraph & graph, DeadCache & cache, const long i, const long k, const vector<vector<ProofFlag>> & state_at_pos_flags,
        const ReasonLiterals & reason, ProofLogger * const logger) -> void
    {
        cascade_from(
            graph.in_edges, i, k, -1,
            [&](long at, long q) {
                if (0 != --graph.out_deg[at][q] || at == 0)
                    return false;
                // Emit before moving on to parents at i-1: ~state[i-1][l]'s RUP
                // (when l's out_deg also hits 0 in the cascade) consumes the
                // forward chain `state[i-1][l] ∧ x[i-1]=val → state[i][T(l,val)]`
                // together with ~state[i][T(l,val)], so all dead children at
                // layer i must be in the proof DB before any layer-(i-1) parent
                // is derived. emit_dead_state is cache-gated, so the cascade
                // can still reach this node without re-emission.
                emit_dead_state(logger, cache, state_at_pos_flags, at, q, reason);
                return true;
            },
            [&](long at, long q, long l) { graph.out_edges[at - 1][l].erase(q); },
            [&](long at, long, long l, Integer val) { graph.nodes_supporting[at - 1][val].erase(l); }, [](long, long) {});
    }

    auto decrement_indeg(MDDGraph & graph, DeadCache & cache, const long i, const long k, const vector<vector<ProofFlag>> & state_at_pos_flags,
        const ReasonLiterals & reason, ProofLogger * const logger) -> void
    {
        cascade_from(
            graph.out_edges, i, k, 1,
            [&](long at, long q) {
                if (0 != --graph.in_deg[at][q] || ! cmp_less(at, graph.in_deg.size() - 1))
                    return false;
                emit_dead_state(logger, cache, state_at_pos_flags, at, q, reason);
                return true;
            },
            [&](long at, long q, long l) { graph.in_edges[at + 1][l].erase(q); },
            [&](long at, long q, long, Integer val) { graph.nodes_supporting[at][val].erase(q); }, [](long, long) {});
    }

    auto propagate_mdd(const vector<IntegerVariableID> & vars, const vector<long> & nodes_per_layer,
        const vector<vector<unordered_map<Integer, long>>> & layer_transitions, const vector<long> & accepting_terminals,
        const vector<vector<ProofFlag>> & state_at_pos_flags, const ConstraintStateHandle & graph_handle, const ConstraintStateHandle & cache_handle,
        const State & state, auto & inference, ProofLogger * const logger, const ConstraintID & owner) -> void
    {
        auto & graph = any_cast<MDDGraph &>(state.get_constraint_state(graph_handle));
        auto & cache = any_cast<DeadCache &>(state.get_constraint_state(cache_handle));
        // Read by the dead-state lines (only with a logger) and by the inferences
        // below (only when the tracker wants reasons), so built only then (#1353).
        auto reason = (logger || inference.want_reasons()) ? eager_reason(generic_reason(vars), state) : ReasonLiterals{};

        if (! graph.initialised)
            initialise_graph(graph, cache, vars, nodes_per_layer, layer_transitions, accepting_terminals, state_at_pos_flags, state, reason, logger);

        for (size_t i = 0; i < graph.nodes_supporting.size(); ++i) {
            for (const auto & val_and_nodes : graph.nodes_supporting[i]) {
                auto val = val_and_nodes.first;

                if (! graph.nodes_supporting[i][val].empty() && ! state.in_domain(vars[i], val)) {
                    for (const auto & q : graph.nodes_supporting[i][val]) {
                        auto next_q = find_transition(layer_transitions[i][q], val);

                        if (graph.out_edges[i][q].contains(next_q)) {
                            graph.out_edges[i][q][next_q].erase(val);
                            if (graph.out_edges[i][q][next_q].empty())
                                graph.out_edges[i][q].erase(next_q);
                        }
                        if (graph.in_edges[i + 1][next_q].contains(q)) {
                            graph.in_edges[i + 1][next_q][q].erase(val);
                            if (graph.in_edges[i + 1][next_q][q].empty())
                                graph.in_edges[i + 1][next_q].erase(q);
                        }

                        decrement_outdeg(graph, cache, i, q, state_at_pos_flags, reason, logger);
                        decrement_indeg(graph, cache, i + 1, next_q, state_at_pos_flags, reason, logger);
                    }
                    graph.nodes_supporting[i][val] = {};
                }
            }
        }

        // One Reason for every pruning: infer_not_equal takes a const Reason &, and
        // passing the ReasonLiterals itself converted it, copying the whole literal
        // vector once per removed value, Theta(n^2) over a call, proofs off too
        // (#1353). Nothing reads the literals after this, so they are moved in.
        const Reason inference_reason{std::move(reason)};
        for (size_t i = 0; i < graph.nodes_supporting.size(); ++i) {
            for (auto val : state.each_value_mutable(vars[i])) {
                auto supporting = graph.nodes_supporting[i].find(val);
                if (supporting == graph.nodes_supporting[i].end() || supporting->second.empty())
                    inference.infer_not_equal(logger, vars[i], val, JustifyUsingRUP{hints::MDD{owner}}, inference_reason);
            }
        }
    }

    // Static forward + backward reachability under initial domains. Returns
    // the per-layer set of dead nodes; the initialiser emits a Top-level
    // ~state[i][q] for each, and pre-populates the per-subtree DeadCache so
    // the per-call propagator never re-emits them.
    auto compute_static_dead(const vector<IntegerVariableID> & vars, const vector<long> & nodes_per_layer,
        const vector<vector<unordered_map<Integer, long>>> & layer_transitions, const vector<long> & accepting_terminals, const State & initial_state)
        -> vector<set<long>>
    {
        auto num_vars = vars.size();

        // Forward pass: which nodes are reachable from the root under
        // initial domains.
        vector<set<long>> fwd_reachable(num_vars + 1);
        fwd_reachable[0].insert(0);
        for (size_t i = 0; i < num_vars; ++i) {
            for (auto val : initial_state.each_value_immutable(vars[i])) {
                for (auto q : fwd_reachable[i]) {
                    auto next_q = find_transition(layer_transitions[i][q], val);
                    if (next_q != -1)
                        fwd_reachable[i + 1].insert(next_q);
                }
            }
        }

        // Backward pass: from the accepting terminals that are also forward-
        // reachable, walk backward through transitions that stay within
        // fwd_reachable. A node is `bwd_reachable` iff it has at least one
        // path forward to an accepting terminal under initial dom.
        vector<set<long>> bwd_reachable(num_vars + 1);
        for (auto f : accepting_terminals)
            if (fwd_reachable[num_vars].contains(f))
                bwd_reachable[num_vars].insert(f);
        for (long i = static_cast<long>(num_vars) - 1; i >= 0; --i) {
            for (auto q : fwd_reachable[i]) {
                for (auto val : initial_state.each_value_immutable(vars[i])) {
                    auto next_q = find_transition(layer_transitions[i][q], val);
                    if (next_q != -1 && bwd_reachable[i + 1].contains(next_q)) {
                        bwd_reachable[i].insert(q);
                        break;
                    }
                }
            }
        }

        vector<set<long>> dead(num_vars + 1);
        for (size_t i = 0; i <= num_vars; ++i)
            for (long q = 0; q < nodes_per_layer[i]; ++q)
                if (! bwd_reachable[i].contains(q))
                    dead[i].insert(q);
        return dead;
    }

    // Emit the Top-level proof scaffolding once at search root:
    //
    //  1. For every (i, q', val) with val in initial dom, a per-val backward
    //     chain
    //        ~state[i+1][q'] + (vars[i] != val) + sum_{q in parents} state[i][q] >= 1
    //     RUP-derivable from the OPB forward chains plus the per-layer
    //     exactly-one (assume the negation, AMO at layer i+1 forces all other
    //     state[i+1] to 0, layer-i ALO forces some non-parent state[i][q*]=1,
    //     the forward chain for (q*, val) UP-contradicts).
    //
    //  2. ~state[i][q] for every statically dead (forward-unreachable or
    //     backward-unreachable-to-accepting) node, in an order that lets RUP
    //     close: forward-unreachable in layer-ascending order (uses the
    //     backward chains plus earlier-layer dead flags), then everything
    //     left (forward-reachable but no path forward to accepting) in layer-
    //     descending order (uses OPB forward chains plus later-layer dead
    //     flags).
    auto emit_top_scaffolding(ProofLogger * const logger, const vector<IntegerVariableID> & vars, const vector<long> & nodes_per_layer,
        const vector<vector<unordered_map<Integer, long>>> & layer_transitions, const vector<vector<ProofFlag>> & state_at_pos_flags,
        const State & initial_state, const vector<set<long>> & static_dead) -> void
    {
        auto num_vars = vars.size();

        logger->emit_proof_comment("MDD: per-val backward chains");
        for (size_t i = 0; i < num_vars; ++i) {
            for (long next_q = 0; next_q < nodes_per_layer[i + 1]; ++next_q) {
                for (auto val : initial_state.each_value_immutable(vars[i])) {
                    WPBSum chain;
                    chain += 1_i * ! state_at_pos_flags[i + 1][next_q];
                    chain += 1_i * (vars[i] != val);
                    for (long q = 0; q < nodes_per_layer[i]; ++q) {
                        auto succ = find_transition(layer_transitions[i][q], val);
                        if (succ == next_q)
                            chain += 1_i * state_at_pos_flags[i][q];
                    }
                    logger->emit_rup_proof_line(move(chain) >= 1_i, ProofLevel::Top);
                }
            }
        }

        // Forward-unreachable dead nodes, in ascending layer order. RUP for
        // ~state[i][q]: assume state[i][q]=1; for each val in initial dom the
        // backward chain forces ((vars[i-1]!=val) + sum_parents state[i-1])>=1;
        // every q* in parents is forward-unreachable too (q reachable iff
        // some parent reachable) so its ~state[i-1][q*] is already at Top;
        // UP forces (vars[i-1]!=val); var-domain ALO contradicts.
        //
        // Forward-unreachable here means: not reachable from root under
        // initial dom. We can detect that simply by re-running the forward
        // pass — but compute_static_dead already gave us bwd_reachable; the
        // "forward-reachable but not bwd_reachable" nodes are handled by the
        // descending pass below. Layer 0 has no forward-unreachable node
        // (state[0][0]=1 by the root axiom).
        logger->emit_proof_comment("MDD: forward-unreachable static dead nodes");
        vector<set<long>> fwd_reachable(num_vars + 1);
        fwd_reachable[0].insert(0);
        for (size_t i = 0; i < num_vars; ++i) {
            for (auto val : initial_state.each_value_immutable(vars[i])) {
                for (auto q : fwd_reachable[i]) {
                    auto next_q = find_transition(layer_transitions[i][q], val);
                    if (next_q != -1)
                        fwd_reachable[i + 1].insert(next_q);
                }
            }
        }
        for (size_t i = 1; i <= num_vars; ++i) {
            for (long q = 0; q < nodes_per_layer[i]; ++q) {
                if (! fwd_reachable[i].contains(q))
                    logger->emit_rup_proof_line(WPBSum{} + 1_i * ! state_at_pos_flags[i][q] >= 1_i, ProofLevel::Top);
            }
        }

        // Backward-unreachable (forward-reachable but no path forward to an
        // accepting terminal), in descending layer order. RUP for ~state[i][q]:
        // assume state[i][q]=1; for each val in initial dom the OPB forward
        // chain forces ((vars[i]!=val) + state[i+1][succ])>=1; if a transition
        // exists succ is itself backward-unreachable (parent has a path iff
        // some child has), so ~state[i+1][succ] is already at Top, UP forces
        // (vars[i]!=val); if no transition the OPB clause forces it directly;
        // var-domain ALO contradicts.
        //
        // Layer n: handled at the start by emitting ~state[n][q] for every q
        // not in accepting_terminals (they are statically dead, derivable from
        // the per-layer exactly-one plus the at-least-one-accepting axiom).
        logger->emit_proof_comment("MDD: backward-unreachable static dead nodes");
        for (long i = static_cast<long>(num_vars); i >= 0; --i) {
            for (auto q : static_dead[i]) {
                if (i > 0 && ! fwd_reachable[i].contains(q))
                    continue; // already emitted by the forward-unreachable pass
                logger->emit_rup_proof_line(WPBSum{} + 1_i * ! state_at_pos_flags[i][q] >= 1_i, ProofLevel::Top);
            }
        }
    }
}

struct MDD::Bridge
{
    vector<vector<ProofFlag>> state_at_pos_flags;
    vector<set<long>> static_dead;
};

MDD::MDD(vector<IntegerVariableID> v, vector<vector<unordered_map<Integer, long>>> t, vector<long> npl, vector<long> ats) :
    _vars(move(v)), _layer_transitions(move(t)), _nodes_per_layer(move(npl)), _accepting_terminals(move(ats))
{
    for (const auto & layer : _layer_transitions)
        for (const auto & node : layer)
            for (const auto & [value, _] : node)
                innards::require_bounded(value, "a transition value of MDD");
    if (_nodes_per_layer.size() != _vars.size() + 1)
        throw InvalidProblemDefinitionException{"MDD: nodes_per_layer.size() must equal vars.size() + 1"};
    if (_layer_transitions.size() != _vars.size())
        throw InvalidProblemDefinitionException{"MDD: layer_transitions.size() must equal vars.size()"};
    if (_nodes_per_layer.empty() || _nodes_per_layer.front() != 1)
        throw InvalidProblemDefinitionException{"MDD: layer 0 must contain exactly one (root) node"};
    // The indices are checked here so that a bad one is refused rather than
    // read past the end of a vector in the propagator or the proof model
    // (#1333). A later layer may be empty, which makes the diagram
    // unsatisfiable but is not malformed.
    for (size_t i = 1; i < _nodes_per_layer.size(); ++i)
        if (_nodes_per_layer[i] < 0)
            throw InvalidProblemDefinitionException{
                format("MDD: nodes_per_layer[{}] is {}, and a layer cannot have fewer than 0 nodes", i, _nodes_per_layer[i])};
    for (size_t i = 0; i < _vars.size(); ++i) {
        if (! cmp_equal(_layer_transitions[i].size(), _nodes_per_layer[i]))
            throw InvalidProblemDefinitionException{format("MDD: layer_transitions[{}] must have one entry per node in layer {}", i, i)};
        // As in Regular's single-target forms, -1 means "no transition", the
        // same as a missing entry.
        for (size_t q = 0; q < _layer_transitions[i].size(); ++q)
            for (const auto & [value, target] : _layer_transitions[i][q])
                if (target != -1 && (target < 0 || target >= _nodes_per_layer[i + 1]))
                    throw InvalidProblemDefinitionException{
                        format("MDD: node {} of layer {} has a transition on {} to {}, which is not a node of layer {}", q, i, value.raw_value,
                            target, i + 1)};
    }
    for (auto t : _accepting_terminals)
        if (t < 0 || t >= _nodes_per_layer.back())
            throw InvalidProblemDefinitionException{format("MDD: accepting terminal {} is not a node of the last layer", t)};
}

auto MDD::clone() const -> unique_ptr<Constraint>
{
    return make_unique<MDD>(_vars, _layer_transitions, _nodes_per_layer, _accepting_terminals);
}

auto MDD::prepare(Propagators &, State & initial_state, ProofModel * const) -> bool
{
    _bridge = make_shared<Bridge>();
    _graph_idx = initial_state.add_constraint_state(MDDGraph(static_cast<long>(_vars.size()), _nodes_per_layer));
    _dead_cache_idx = initial_state.add_constraint_state(DeadCache{vector<set<long>>(_nodes_per_layer.size())});

    // Per-layer OPB alphabet: the variable's initial domain. Values in the domain but with no
    // transition need explicit "no-transition" constraints so the RUP-justified propagator
    // pruning verifies. An edge on a value outside the domain gets no row: it would only say
    // something about a literal that is already false, nothing in the proof uses it, and
    // cake_pb_cp's encoding has no such row either.
    _opb_alphabet.assign(_vars.size(), {});
    for (size_t i = 0; i < _vars.size(); ++i)
        for (const auto & val : initial_state.each_value_immutable(_vars[i]))
            _opb_alphabet[i].insert(val);

    return true;
}

auto MDD::define_proof_model(ProofModel & model, const State &) -> void
{
    // state_at_pos_flags[i][q] means "the MDD path passes through node q in layer i".
    auto & flags = _bridge->state_at_pos_flags;
    for (size_t idx = 0; idx <= _vars.size(); ++idx) {
        WPBSum exactly_1_true{};
        flags.emplace_back();
        for (long q = 0; q < _nodes_per_layer[idx]; ++q) {
            // cake_pb_cp names the "at node q in layer idx" flag x[id][idx_q][st];
            // match it so the proof's state literals line up with cake's OPB.
            flags[idx].emplace_back(
                model.create_proof_flag(_constraint_id, vector<long long>{static_cast<long long>(idx), static_cast<long long>(q)}, "st"));
            exactly_1_true += 1_i * flags[idx][q];
        }
        model.add_constraint(move(exactly_1_true) == 1_i);
    }

    // Root: state at layer 0 is the unique root node 0.
    model.add_constraint(WPBSum{} + 1_i * flags[0][0] >= 1_i);

    // Final layer: at least one accepting terminal is reached.
    WPBSum accept_sum;
    for (const auto & f : _accepting_terminals)
        accept_sum += 1_i * flags[_vars.size()][f];
    model.add_constraint(move(accept_sum) >= 1_i);

    for (size_t idx = 0; idx < _vars.size(); ++idx) {
        for (long q = 0; q < _nodes_per_layer[idx]; ++q) {
            for (const auto & val : _opb_alphabet[idx]) {
                auto new_q = find_transition(_layer_transitions[idx][q], val);
                if (new_q == -1) {
                    // No transition exists for (q, val) at this layer.
                    model.add_constraint(WPBSum{} + 1_i * (_vars[idx] != val) + 1_i * ! flags[idx][q] >= 1_i);
                }
                else {
                    model.add_constraint(WPBSum{} + 1_i * ! flags[idx][q] + 1_i * (_vars[idx] != val) + 1_i * flags[idx + 1][new_q] >= 1_i);
                }
            }
        }
    }
}

auto MDD::install_propagators(Propagators & propagators) -> void
{
    // No variables (#1329): the empty sequence is accepted exactly when the root,
    // the only node of layer 0, is an accepting terminal. The propagator has no
    // triggers and only removes values, so it could never fail here. prepare() still
    // returned true, so the OPB has the accepting row, and with the root the only
    // node of layer 0 and not accepting, that row is `0 >= 1`: the contradiction is
    // RUP. (The constructor refuses any other terminal, which would be out of range.)
    if (_vars.empty()) {
        if (find(_accepting_terminals, 0L) == _accepting_terminals.end())
            propagators.install_initial_contradiction(constraint_id(), constraint_type(),
                "An MDD constraint was posted over no variables with a root that is not an accepting terminal",
                JustifyUsingRUP{hints::MDD{constraint_id()}});
        return;
    }

    Triggers triggers;
    triggers.on_change = {_vars.begin(), _vars.end()};

    // Top-level scaffolding: per-val backward chains and static dead-node
    // lines, derived once from the OPB encoding at search root. Pre-populates
    // the per-subtree DeadCache so the propagator skips re-emission for
    // statically-dead nodes. In assertion mode the per-call inferences are
    // asserted under the typed hint instead, so the scaffolding is skipped.
    propagators.install_initialiser([vars = _vars, npl = _nodes_per_layer, t = _layer_transitions, ats = _accepting_terminals, bridge = _bridge,
                                        dead_cache_handle = _dead_cache_idx](State & state, auto &, ProofLogger * const logger) -> void {
        if (! logger || logger->get_assertion_level() != AssertionLevel::Off)
            return;
        bridge->static_dead = compute_static_dead(vars, npl, t, ats, state);
        emit_top_scaffolding(logger, vars, npl, t, bridge->state_at_pos_flags, state, bridge->static_dead);
        auto & cache = any_cast<DeadCache &>(state.get_constraint_state(dead_cache_handle));
        for (size_t i = 0; i < bridge->static_dead.size(); ++i)
            cache.dead[i].insert(bridge->static_dead[i].begin(), bridge->static_dead[i].end());
    });

    propagators.install(
        constraint_id(),
        [v = _vars, t = _layer_transitions, npl = _nodes_per_layer, ats = _accepting_terminals, g = _graph_idx, dc = _dead_cache_idx,
            bridge = _bridge, owner = constraint_id()](const State & state, auto & inference, ProofLogger * const logger) -> PropagatorState {
            propagate_mdd(v, npl, t, ats, bridge->state_at_pos_flags, g, dc, state, inference, logger, owner);
            return PropagatorState::Enable;
        },
        triggers);
}

auto MDD::constraint_type() const -> string
{
    return "mdd";
}

auto MDD::s_expr(const ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();

    vector<SExpr> vars;
    for (const auto & var : _vars)
        vars.push_back(tracker.s_expr_term_of(var));

    vector<SExpr> nodes_per_layer;
    for (const auto & n : _nodes_per_layer)
        nodes_per_layer.push_back(SExpr::atom(std::to_string(n)));

    // Per layer, one edge list per source node in node order; each edge is a
    // (symbol target) pair, meaning reading `symbol` moves to node `target` in
    // the next layer. The transitions are unordered_maps, so collect and sort
    // the pairs: the written .scp must be byte-stable across standard
    // libraries (hash iteration order is not portable), and a canonical order
    // does that.
    vector<SExpr> layers;
    for (size_t i = 0; i < _layer_transitions.size(); ++i) {
        vector<SExpr> nodes;
        for (long q = 0; cmp_less(q, _nodes_per_layer[i]); ++q) {
            vector<SExpr> edges;
            vector<pair<Integer, long>> sorted_edges{_layer_transitions[i][q].begin(), _layer_transitions[i][q].end()};
            sort(sorted_edges);
            for (const auto & [val, to] : sorted_edges)
                edges.push_back(SExpr::list({SExpr::atom(val.to_string()), SExpr::atom(std::to_string(to))}));
            nodes.push_back(SExpr::list(move(edges)));
        }
        layers.push_back(SExpr::list(move(nodes)));
    }

    vector<SExpr> terminals;
    for (const auto & f : _accepting_terminals)
        terminals.push_back(SExpr::atom(std::to_string(f)));

    return SExpr::list({SExpr::atom(as_string(_constraint_id)), SExpr::atom(constraint_type()), SExpr::list(move(vars)),
        SExpr::list(move(nodes_per_layer)), SExpr::list(move(layers)), SExpr::list(move(terminals))});
}
