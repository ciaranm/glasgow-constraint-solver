#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_LAYERED_GRAPH_CASCADE_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_INNARDS_LAYERED_GRAPH_CASCADE_HH

#include <gcs/integer.hh>

#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace gcs::innards
{
    /// For each node of each layer, its neighbours in an adjacent layer, each with
    /// the values labelling the edges to it.
    using LayeredEdges = std::vector<std::vector<std::unordered_map<long, std::unordered_set<Integer>>>>;

    /**
     * \brief Remove an edge at a node of a layered graph, and everything that dies
     * as a result, one layer further on each time.
     *
     * This is the degree cascade that Regular and MDD maintain their graphs with.
     * It is a depth-first traversal, in the order the obvious recursion would take,
     * which matters because the callbacks write proof lines that rely on it. It
     * keeps its own stack because a cascade can be as deep as the sequence is long,
     * and the native stack is not (#1351).
     *
     * \param edges The edges that a dead node takes with it. Emptied for each node
     * that dies, once everything beyond that node has been dealt with.
     * \param direction The layer offset to the nodes those edges lead to, 1 or -1.
     * \param loses_edge Called as (layer, node) for each edge a node loses. Returns
     * whether the node dies of it, which it must do at most once per node.
     * \param unlink Called as (layer, node, neighbour) before the edges from a dead
     * node to one neighbour are looked at.
     * \param remove_value Called as (layer, node, neighbour, value) for each of
     * those edges, before the neighbour loses it.
     * \param finished Called as (layer, node) once a dead node's edges are gone.
     *
     * \ingroup Innards
     */
    auto cascade_from(LayeredEdges & edges, long layer, long node, long direction, const auto & loses_edge, const auto & unlink,
        const auto & remove_value, const auto & finished) -> void
    {
        if (! loses_edge(layer, node))
            return;

        // Iterators into edges stay good while they are in use: a node's own entry
        // is only changed once its frame is done, and the callbacks do not touch
        // the entries of nodes that are part way through dying.
        struct Frame
        {
            long layer, node;
            std::unordered_map<long, std::unordered_set<Integer>>::const_iterator neighbour;
            std::unordered_set<Integer>::const_iterator value;
            bool in_neighbour;
        };

        std::vector<Frame> stack;
        auto enter = [&](long at_layer, long at_node) { stack.push_back(Frame{at_layer, at_node, edges[at_layer][at_node].cbegin(), {}, false}); };

        enter(layer, node);
        while (! stack.empty()) {
            auto & frame = stack.back();

            if (frame.neighbour == edges[frame.layer][frame.node].cend()) {
                auto [done_layer, done_node] = std::pair{frame.layer, frame.node};
                stack.pop_back();
                edges[done_layer][done_node] = {};
                finished(done_layer, done_node);
                continue;
            }

            auto neighbour = frame.neighbour->first;
            if (! frame.in_neighbour) {
                unlink(frame.layer, frame.node, neighbour);
                frame.value = frame.neighbour->second.cbegin();
                frame.in_neighbour = true;
            }

            if (frame.value == frame.neighbour->second.cend()) {
                ++frame.neighbour;
                frame.in_neighbour = false;
                continue;
            }

            remove_value(frame.layer, frame.node, neighbour, *frame.value++);

            // Entering the neighbour can move the stack, so frame is dead after this.
            auto next_layer = frame.layer + direction;
            if (loses_edge(next_layer, neighbour))
                enter(next_layer, neighbour);
        }
    }
}

#endif
