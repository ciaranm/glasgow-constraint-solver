#include <gcs/constraints/subgraph/hints.hh>
#include <gcs/constraints/subgraph/subgraph.hh>
#include <gcs/exception.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/reason.hh>
#include <gcs/innards/s_expr.hh>
#include <gcs/innards/state.hh>

#include <memory>
#include <string>
#include <utility>
#include <vector>

using namespace gcs;
using namespace gcs::innards;

using std::make_unique;
using std::move;
using std::pair;
using std::size_t;
using std::string;
using std::to_string;
using std::unique_ptr;
using std::vector;

Subgraph::Subgraph(vector<pair<size_t, size_t>> edges, vector<IntegerVariableID> ns, vector<IntegerVariableID> es) :
    _edges(move(edges)), _ns(move(ns)), _es(move(es))
{
}

auto Subgraph::clone() const -> unique_ptr<Constraint>
{
    return make_unique<Subgraph>(_edges, _ns, _es);
}

auto Subgraph::constraint_type() const -> string
{
    return "subgraph";
}

auto Subgraph::s_expr(const ProofModel * const model) const -> SExpr
{
    auto & tracker = model->names_and_ids_tracker();
    vector<SExpr> from, to, ns, es;
    for (const auto & [u, v] : _edges) {
        from.push_back(SExpr::atom(to_string(u)));
        to.push_back(SExpr::atom(to_string(v)));
    }
    for (const auto & v : _ns)
        ns.push_back(tracker.s_expr_term_of(v));
    for (const auto & v : _es)
        es.push_back(tracker.s_expr_term_of(v));
    return SExpr::list({SExpr::atom(as_string(_constraint_id)), SExpr::atom(constraint_type()), SExpr::list(move(from)), SExpr::list(move(to)),
        SExpr::list(move(ns)), SExpr::list(move(es))});
}

auto Subgraph::prepare(Propagators &, State & initial_state, ProofModel * const) -> bool
{
    if (_edges.size() != _es.size())
        throw InvalidProblemDefinitionException{"Subgraph needs one edge selection variable per edge"};

    auto n = _ns.size();
    for (const auto & [u, v] : _edges)
        if (u >= n || v >= n)
            throw InvalidProblemDefinitionException{"Subgraph has an edge endpoint that is not a node"};

    // The rows below read ns and es as Booleans, so both have to be in range
    // before anything is said about them.
    for (const auto & vars : {&_ns, &_es})
        for (const auto & v : *vars) {
            auto [lower, upper] = initial_state.bounds(v);
            if (lower < 0_i || upper > 1_i)
                throw InvalidProblemDefinitionException{"Subgraph needs its node and edge variables to be 0 or 1"};
        }

    // An edge list with no edges says nothing at all.
    return ! _edges.empty();
}

auto Subgraph::define_proof_model(ProofModel & model, const State &) -> void
{
    // One row per endpoint per edge, which is what fzn_subgraph spells as two
    // implications. The role names the edge and which endpoint, because a role
    // has to name everything that varies for its row to be citable.
    for (size_t e = 0; e != _edges.size(); ++e) {
        model.add_labelled_constraint(
            _constraint_id, "sgf" + to_string(e), WPBSum{} + 1_i * (_ns[_edges[e].first] == 1_i) >= 1_i, HalfReifyOnConjunctionOf{{_es[e] == 1_i}});
        model.add_labelled_constraint(
            _constraint_id, "sgt" + to_string(e), WPBSum{} + 1_i * (_ns[_edges[e].second] == 1_i) >= 1_i, HalfReifyOnConjunctionOf{{_es[e] == 1_i}});
    }
}

auto Subgraph::install_propagators(Propagators & propagators) -> void
{
    // One propagator per edge, because an edge's two implications concern only
    // its own three variables. One propagator over the whole graph would have to
    // look at every edge each time any variable changed (#1311).
    for (size_t e = 0; e != _edges.size(); ++e) {
        auto edge = _es[e], from = _ns[_edges[e].first], to = _ns[_edges[e].second];

        propagators.install(
            constraint_id(),
            [edge, from, to, owner = constraint_id()](const State & state, auto & inference, ProofLogger * const logger) -> PropagatorState {
                auto justify = JustifyUsingRUP{hints::Subgraph{owner}};
                auto fixed_to = [&](IntegerVariableID v, Integer x) {
                    auto value = state.optional_single_value(v);
                    return value && *value == x;
                };
                auto reason_of = [&](const IntegerVariableCondition & lit) {
                    return inference.want_reasons() ? Reason{ExplicitReason{ReasonLiterals{lit}}} : Reason{};
                };

                // Both directions of the same implication: a selected edge selects
                // its endpoints, and an edge with an unselected endpoint is not
                // selected. Each is RUP against the row for that edge and endpoint.
                // Once either has fired, or could no longer, both rows are entailed.
                if (fixed_to(edge, 1_i)) {
                    for (const auto & endpoint : {from, to})
                        if (! fixed_to(endpoint, 1_i))
                            inference.infer(logger, endpoint == 1_i, justify, reason_of(edge == 1_i));
                    return PropagatorState::DisableUntilBacktrack;
                }

                if (fixed_to(edge, 0_i))
                    return PropagatorState::DisableUntilBacktrack;

                for (const auto & endpoint : {from, to})
                    if (fixed_to(endpoint, 0_i)) {
                        inference.infer(logger, edge == 0_i, justify, reason_of(endpoint == 0_i));
                        return PropagatorState::DisableUntilBacktrack;
                    }

                return fixed_to(from, 1_i) && fixed_to(to, 1_i) ? PropagatorState::DisableUntilBacktrack : PropagatorState::Enable;
            },
            Triggers{.on_change = {edge, from, to}});
    }
}
