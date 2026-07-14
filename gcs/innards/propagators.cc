#include <gcs/exception.hh>
#include <gcs/innards/conflict_observer.hh>
#include <gcs/innards/inference_tracker.hh>
#include <gcs/innards/proofs/hints.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>

#include <util/enumerate.hh>
#include <util/overloaded.hh>

#include <algorithm>
#include <any>
#include <array>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <span>
#include <string>
#include <typeindex>
#include <unordered_map>
#include <utility>

using namespace gcs;
using namespace gcs::innards;

using std::atomic;
using std::make_shared;
using std::make_unique;
using std::move;
using std::nullopt;
using std::optional;
using std::pair;
using std::set;
using std::string;
using std::swap;
using std::to_underlying;
using std::vector;
using std::visit;
using std::chrono::duration_cast;
using std::chrono::microseconds;
using std::chrono::milliseconds;
using std::chrono::nanoseconds;
using std::chrono::steady_clock;
using std::ranges::adjacent_find;
using std::ranges::contains;
using std::ranges::sort;
using std::ranges::unique;

namespace
{
    // The simple variable whose domain a variable ID is a window onto: itself,
    // or a view's underlying variable. A constant has none.
    auto underlying_variable(const IntegerVariableID & var) -> optional<SimpleIntegerVariableID>
    {
        return overloaded{
            [](const SimpleIntegerVariableID & v) -> optional<SimpleIntegerVariableID> { return v; },                 //
            [](const ViewOfIntegerVariableID & v) -> optional<SimpleIntegerVariableID> { return v.actual_variable; }, //
            [](const ConstantIntegerVariableID &) -> optional<SimpleIntegerVariableID> { return nullopt; }            //
        }
            .visit(var);
    }

    // Triggers::holes_affect_propagation as declared, or else derived from how
    // the propagator asked to be woken. Waking on any change, or arranging its
    // own wakes via scope_only, or watching a literal that can change without
    // either bound moving, all say that a hole can affect it; waking only on a
    // bound or on instantiation says it cannot. Deduplicated by sorting
    // afterwards rather than by a search per insertion: the learned-nogood
    // store declares every variable in the problem.
    auto hole_sensitivity_of(const Triggers & triggers) -> vector<SimpleIntegerVariableID>
    {
        vector<SimpleIntegerVariableID> result;
        auto add = [&](const IntegerVariableID & var) {
            if (auto u = underlying_variable(var))
                result.push_back(*u);
        };
        if (triggers.holes_affect_propagation) {
            for (const auto & v : *triggers.holes_affect_propagation)
                add(v);
        }
        else {
            for (const auto & v : triggers.on_change)
                add(v);
            for (const auto & v : triggers.scope_only)
                add(v);
            for (const auto & refined : triggers.refined)
                if (auto cond = std::get_if<IntegerVariableCondition>(&refined.first))
                    switch (cond->op) {
                        using enum VariableConditionOperator;
                    case Equal:
                    case NotEqual:
                    case InRange:
                    case NotInRange: add(cond->var); break;
                    case Less:
                    case GreaterEqual: break;
                    }
        }
        sort(result);
        result.erase(unique(result).begin(), result.end());
        return result;
    }

    // Whether two of the triggers' algorithmic positions --- the coarse
    // triggers and scope_only, with multiplicity --- resolve to the same
    // underlying variable. Two positions aliasing one variable break most
    // propagators' idempotence, and views hide the repeat from the author (x
    // and -x + 3 alias; a lone +-x + c view is harmless, being a bijection on
    // Z -- if a non-bijective view kind is ever added, a multiplier say, any
    // occurrence must flag the scope as risky, not just a repeat). Refined
    // watches are a wake mechanism that may legitimately arm many watches on
    // one variable, so they are not algorithmic positions.
    auto positions_alias(const Triggers & triggers) -> bool
    {
        vector<unsigned long long> underlying;
        for (const auto * vars : {&triggers.on_change, &triggers.on_bounds, &triggers.on_instantiated, &triggers.scope_only})
            for (const auto & v : *vars)
                if (auto u = underlying_variable(v))
                    underlying.push_back(u->index);
        sort(underlying);
        return adjacent_find(underlying) != underlying.end();
    }

    struct TriggerIDs
    {
        vector<pair<int, int>> ids_and_masks;
    };

    // What GCS_PROPAGATOR_STATS asked for. Calls costs one increment per
    // propagator run; Time additionally reads the clock twice per run, which is
    // enough overhead that a timed run's own wall clock and nodes-per-second are
    // not comparable with an uninstrumented one --- hence the two rungs, so that
    // a sweep can have the counts without paying for the timings.
    enum class PropagatorStatsWanted
    {
        Calls,
        Time
    };

    [[nodiscard]] auto propagator_stats_from_env() -> optional<PropagatorStatsWanted>
    {
        const auto * const env = std::getenv("GCS_PROPAGATOR_STATS");
        if (! env || ! *env)
            return nullopt;

        string value{env};
        if (value == "calls" || value == "1")
            return PropagatorStatsWanted::Calls;
        else if (value == "time" || value == "2")
            return PropagatorStatsWanted::Time;

        std::cerr << "Ignoring unrecognised GCS_PROPAGATOR_STATS value '" << value << "', expected 'calls' or 'time'\n";
        return nullopt;
    }

    // Accumulates one propagator run's elapsed time on the way out, however the
    // run ends. A contradicting propagator that uses the throwing failure path
    // leaves by unwinding, and roughly half the runs in a search that is doing
    // any good are contradictions, so a sample taken only on the fall-through
    // path would systematically miss exactly the runs most worth timing.
    // A null accumulator is the not-timing case, which is also the default.
    //
    // The sample is the run plus the two clock reads (tens of nanoseconds, which
    // matters for a propagator whose own body is that cheap) plus the queue
    // bookkeeping between the call and the end of the enclosing try block. That
    // bookkeeping includes the GCS_CHECK_IDEMPOTENT_CLAIMS re-run, which is a
    // whole second run of the propagator, so do not read timings off a run with
    // both switched on.
    struct TimedPropagatorRun
    {
        unsigned long long * const into;
        const steady_clock::time_point started;

        explicit TimedPropagatorRun(unsigned long long * const into) : into(into), started(into ? steady_clock::now() : steady_clock::time_point{})
        {
        }

        ~TimedPropagatorRun()
        {
            if (into)
                *into += static_cast<unsigned long long>(duration_cast<nanoseconds>(steady_clock::now() - started).count());
        }

        TimedPropagatorRun(const TimedPropagatorRun &) = delete;
        auto operator=(const TimedPropagatorRun &) -> TimedPropagatorRun & = delete;
    };

    // The per-constraint-type propagator report: how much of the propagation a
    // model does belongs to each kind of constraint in it. Grouped by constraint
    // *type* rather than by constraint, because a model with ten thousand
    // linear constraints in it wants one `lin_less_equal` row and not ten
    // thousand rows; the propagator counts say how many constraints are behind
    // each row.
    struct PropagatorCallStats final : ComponentStats
    {
        struct Row final
        {
            string type;
            unsigned long long constraints = 0, propagators = 0, calls = 0, effectful = 0, contradictions = 0, nanos = 0;
        };

        vector<Row> rows;
        bool timed;

        explicit PropagatorCallStats(vector<Row> && rows, bool timed) : rows(move(rows)), timed(timed)
        {
        }

        [[nodiscard]] auto component_name() const -> string override
        {
            return "propagator_calls";
        }

        [[nodiscard]] auto summary() const -> string override
        {
            if (rows.empty())
                return "no propagators were installed";

            unsigned long long total_calls = 0, total_nanos = 0;
            for (const auto & row : rows) {
                total_calls += row.calls;
                total_nanos += row.nanos;
            }

            // rows is sorted busiest first, so rows.front() is the answer to the
            // question this report is usually opened to ask.
            const auto & busiest = rows.front();
            auto result = std::to_string(total_calls) + " propagator calls over " + std::to_string(rows.size()) + " constraint types, busiest " +
                busiest.type + " with " + std::to_string(busiest.calls);
            if (timed && 0 != total_nanos)
                result += " taking " + std::to_string(busiest.nanos * 100 / total_nanos) + "% of " +
                    std::to_string(duration_cast<milliseconds>(nanoseconds{total_nanos}).count()) + "ms propagating";
            return result;
        }

        [[nodiscard]] auto entries() const -> vector<StatsEntry> override
        {
            vector<StatsEntry> result;
            for (const auto & row : rows) {
                result.emplace_back(StatsEntry{row.type + "_constraints", static_cast<long long>(row.constraints)});
                result.emplace_back(StatsEntry{row.type + "_propagators", static_cast<long long>(row.propagators)});
                result.emplace_back(StatsEntry{row.type + "_calls", static_cast<long long>(row.calls)});
                result.emplace_back(StatsEntry{row.type + "_effectful", static_cast<long long>(row.effectful)});
                result.emplace_back(StatsEntry{row.type + "_contradictions", static_cast<long long>(row.contradictions)});
                if (timed)
                    result.emplace_back(
                        StatsEntry{row.type + "_micros", static_cast<long long>(duration_cast<microseconds>(nanoseconds{row.nanos}).count())});
            }
            return result;
        }
    };

    // The GCS_CHECK_IDEMPOTENT_CLAIMS re-run: the claim says an immediate
    // re-run, against the domains exactly as the claiming run left them,
    // infers nothing and does not contradict. Check exactly that; a passing
    // re-run emits nothing, so proofs are unaffected. The re-run's own
    // PropagatorState is meaningless (the claim covered the first run) and is
    // discarded. Out of line and noinline so its exception-handling region
    // stays out of the propagation loop, whose per-run cost is measurable in
    // whole-program benchmarks.
    template <typename Tracker_>
    [[gnu::noinline]] auto recheck_idempotence_claim_or_throw(PropagationFunction & f, const State & state, Tracker_ & tracker,
        ProofLogger * const logger, const RefinedWatchContext & watches, const ConstraintID & id) -> void
    {
        const auto inferences_before_recheck = tracker.count_inferences();
        tracker.begin_propagator_run();
        try {
            (void)f(state, tracker, logger, watches);
        }
        catch (const TrackedPropagationFailed &) {
        }
        if (tracker.contradicted() || tracker.count_inferences() != inferences_before_recheck)
            throw UnexpectedException{"propagator for constraint " + as_string(id) + " claimed idempotence, but re-running it did more"};
    }

    // A refined per-literal watch armed on a variable: when `literal` becomes
    // entailed, `payload` is delivered to propagator `owner`. `id` is a stable
    // identity used to find and undo the watch on backtrack. `trigger_mask` is the
    // set of Inference granularities that could make `literal` newly entailed (see
    // refined_watch_trigger_mask); a change outside it cannot fire this watch, so
    // the firing loop skips the entailment test for it.
    struct RefinedWatch
    {
        Literal literal;
        std::uint32_t payload;
        int owner;
        std::uint64_t id;
        unsigned trigger_mask;
    };

    enum class WatchEditOp
    {
        Added,
        Removed
    };

    // One entry on the refined-watch backtrack trail: an Added/Removed edit to the
    // watches armed on var_index, replayed in reverse to restore on backtrack.
    struct RefinedWatchEdit
    {
        WatchEditOp op;
        std::size_t var_index;
        RefinedWatch watch;
    };

    // The underlying simple-variable index of a variable id, or nullopt for a
    // constant (no variable change can fire on it).
    auto underlying_var_index(const IntegerVariableID & var) -> std::optional<std::size_t>
    {
        return overloaded{//
            [](const SimpleIntegerVariableID & v) -> std::optional<std::size_t> { return v.index; },
            [](const ViewOfIntegerVariableID & v) -> std::optional<std::size_t> { return v.actual_variable.index; },
            [](const ConstantIntegerVariableID &) -> std::optional<std::size_t> { return std::nullopt; }}
            .visit(var);
    }

    // The underlying simple-variable index a literal's truth depends on, or nullopt
    // for a constant/true/false literal that no variable change can fire.
    auto underlying_var_index(const Literal & literal) -> std::optional<std::size_t>
    {
        return overloaded{//
            [](const IntegerVariableCondition & cond) -> std::optional<std::size_t> { return underlying_var_index(cond.var); },
            [](const TrueLiteral &) -> std::optional<std::size_t> { return std::nullopt; },
            [](const FalseLiteral &) -> std::optional<std::size_t> { return std::nullopt; }}
            .visit(literal);
    }

    // Which Inference granularities can make `literal` newly entailed, as a bitmask
    // over Inference -- mirroring the coarse iv_triggers masks. `x == v` can only
    // become true when x is instantiated; `x >= k` / `x < k` only when a bound
    // moves (an interior removal never changes a bound); `x != v` on any value
    // removal. So the firing loop can skip the entailment test for a watch
    // whose literal cannot have flipped under the current inference. The mask is
    // derived from the literal alone -- the engine knows each operator's entailment
    // semantics -- so every client benefits without passing anything extra.
    auto refined_watch_trigger_mask(const Literal & literal) -> unsigned
    {
        using enum VariableConditionOperator;
        auto bit = [](Inference i) { return 1u << to_underlying(i); };
        const auto on_instantiated = bit(Inference::Instantiated);
        const auto on_bounds = bit(Inference::BoundsChanged) | on_instantiated;
        const auto on_change = bit(Inference::InteriorValuesChanged) | on_bounds;
        return overloaded{//
            [&](const IntegerVariableCondition & cond) -> unsigned {
                switch (cond.op) {
                case Equal: return on_instantiated;
                case NotEqual: return on_change;
                case GreaterEqual:
                case Less: return on_bounds;
                // State::test_literal calls `x in [lo, hi]` true exactly when both
                // bounds have moved inside the interval, so only a bound move can
                // newly entail it. `x not in [lo, hi]` becomes true when the domain
                // stops intersecting the interval, which a removal from the interior
                // can do, so that one needs the full on_change mask.
                case InRange: return on_bounds;
                case NotInRange: return on_change;
                }
                return on_change; // unreachable; conservative default
            },
            [&](const TrueLiteral &) -> unsigned { return on_change; }, [&](const FalseLiteral &) -> unsigned { return on_change; }}
            .visit(literal);
    }
}

struct Propagators::Imp : RefinedWatchSink
{
    // The search's Stats, which is where a component's decisions are reported
    // as they happen. A pointer rather than a reference so that Propagators
    // stays movable, which create_propagators returning one by value needs.
    Stats * stats = nullptr;

    // See Propagators::shared_derived_data. A std::map rather than a hash: it is
    // touched once per constraint at install time and never during search, so
    // the only thing worth having is not needing a hash for the key.
    std::map<std::pair<const void *, std::type_index>, std::any> shared_derived_data;

    vector<PropagationFunction> propagation_functions;
    struct Initialiser
    {
        InitialisationFunction function;
        optional<ConstraintID> constraint_id;
    };

    std::array<vector<Initialiser>, number_of_initialiser_priorities> initialisation_functions_by_priority;
    // Which constraint install_initialiser() is being called for, if known.
    optional<ConstraintID> installing_constraint;
    // How many of each bucket initialise() has already run. A presolver can
    // install a constraint after the first round, and that constraint's
    // initialiser has to run like any other: the next round picks up from here,
    // so nothing runs twice and nothing is left behind.
    std::array<std::size_t, number_of_initialiser_priorities> initialisers_already_run{};

    // Every propagation function's index appears exactly once in queue, and lookup[id] always tells
    // us where that position is. The ready-to-propagate items are [enqueued_begin, enqueued_end);
    // we run them oldest-first (FIFO -- empirically far better than a stack, see Schulte & Stuckey,
    // "Efficient Constraint Propagation Engines"). The items between enqueued_end and idle_end - 1 do
    // not need to be propagated. Anything from idle_end onwards is disabled until backtrack. Items in
    // [0, enqueued_begin) have already been propagated this round and become idle again at the next
    // requeue.
    vector<int> queue, lookup;
    int enqueued_begin = 0, enqueued_end = 0, idle_end = 0;
    // Reused scratch for the disable-until-backtrack propagators of the current round
    // (see the run loop); a member so it isn't reallocated on every propagate() call.
    vector<int> to_disable;

    // Indexed by propagator id: 1 if disable_propagators_for_constraint has
    // retired this propagator for the whole search. This is the *permanent*
    // counterpart of PropagatorState::DisableUntilBacktrack, and it needs to be
    // separate from it because the "until backtrack" lifetime is scoped to a
    // propagate() call --- idle_end is saved on entry and restored by that
    // call's on_backtrack, and the no-guesses path rebuilds queue and lookup
    // from scratch --- so a boundary set before search starts would be erased
    // by the first root propagation. The mechanism, though, is the same one:
    // the rebuild below partitions the queue so that disabled propagators sit
    // beyond idle_end, exactly where a to_disable swap puts them, which is what
    // makes enqueue_if_idle skip them for free.
    vector<uint8_t> permanently_disabled;
    int permanently_disabled_count = 0;

    // One entry per run this round that returned EnableButIdempotent (and whose
    // claim is not ignored): runs are serial and the store applies inferences
    // immediately, so a run whose end left the tracker holding
    // end_inference_index inferences had seen every one of them -- its own
    // included -- and the round-boundary replay uses these to skip re-waking a
    // claiming propagator from any inference it had already seen. Ordered by
    // end_inference_index (non-decreasing) by construction. Cleared at every
    // round boundary (and at propagate() entry, since a contradiction or abort
    // ends a round without replaying it).
    struct IdempotentRunClaim
    {
        std::size_t end_inference_index;
        int propagator_id;
    };
    vector<IdempotentRunClaim> idempotent_run_claims;

    // Indexed by propagator id: 1 if install() found two trigger positions
    // aliasing the same underlying variable, in which case any
    // EnableButIdempotent this propagator returns is treated as Enable.
    vector<uint8_t> idempotence_claims_ignored;

    // Scratch, indexed by propagator id: set transiently during the boundary
    // replay for claimants that must not be woken by the inference currently
    // being replayed (it predates their run's end). All zeroes outside that
    // block.
    vector<uint8_t> claim_protected;

    unsigned long long total_propagations = 0, effectful_propagations = 0, contradicting_propagations = 0;
    vector<TriggerIDs> iv_triggers;
    vector<long> degrees;

    // What the propagation loop is to record per propagator, from
    // GCS_PROPAGATOR_STATS, decided once at construction; nullopt --- the
    // default --- means the loop keeps only the three aggregate counters above.
    // The four vectors are indexed by propagator id and sized in install(), so
    // that the loop only ever indexes them and never grows one.
    optional<PropagatorStatsWanted> propagator_stats_wanted;
    vector<unsigned long long> calls_by_propagator, effectful_by_propagator, contradictions_by_propagator, nanos_by_propagator;

    // The type of the constraint each propagator came from --- `subcircuit`,
    // `all_different` --- interned: propagator_type_index is indexed by
    // propagator id into constraint_type_names, and is -1 for a propagator
    // nothing has claimed (which install() cannot rule out on its own, since it
    // is note_propagator_types that does the labelling, afterwards). One int per
    // propagator and one string per distinct type, both install-time only, so
    // these are kept whether or not any counters are.
    vector<string> constraint_type_names;
    vector<int> propagator_type_index;

    // The constraint each propagator belongs to. propagator_constraint_index is
    // indexed by propagator id and gives a dense constraint index; constraint_ids
    // is the inverse (dense index -> ConstraintID); constraint_index_of_id assigns
    // a fresh dense index on first sight of each ConstraintID.
    vector<int> propagator_constraint_index;
    vector<ConstraintID> constraint_ids;
    std::unordered_map<ConstraintID, int> constraint_index_of_id;

    // The scope of each propagator (indexed by propagator id): its trigger
    // variables with views resolved to the underlying simple variable and
    // duplicates removed. var_constraint_indices is the transpose aggregated by
    // constraint: indexed by variable index, the deduplicated dense constraint
    // indices that variable participates in. constraint_scope is the union of a
    // constraint's propagators' scopes (indexed by dense constraint index), used
    // for the |fut|>1 weighted-degree filter. All built alongside the triggers
    // in install().
    vector<vector<SimpleIntegerVariableID>> propagator_scope;
    vector<vector<int>> var_constraint_indices;
    vector<vector<SimpleIntegerVariableID>> constraint_scope;

    // Scratch for deduplicating a variable list in linear time (issue #1309), indexed
    // by variable index: a variable is already in the list being built iff its entry
    // equals that list's stamp. Every list gets a fresh stamp, so nothing is cleared.
    vector<long long> dedup_stamp;
    long long next_dedup_stamp = 0;

    // Starts a fresh list; then first_sight(v) is true once per variable.
    auto new_dedup_stamp() -> long long
    {
        return ++next_dedup_stamp;
    }

    auto first_sight(const SimpleIntegerVariableID & v, long long stamp) -> bool
    {
        if (dedup_stamp.size() <= v.index)
            dedup_stamp.resize(v.index + 1, 0);
        if (dedup_stamp[v.index] == stamp)
            return false;
        dedup_stamp[v.index] = stamp;
        return true;
    }

    // The variables whose holes affect each propagator (Triggers::
    // holes_affect_propagation, derived from the triggers unless the propagator
    // said otherwise), views resolved and duplicates removed. Indexed by
    // propagator id. Built in install(), and read only by
    // analyse_optional_interior_pruning().
    vector<vector<SimpleIntegerVariableID>> propagator_hole_sensitivity;

    // One entry per install_with_optional_interior_pruning() pair, in
    // installation order. A pair is one propagator id, whose slot in
    // propagation_functions holds whichever member is live; the other member's
    // function waits in `stashed`. Each member keeps what install() would have
    // recorded for it had it been installed on its own: where its coarse
    // trigger entries are (the id's, in each variable's list, which are only
    // ever appended to, so a position stays put) with their masks, its hole
    // sensitivity, and its own idempotence-aliasing verdict.
    struct PairMemberTrigger
    {
        unsigned long long var_index;
        std::size_t position;
        int mask;
    };

    struct PairMember
    {
        vector<PairMemberTrigger> triggers;
        vector<SimpleIntegerVariableID> hole_sensitivity;
        bool claims_ignored;
    };

    struct OptionalInteriorPruningPair
    {
        int id;
        int constraint_index;
        vector<SimpleIntegerVariableID> targets;
        PairMember pruning, fallback;
        PropagationFunction stashed;
        bool pruning_live;
    };
    vector<OptionalInteriorPruningPair> optional_interior_prunings;

    // Borrowed conflict observers, each notified when a propagator wipes out a
    // domain (see propagate). Attached at search start via add_conflict_observer;
    // the caller owns them. There can be several: a seq_search may chain several
    // stateful branchers, each carrying its own weighting, and every one needs
    // to see every conflict. Empty when there are no observers.
    vector<ConflictObserver *> conflict_observers;

    // Refined per-literal watches, parallel to (and leaving untouched) iv_triggers.
    // refined_watches_by_var[v] are the watches currently armed on variable v; on a
    // change to v each is tested and, if its literal is now entailed, its payload is
    // appended to inbox_by_propagator[owner], the owner is woken, and the watch is
    // consumed. Edits made while propagating go on refined_watch_edit_trail and are
    // undone on backtrack (one truncate callback per propagate(), replayed in
    // reverse); install-time base watches are not trailed. inbox_by_propagator is
    // transient within a propagate(): cleared after each propagator runs, with
    // pending_inbox_owners cleaning up any left non-empty by a contradiction.
    // next_refined_watch_id hands out a stable identity per watch for trail undo.
    vector<vector<RefinedWatch>> refined_watches_by_var;
    vector<vector<std::uint32_t>> inbox_by_propagator;
    vector<int> pending_inbox_owners;
    vector<RefinedWatchEdit> refined_watch_edit_trail;
    std::uint64_t next_refined_watch_id = 0;

    // Per-propagator backtrackable scratch (watch_state): watch_state_by_propagator[
    // owner][key] is a uint64 the propagator chooses the meaning of (e.g. the two
    // watched positions of a clause, packed). Writes are recorded on
    // watch_state_trail and undone by the same per-propagate() backtrack callback as
    // the watch edits, so the propagator's bookkeeping is restored in lockstep with
    // its watches.
    struct WatchStateEdit
    {
        int owner;
        std::uint32_t key;
        std::uint64_t old_value;
    };
    vector<vector<std::uint64_t>> watch_state_by_propagator;
    vector<WatchStateEdit> watch_state_trail;

    [[nodiscard]] auto watch_state_get(int owner, std::uint32_t key) const -> std::uint64_t override
    {
        if (owner < 0 || static_cast<std::size_t>(owner) >= watch_state_by_propagator.size())
            return 0;
        const auto & v = watch_state_by_propagator[owner];
        return key < v.size() ? v[key] : 0;
    }

    auto watch_state_set(int owner, std::uint32_t key, std::uint64_t value) -> void override
    {
        if (watch_state_by_propagator.size() <= static_cast<std::size_t>(owner))
            watch_state_by_propagator.resize(owner + 1);
        auto & v = watch_state_by_propagator[owner];
        if (v.size() <= key)
            v.resize(key + 1, 0);
        watch_state_trail.push_back({owner, key, v[key]});
        v[key] = value;
    }

    auto register_refined_watch(int owner, const Literal & literal, std::uint32_t payload, bool trailed) -> void
    {
        auto var_index = underlying_var_index(literal);
        if (! var_index)
            return;
        if (refined_watches_by_var.size() <= *var_index)
            refined_watches_by_var.resize(*var_index + 1);
        RefinedWatch w{literal, payload, owner, next_refined_watch_id++, refined_watch_trigger_mask(literal)};
        refined_watches_by_var[*var_index].push_back(w);
        if (trailed)
            refined_watch_edit_trail.push_back({WatchEditOp::Added, *var_index, w});
    }

    auto add_refined_watch(int owner_propagator, const Literal & literal, std::uint32_t payload) -> void override
    {
        register_refined_watch(owner_propagator, literal, payload, true);
    }

    [[nodiscard]] auto is_watching(int owner_propagator, const IntegerVariableID & var) const -> bool override
    {
        auto var_index = underlying_var_index(var);
        if (! var_index || refined_watches_by_var.size() <= *var_index)
            return false;
        for (const auto & w : refined_watches_by_var[*var_index])
            if (w.owner == owner_propagator)
                return true;
        return false;
    }

    auto clear_refined_watches(int owner_propagator) -> void override
    {
        // Walk the propagator's declared scope (its trigger and scope_only
        // variables) and drop every watch it owns, trailing each removal exactly as
        // the firing loop does, so backtrack re-adds them. A propagator only ever
        // watches variables it has declared in scope, so scope is the complete set
        // of variables its watches can live on. If clear+re-arm run in the same
        // wake, the Removed edits here sit below the Added edits of the re-arm, and
        // reverse replay on backtrack undoes the re-arm then restores these.
        if (owner_propagator < 0 || static_cast<std::size_t>(owner_propagator) >= propagator_scope.size())
            return;
        for (const auto & v : propagator_scope[owner_propagator]) {
            if (v.index >= refined_watches_by_var.size())
                continue;
            auto & watches = refined_watches_by_var[v.index];
            for (std::size_t i = 0; i < watches.size();) {
                if (watches[i].owner == owner_propagator) {
                    refined_watch_edit_trail.push_back({WatchEditOp::Removed, v.index, watches[i]});
                    watches[i] = watches.back();
                    watches.pop_back();
                }
                else
                    ++i;
            }
        }
    }
};

Propagators::Propagators(Stats & stats) : _imp(make_unique<Imp>())
{
    _imp->stats = &stats;
    _imp->propagator_stats_wanted = propagator_stats_from_env();
}

Propagators::~Propagators() = default;

Propagators::Propagators(Propagators &&) = default;

auto Propagators::operator=(Propagators &&) -> Propagators & = default;

auto Propagators::define_bound(const State & state, ProofModel * const optional_model, IntegerVariableID var, Bound which, Integer val) -> void
{
    switch (which) {
        using enum Bound;
    case Lower:
        if (state.lower_bound(var) >= val)
            return;
        if (optional_model)
            optional_model->add_constraint(WPBSum{} + 1_i * var >= val);
        install_initialiser([var, val](const State &, auto & inference, ProofLogger * const logger) {
            inference.infer(logger, var >= val, JustifyUsingRUP{}, NoReason{}, AssertionAnnotation{.hint_name = hints::InitialBound::hint_name});
        });
        return;
    case Upper:
        if (state.upper_bound(var) <= val)
            return;
        if (optional_model)
            optional_model->add_constraint(WPBSum{} + 1_i * var <= val);
        install_initialiser([var, val](const State &, auto & inference, ProofLogger * const logger) {
            inference.infer(logger, var <= val, JustifyUsingRUP{}, NoReason{}, AssertionAnnotation{.hint_name = hints::InitialBound::hint_name});
        });
        return;
    }
}

auto Propagators::shared_derived_data_slot(const void * const key, const std::type_index type) -> std::any &
{
    return _imp->shared_derived_data[std::pair{key, type}];
}

auto Propagators::install(const ConstraintID & constraint_id, PropagationFunction && f, const Triggers & triggers) -> void
{
    install_returning_id(constraint_id, move(f), triggers);
}

auto Propagators::install_returning_id(const ConstraintID & constraint_id, PropagationFunction && f, const Triggers & triggers) -> int
{
    int id = _imp->propagation_functions.size();
    _imp->propagation_functions.emplace_back(move(f));
    _imp->permanently_disabled.push_back(0);
    _imp->propagator_type_index.push_back(-1);
    if (_imp->propagator_stats_wanted) {
        _imp->calls_by_propagator.push_back(0);
        _imp->effectful_by_propagator.push_back(0);
        _imp->contradictions_by_propagator.push_back(0);
        _imp->nanos_by_propagator.push_back(0);
    }

    auto [it, inserted] = _imp->constraint_index_of_id.try_emplace(constraint_id, static_cast<int>(_imp->constraint_ids.size()));
    if (inserted)
        _imp->constraint_ids.push_back(constraint_id);
    int constraint_index = it->second;
    _imp->propagator_constraint_index.push_back(constraint_index);

    // A propagator's SCOPE -- the variables it constrains -- is a first-class
    // notion, distinct from how the propagator is WOKEN. Three things read the
    // scope: each variable's degree (for the dom_then_deg / dom-wdeg branchers),
    // the variable->constraint adjacency, and the idempotence-aliasing check.
    // Waking is a separate concern, wired at the end via trigger_on_* and
    // register_refined_watch. For an ordinary propagator the two coincide -- a
    // coarse trigger both wakes it and marks scope -- but a propagator woken only
    // by refined watches declares its scope via triggers.scope_only, arming no
    // wake. So derive scope once here, then the wake wiring afterwards.
    //
    // Refined-watch literals also put their variable in scope (so it counts
    // for degree and adjacency), though they are not algorithmic positions for
    // the aliasing check (positions_alias).
    auto & scope = _imp->propagator_scope.emplace_back();
    scope.reserve(triggers.on_change.size() + triggers.on_bounds.size() + triggers.on_instantiated.size() + triggers.scope_only.size());

    auto scope_stamp = _imp->new_dedup_stamp();
    auto add_scope_var = [&](const IntegerVariableID & var) {
        overloaded{//
            [&](const SimpleIntegerVariableID & v) {
                if (_imp->first_sight(v, scope_stamp))
                    scope.push_back(v);
            },
            [&](const ViewOfIntegerVariableID & v) {
                if (_imp->first_sight(v.actual_variable, scope_stamp))
                    scope.push_back(v.actual_variable);
            },
            [&](const ConstantIntegerVariableID &) {}}
            .visit(var);
    };

    for (const auto & v : triggers.on_change)
        add_scope_var(v);
    for (const auto & v : triggers.on_bounds)
        add_scope_var(v);
    for (const auto & v : triggers.on_instantiated)
        add_scope_var(v);
    for (const auto & v : triggers.scope_only)
        add_scope_var(v);
    for (const auto & refined : triggers.refined)
        if (auto cond = std::get_if<IntegerVariableCondition>(&refined.first))
            add_scope_var(cond->var);

    _imp->propagator_hole_sensitivity.push_back(hole_sensitivity_of(triggers));

    // Adjacency, each scope variable participating in this constraint, and the union
    // of this constraint's propagators' scopes, aggregated by dense constraint index
    // (scope_of_constraint): the |future| > 1 filter of the weighted-degree heuristic
    // walks it. Both are appended to only here, and in the same circumstances, so a
    // variable is in the constraint's scope iff the constraint is in its adjacency
    // list, and one membership test serves both (issue #1309: a test against the
    // growing constraint scope made installing a k-variable propagator Theta(k^2)). The
    // test is over the variable's own adjacency list, and is skipped altogether for a
    // constraint's first propagator, whose index is new and so in no list yet. A
    // constraint's propagators are usually installed together, so its index is usually
    // the last one a variable's list gained: check that first, and scan only if not, or
    // every later propagator over a variable in many constraints costs its degree
    // (#1451).
    if (_imp->constraint_scope.size() <= static_cast<std::size_t>(constraint_index))
        _imp->constraint_scope.resize(constraint_index + 1);
    auto & cscope = _imp->constraint_scope[constraint_index];
    for (const auto & v : scope) {
        if (_imp->var_constraint_indices.size() <= v.index)
            _imp->var_constraint_indices.resize(v.index + 1);
        auto & indices = _imp->var_constraint_indices[v.index];
        if (inserted || ! ((! indices.empty() && indices.back() == constraint_index) || contains(indices, constraint_index))) {
            indices.push_back(constraint_index);
            cscope.push_back(v);
        }
    }

    // Degree: once per distinct scope variable. A variable the propagator
    // constrains raises its degree by one, no matter how many trigger slots or
    // watches mention it.
    for (const auto & v : scope)
        increase_degree(v);

    // Aliasing: if two algorithmic positions resolve to the same underlying
    // variable, ignore any EnableButIdempotent this propagator claims (a false
    // positive merely restores the always-requeue behaviour).
    _imp->idempotence_claims_ignored.push_back(positions_alias(triggers) ? 1 : 0);

    // Wake wiring, separate from scope: coarse triggers enqueue the propagator on
    // the matching event; refined watches are armed in the index. scope_only
    // arms nothing -- it is scope, not a wake.
    for (const auto & v : triggers.on_change)
        trigger_on_change(v, id);
    for (const auto & v : triggers.on_bounds)
        trigger_on_bounds(v, id);
    for (const auto & v : triggers.on_instantiated)
        trigger_on_instantiated(v, id);
    for (const auto & [literal, payload] : triggers.refined)
        _imp->register_refined_watch(id, literal, payload, false);

    return id;
}

auto Propagators::install_with_optional_interior_pruning(const ConstraintID & constraint_id, const vector<IntegerVariableID> & targets,
    PropagationFunction && pruning, const Triggers & pruning_triggers, PropagationFunction && fallback, const Triggers & fallback_triggers) -> void
{
    // A refined watch hands its payload to a propagator id, and the two
    // members share one, so neither could tell whose watch had fired.
    if (! pruning_triggers.refined.empty() || ! fallback_triggers.refined.empty())
        throw UnexpectedException{"install_with_optional_interior_pruning: a pair's propagators must use coarse triggers only"};

    // One id for the pair, installed with the pruning's triggers and the
    // fallback's variables added to its scope, so that degree and adjacency
    // see the pair once, over the union of the two scopes.
    Triggers combined = pruning_triggers;
    for (const auto * vars :
        {&fallback_triggers.on_change, &fallback_triggers.on_bounds, &fallback_triggers.on_instantiated, &fallback_triggers.scope_only})
        combined.scope_only.insert(combined.scope_only.end(), vars->begin(), vars->end());
    combined.holes_affect_propagation = vector<IntegerVariableID>{};
    auto id = install_returning_id(constraint_id, move(pruning), combined);

    // install() has just wired the pruning's triggers, so its entries are the
    // id's at the end of each scope variable's list.
    Imp::PairMember pruning_member{
        .triggers = {}, .hole_sensitivity = hole_sensitivity_of(pruning_triggers), .claims_ignored = positions_alias(pruning_triggers)};
    // install() judged aliasing over the combined scope, which counts a
    // variable both members mention twice; what matters is the live member's
    // own positions.
    _imp->idempotence_claims_ignored[id] = pruning_member.claims_ignored ? 1 : 0;
    for (const auto & v : _imp->propagator_scope[id])
        if (v.index < _imp->iv_triggers.size()) {
            const auto & list = _imp->iv_triggers[v.index].ids_and_masks;
            for (auto i = list.size(); i > 0 && list[i - 1].first == id; --i)
                pruning_member.triggers.push_back(Imp::PairMemberTrigger{v.index, i - 1, list[i - 1].second});
        }

    // The fallback's are wired now, straight after, so that each sits just where
    // the fallback's own would have, had it been installed alone in the
    // pruning's place; and masked off, since the pruning is the live member
    // until something chooses. So a pair on its own propagates exactly as its
    // pruning propagator would.
    Imp::PairMember fallback_member{
        .triggers = {}, .hole_sensitivity = hole_sensitivity_of(fallback_triggers), .claims_ignored = positions_alias(fallback_triggers)};
    auto wire = [&](const vector<IntegerVariableID> & vars, auto trigger_on) {
        for (const auto & v : vars)
            if (auto u = underlying_variable(v)) {
                (this->*trigger_on)(v, id);
                auto & list = _imp->iv_triggers[u->index].ids_and_masks;
                fallback_member.triggers.push_back(Imp::PairMemberTrigger{u->index, list.size() - 1, list.back().second});
                list.back().second = 0;
            }
    };
    wire(fallback_triggers.on_change, &Propagators::trigger_on_change);
    wire(fallback_triggers.on_bounds, &Propagators::trigger_on_bounds);
    wire(fallback_triggers.on_instantiated, &Propagators::trigger_on_instantiated);

    vector<SimpleIntegerVariableID> underlying_targets;
    auto targets_stamp = _imp->new_dedup_stamp();
    for (const auto & t : targets)
        if (auto u = underlying_variable(t); u && _imp->first_sight(*u, targets_stamp))
            underlying_targets.push_back(*u);

    _imp->optional_interior_prunings.push_back(Imp::OptionalInteriorPruningPair{.id = id,
        .constraint_index = _imp->propagator_constraint_index[id],
        .targets = move(underlying_targets),
        .pruning = move(pruning_member),
        .fallback = move(fallback_member),
        .stashed = move(fallback),
        .pruning_live = true});
}

auto Propagators::disable_propagators_for_constraints(std::span<const ConstraintID> constraint_ids) -> std::size_t
{
    // Plural, and deliberately so: a per-constraint entry point would have to
    // scan every propagator per call, and a presolver disabling m donors would
    // then pay O(m * propagators). Mark the constraint indices first, then make
    // one pass.
    vector<uint8_t> wanted(_imp->constraint_ids.size(), 0);
    for (const auto & constraint_id : constraint_ids)
        if (auto it = _imp->constraint_index_of_id.find(constraint_id); it != _imp->constraint_index_of_id.end())
            wanted[it->second] = 1;

    std::size_t disabled = 0;
    for (std::size_t p = 0; p < _imp->propagator_constraint_index.size(); ++p)
        if (wanted[_imp->propagator_constraint_index[p]] && ! _imp->permanently_disabled[p]) {
            _imp->permanently_disabled[p] = 1;
            ++_imp->permanently_disabled_count;
            ++disabled;
        }

    return disabled;
}

auto Propagators::install_initialiser(InitialisationFunction && f, InitialiserPriority priority) -> void
{
    _imp->initialisation_functions_by_priority[to_underlying(priority)].push_back(Imp::Initialiser{move(f), _imp->installing_constraint});
}

auto Propagators::set_installing_constraint(const optional<ConstraintID> & constraint_id) -> void
{
    _imp->installing_constraint = constraint_id;
}

auto Propagators::initialise(State & state, ProofLogger * const logger) -> bool
{
    // Sweep the buckets in priority order until every one has been run to its
    // end. The repeat matters because running an initialiser can install more
    // of them --- including into a bucket this sweep has already passed --- and
    // an initialiser that never runs is a silent hole in a proof rather than a
    // visible failure.
    //
    // Priority ordering holds within a round, which is all it can: an
    // initialiser installed after an earlier-priority one has already run
    // cannot be made to precede it.
    bool anything_left = true;
    while (anything_left) {
        anything_left = false;

        for (std::size_t priority = 0; priority < number_of_initialiser_priorities; ++priority) {
            // By index, and re-reading the size: the bucket can grow underneath
            // this loop.
            while (_imp->initialisers_already_run[priority] < _imp->initialisation_functions_by_priority[priority].size()) {
                auto & [f, constraint_id] = _imp->initialisation_functions_by_priority[priority][_imp->initialisers_already_run[priority]];
                ++_imp->initialisers_already_run[priority];
                anything_left = true;

                // Copied, since the bucket can be reallocated while f runs.
                auto owner = constraint_id;
                ProofLogger::ReasoningForConstraint reasoning{logger, owner ? &*owner : nullptr};
                try {
                    // As in propagate(): with no logger, run the lean tracker.
                    if (logger) {
                        EagerProofLoggingInferenceTracker inf(state);
                        f(state, inf, logger);
                    }
                    else {
                        SimpleInferenceTracker inf(state);
                        f(state, inf, logger);
                    }
                }
                catch (const TrackedPropagationFailed &) {
                    return false;
                }
            }
        }
    }

    return true;
}

auto gcs::innards::idempotent_claim_checker_enabled() -> bool
{
    static const bool enabled = nullptr != std::getenv("GCS_CHECK_IDEMPOTENT_CLAIMS");
    return enabled;
}

auto Propagators::propagate(const Literals & guesses, State & state, ProofLogger * const logger, atomic<bool> * optional_abort_flag) const -> bool
{
    // Test-mode net for EnableButIdempotent (see propagators-fwd.hh): re-run
    // every honoured claim immediately and abort if it infers anything or
    // contradicts. Read once per process, by the first propagate(); see
    // idempotent_claim_checker_enabled().
    // GCC 15 false positive: this is read below, but only from inside the
    // generic lambda `run`. A static local is not captured, so the read is not
    // a capture; and the read that is there lives in a lambda body that is
    // still an uninstantiated template when the enclosing function's scope
    // pops, which is where -Wunused-but-set-variable is decided. Making the
    // variable non-static, or making `run` non-generic, silences it either way
    // -- neither of which is a change worth making for a diagnostic.
    // Cf. https://gcc.gnu.org/bugzilla/show_bug.cgi?id=96400. Clang does not warn.
#if defined(__GNUC__) && ! defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
    static const bool check_idempotent_claims = idempotent_claim_checker_enabled();
#if defined(__GNUC__) && ! defined(__clang__)
#pragma GCC diagnostic pop
#endif

    auto enqueue_if_idle = [&](const int p) {
        if (_imp->lookup[p] >= _imp->enqueued_end && _imp->lookup[p] < _imp->idle_end) {
            auto being_swapped_item = _imp->queue[_imp->enqueued_end];
            swap(_imp->queue[_imp->lookup[p]], _imp->queue[_imp->enqueued_end]);
            swap(_imp->lookup[p], _imp->lookup[being_swapped_item]);
            ++_imp->enqueued_end;
        }
    };

    // Wake whatever this inference wakes: the coarse triggers, and then any
    // refined watch whose literal it has newly entailed.
    //
    // HonourClaims picks the round-boundary variant. A run that claimed
    // idempotence must not be re-woken by an inference it had already seen
    // (everything recorded up to its run's end, its own inferences included), so
    // the replay passes true, with claim_protected flagging the claimants whose
    // runs ended after the inference being replayed -- and only when the round
    // produced claims at all, the claim-free path being the hot one. It is a
    // template parameter so that the two variants can share one body without the
    // shared part becoming a call: this body runs once per inference, and
    // factoring just the watch loop out into a lambda they both call cost 1.1% of
    // tsp's instructions, the compiler declining to inline it into a function this
    // size. What this generates is what writing the body out twice generates.
    //
    // The claim gates the coarse triggers only. Every replay of an inference
    // fires watches, because a watch is a one-shot subscription and each
    // inference is replayed exactly once: a fire skipped here is a wake lost for
    // good rather than merely deferred. Waking a claimant through its own watch
    // costs it a re-run it may not need; not waking it silently drops pruning,
    // which is the far worse trade and is invisible in everything but the node
    // count (issue #889).
    //
    // A watch is only tested when the current inference granularity is in its
    // trigger_mask -- e.g. an `x==v` watch is skipped on a mere bound move, since
    // x==v can only become true when x is instantiated. This gates the entailment
    // test; the firing of a watch outside its mask would be a no-op
    // anyway (the literal cannot have changed status), so this is
    // semantics-preserving.
    auto requeue_honouring = [&]<bool HonourClaims_>(const SimpleIntegerVariableID & v, const Inference inf) {
        if (v.index < _imp->iv_triggers.size())
            for (auto & [p, mask] : _imp->iv_triggers[v.index].ids_and_masks)
                if ((mask & (1 << to_underlying(inf))) && (! HonourClaims_ || ! _imp->claim_protected[p]))
                    enqueue_if_idle(p);

        // Fire any watch whose literal is now entailed, delivering the payload to
        // its owner and consuming the watch.
        if (v.index < _imp->refined_watches_by_var.size()) {
            const auto inf_bit = 1u << to_underlying(inf);
            auto & watches = _imp->refined_watches_by_var[v.index];
            for (std::size_t i = 0; i < watches.size();) {
                if ((watches[i].trigger_mask & inf_bit) && state.literal_is_entailed(watches[i].literal)) {
                    const auto fired = watches[i];
                    if (_imp->inbox_by_propagator[fired.owner].empty())
                        _imp->pending_inbox_owners.push_back(fired.owner);
                    _imp->inbox_by_propagator[fired.owner].push_back(fired.payload);
                    enqueue_if_idle(fired.owner);
                    _imp->refined_watch_edit_trail.push_back({WatchEditOp::Removed, v.index, fired});
                    watches[i] = watches.back();
                    watches.pop_back();
                }
                else
                    ++i;
            }
        }
    };

    // The same wake for a model that has armed no refined watch at all: the coarse
    // triggers and nothing else, with no firing block and no test of the watch index.
    //
    // A separate body rather than an `if constexpr (AnyWatches_)` inside the one
    // above, which is what issue #895 proposed and what was tried first. Giving the
    // shared body a second template parameter also changes what the compiler does
    // with the watch-carrying instantiations, and on the one benchmark here that
    // arms watches that cost more than the hoist saved. Written out separately, a
    // model with watches goes on executing the body it executed before, instruction
    // for instruction, and only the watchless path is new code.
    auto requeue_coarse_only = [&]<bool HonourClaims_>(const SimpleIntegerVariableID & v, const Inference inf) {
        if (v.index < _imp->iv_triggers.size())
            for (auto & [p, mask] : _imp->iv_triggers[v.index].ids_and_masks)
                if ((mask & (1 << to_underlying(inf))) && (! HonourClaims_ || ! _imp->claim_protected[p]))
                    enqueue_if_idle(p);
    };

    auto requeue = [&](const SimpleIntegerVariableID & v, const Inference inf) { requeue_honouring.template operator()<false>(v, inf); };

    auto requeue_unless_already_seen = [&](const SimpleIntegerVariableID & v, const Inference inf) {
        requeue_honouring.template operator()<true>(v, inf);
    };

    // A contradiction or an abort ends a round without replaying it, so a
    // previous propagate() call may have left stale claims behind. The
    // claim_protected flags need no such clearing: they are nonzero only
    // within the boundary-replay block itself, which always clears them
    // before running anything. Just make sure the scratch is big enough.
    _imp->idempotent_run_claims.clear();
    if (_imp->claim_protected.size() < _imp->propagation_functions.size())
        _imp->claim_protected.resize(_imp->propagation_functions.size(), 0);

    _imp->inbox_by_propagator.resize(_imp->propagation_functions.size());

    // Snapshot the refined-watch edit trail BEFORE any firing this call. The guess
    // first pass below can already fire and consume watches, so the snapshot must
    // precede it; otherwise those consumes fall below the snapshot and are never
    // undone, corrupting the watch state across sibling branches. On backtrack we
    // replay our own trail in reverse here (State runs an epoch's callbacks in
    // registration order, which would compose per-edit undos incorrectly), undoing
    // exactly the edits made during this propagate(). Install-time base watches are
    // registered before search and so sit below every snapshot and persist.
    auto refined_trail_start = _imp->refined_watch_edit_trail.size();
    auto watch_state_trail_start = _imp->watch_state_trail.size();
    state.on_backtrack([&, refined_trail_start, watch_state_trail_start]() {
        while (_imp->refined_watch_edit_trail.size() > refined_trail_start) {
            const auto & e = _imp->refined_watch_edit_trail.back();
            auto & watches = _imp->refined_watches_by_var[e.var_index];
            if (e.op == WatchEditOp::Added) {
                // Search from the back (#1394). Edits are undone in reverse, and an
                // Added watch was push_back()ed, so unless a later swap-remove moved
                // it, it is still near the back; on a long list (the learned-nogood
                // store's) a search from the front scanned thousands of watches per
                // undo. Watch ids are unique, so either direction finds the same
                // element and leaves the same vector.
                for (std::size_t i = watches.size(); i-- > 0;)
                    if (watches[i].id == e.watch.id) {
                        watches[i] = watches.back();
                        watches.pop_back();
                        break;
                    }
            }
            else
                watches.push_back(e.watch);
            _imp->refined_watch_edit_trail.pop_back();
        }
        // Restore the per-propagator backtrackable scratch in lockstep, so any
        // bookkeeping a propagator kept in it (e.g. its watched positions) matches
        // the watches just restored above.
        while (_imp->watch_state_trail.size() > watch_state_trail_start) {
            const auto & e = _imp->watch_state_trail.back();
            _imp->watch_state_by_propagator[e.owner][e.key] = e.old_value;
            _imp->watch_state_trail.pop_back();
        }
    });

    if (guesses.empty()) {
        // On the first pass, walk propagators in registration order. The queue runs
        // oldest-first, so push them forwards. Permanently disabled propagators
        // (disable_propagators_for_constraint) go to the tail instead, past
        // idle_end, which is the same place a DisableUntilBacktrack swap puts
        // one --- so they are neither run now nor woken later --- except that
        // this boundary is not restored by anything, which is the whole point.
        _imp->queue.resize(_imp->propagation_functions.size());
        _imp->lookup.resize(_imp->propagation_functions.size());
        int enabled_end = 0;
        for (unsigned i = 0; i != _imp->propagation_functions.size(); ++i)
            if (! _imp->permanently_disabled[i]) {
                _imp->queue[enabled_end] = i;
                _imp->lookup[i] = enabled_end;
                ++enabled_end;
            }
        if (0 != _imp->permanently_disabled_count) {
            int at = enabled_end;
            for (unsigned i = 0; i != _imp->propagation_functions.size(); ++i)
                if (_imp->permanently_disabled[i]) {
                    _imp->queue[at] = i;
                    _imp->lookup[i] = at;
                    ++at;
                }
        }

        _imp->enqueued_begin = 0;
        _imp->enqueued_end = enabled_end;
        _imp->idle_end = enabled_end;
    }
    else {
        // Seed the queue from every supplied guess. A propagator already enqueued by an
        // earlier guess is skipped by the bookkeeping inside requeue, so guesses sharing
        // a variable do not double-enqueue.
        _imp->enqueued_begin = 0;
        _imp->enqueued_end = 0;
        for (const auto & lit : guesses) {
            overloaded{
                [&](const TrueLiteral &) {},  //
                [&](const FalseLiteral &) {}, //
                [&](const IntegerVariableCondition & cond) {
                    overloaded{
                        [&](const SimpleIntegerVariableID & var) {
                            // trigger all propagators on this var, even if we might not actually
                            // have instantiated it. bit ugly but easier than tracking.
                            requeue(var, Inference::Instantiated);
                        },                                                                                                  //
                        [&](const ConstantIntegerVariableID &) {},                                                          //
                        [&](const ViewOfIntegerVariableID & var) { requeue(var.actual_variable, Inference::Instantiated); } //
                    }
                        .visit(cond.var);
                } //
            }
                .visit(lit);
        }
    }

    auto orig_idle_end = _imp->idle_end;
    state.on_backtrack([&, orig_idle_end = orig_idle_end]() { _imp->idle_end = orig_idle_end; });

    // The round boundary's replay, for a model whose watch index is empty: the
    // coarse triggers alone, with no firing block and no test of an index with
    // nothing in it.
    //
    // Written here rather than inside run(), and taking the tracker as a parameter
    // rather than capturing it, because where this sits is worth instructions: with
    // run() owning the closure, the code around the propagator dispatch grew enough
    // to eat a third of what the hoist saved on tsp and all of it on qap. Whether it
    // is then inlined is left to the compiler, which does inline it -- the call
    // would be once per round boundary, not once per inference, so it is not worth
    // pinning either way.
    //
    // The claims bookkeeping below is the same cursor walk as the one at the
    // boundary itself, and the two have to stay in step: what differs between them
    // is only which wake they call. Factoring the walk out and handing it the wake
    // to use is what was tried first, and it is what costs the instructions -- the
    // shared per-inference body then has to serve both, and the compiler's handling
    // of the watch-carrying instantiation changes with it.
    auto replay_inferences_of_watchless_model = [&](auto & tracker) {
        if (_imp->idempotent_run_claims.empty()) {
            for (const auto & [v, inf] : tracker.each_inference())
                requeue_coarse_only.template operator()<false>(v, inf);
        }
        else {
            for (const auto & c : _imp->idempotent_run_claims)
                _imp->claim_protected[c.propagator_id] = 1;
            auto claim = _imp->idempotent_run_claims.begin();
            const auto claims_end = _imp->idempotent_run_claims.end();
            std::size_t inference_index = 0;
            for (const auto & [v, inf] : tracker.each_inference()) {
                while (claim != claims_end && claim->end_inference_index <= inference_index) {
                    _imp->claim_protected[claim->propagator_id] = 0;
                    ++claim;
                }
                requeue_coarse_only.template operator()<true>(v, inf);
                ++inference_index;
            }
            for (; claim != claims_end; ++claim)
                _imp->claim_protected[claim->propagator_id] = 0;
            _imp->idempotent_run_claims.clear();
        }
    };

    // The loop body is identical for either tracker (it only uses the shared base
    // interface plus the dual-overloaded propagation-function call), so run it on a
    // generic lambda. With no logger we use the lean SimpleInferenceTracker, whose
    // proofs-off path carries no reason snapshotting or proof-logging code.
    auto run = [&](auto & tracker) -> bool {
        bool contradiction = false;
        _imp->to_disable.clear();
        while (! contradiction) {
            if (_imp->enqueued_begin == _imp->enqueued_end) {
                // The ready queue has drained. Retire any propagators that asked to be
                // disabled this round -- deferred to here, where the just-propagated
                // prefix [0, enqueued_begin) and the idle tail form one contiguous
                // [0, idle_end) block, so each swap-to-disabled has a valid target even
                // when the idle region emptied mid-round. lookup[] is kept current by
                // the swaps, so processing order does not matter.
                for (auto disable_id : _imp->to_disable) {
                    --_imp->idle_end;
                    auto being_swapped_item = _imp->queue[_imp->idle_end];
                    swap(_imp->queue[_imp->lookup[disable_id]], _imp->queue[_imp->idle_end]);
                    swap(_imp->lookup[disable_id], _imp->lookup[being_swapped_item]);
                }
                _imp->to_disable.clear();

                // Fold the propagated prefix back into the idle region and wake the
                // propagators triggered by this round's inferences. each_inference() yields
                // oldest-first, so propagators are requeued in the order their triggers
                // occurred -- keeping the queue properly FIFO (the drain is already FIFO).
                // An inference must not re-wake a claiming propagator whose run ended
                // after it was recorded: that propagator had already seen it (the store
                // applies inferences immediately, and its claim says re-running against
                // what it saw infers nothing). Runs are serial, so the claims are
                // ordered by end index, and a single cursor un-protects each claimant
                // as the replay passes its run's end. (This can delay work by a round
                // relative to the unclaimed engine: a re-woken run there sees, for
                // free, changes made after the wake it was requeued by, where the
                // claiming engine waits for those changes to wake it at the next
                // boundary. Both reach the same per-node fixpoint -- propagators are
                // monotone, so the fixpoint is unique and the search tree identical --
                // but inference attribution, and hence proof lines, the total and
                // effectful propagation counts, can differ in either direction.)
                //
                // Which replay to walk them with is decided here, once per boundary.
                // A model that has armed no refined watch at all -- most models, and
                // five of the six in benchmarking.md -- takes a body with no firing
                // block in it, rather than testing an index that will never have
                // anything in it once for every inference of every round (#895).
                //
                // The question is asked at every boundary rather than once per
                // propagate(), because a propagator can arm the model's first watch
                // in one round and need it fired at the next boundary of the same
                // call. Within one replay the answer cannot go stale: only a
                // propagator arms a watch, from Triggers::refined at install or
                // ctx.watch while propagating, and no propagator runs between the
                // start of a replay and its end. That is a temporal fact about the
                // hottest loop in the solver, though, and what rests on it is a
                // watch armed on a variable the replay has already walked past: it
                // would never be offered the inference that entails it, and a watch
                // is a one-shot subscription replayed exactly once, so never offered
                // it again. That costs pruning and nothing else, so it fails no test
                // and shows up only in a node count -- which is how the wake loss in
                // issue #889 stayed hidden. So the watchless path checks its
                // assumption instead of asserting it in a comment. The check is on
                // this side of the branch only: a model that does have watches is
                // not relying on the answer, and pays nothing for the question.
                _imp->enqueued_begin = 0;
                _imp->enqueued_end = 0;
                if (_imp->refined_watches_by_var.empty()) {
                    replay_inferences_of_watchless_model(tracker);
                    if (! _imp->refined_watches_by_var.empty()) [[unlikely]]
                        throw UnexpectedException{"the refined watch index grew during a round boundary's inference replay"};
                }
                else if (_imp->idempotent_run_claims.empty()) {
                    for (const auto & [v, inf] : tracker.each_inference())
                        requeue(v, inf);
                }
                else {
                    for (const auto & c : _imp->idempotent_run_claims)
                        _imp->claim_protected[c.propagator_id] = 1;
                    auto claim = _imp->idempotent_run_claims.begin();
                    const auto claims_end = _imp->idempotent_run_claims.end();
                    std::size_t inference_index = 0;
                    for (const auto & [v, inf] : tracker.each_inference()) {
                        while (claim != claims_end && claim->end_inference_index <= inference_index) {
                            _imp->claim_protected[claim->propagator_id] = 0;
                            ++claim;
                        }
                        requeue_unless_already_seen(v, inf);
                        ++inference_index;
                    }
                    for (; claim != claims_end; ++claim)
                        _imp->claim_protected[claim->propagator_id] = 0;
                    _imp->idempotent_run_claims.clear();
                }
                tracker.reset();
            }

            if (_imp->enqueued_begin == _imp->enqueued_end)
                break;

            int propagator_id = _imp->queue[_imp->enqueued_begin++];
            // A propagator disabled between two propagate() calls can still be
            // sitting inside the enqueued region of a queue built before the
            // disable; the partition above only takes effect at the next
            // rebuild. Skipping it here means disable_propagators_for_constraint
            // takes effect immediately whenever it is called, at the cost of one
            // predictable branch that is not even reached unless something has
            // been disabled.
            if (0 != _imp->permanently_disabled_count && _imp->permanently_disabled[propagator_id]) [[unlikely]]
                continue;
            try {
                ++_imp->total_propagations;
                if (_imp->propagator_stats_wanted) [[unlikely]]
                    ++_imp->calls_by_propagator[propagator_id];
                // Not timing is a null pointer here, so the ordinary path pays a
                // branch on it and nothing else.
                TimedPropagatorRun timed{
                    _imp->propagator_stats_wanted == PropagatorStatsWanted::Time ? &_imp->nanos_by_propagator[propagator_id] : nullptr};
                tracker.begin_propagator_run();
                RefinedWatchContext watches{*_imp, propagator_id, _imp->inbox_by_propagator[propagator_id]};
                ProofLogger::ReasoningForConstraint reasoning{logger, &_imp->constraint_ids[_imp->propagator_constraint_index[propagator_id]]};
                auto propagator_state = _imp->propagation_functions[propagator_id](state, tracker, logger, watches);
                // The fired set has now been delivered; clear it so that, if this
                // propagator is woken again later in this fixpoint, it sees only the
                // payloads that fired since.
                _imp->inbox_by_propagator[propagator_id].clear();
                if (tracker.contradicted()) {
                    // A propagator that opted into the non-throwing failure path
                    // (infer_*_or_stop) signals contradiction with this flag rather
                    // than by unwinding; throwing propagators are caught below.
                    contradiction = true;
                    ++_imp->contradicting_propagations;
                    if (_imp->propagator_stats_wanted) [[unlikely]]
                        ++_imp->contradictions_by_propagator[propagator_id];
                    // Attribute the conflict to observers here too: many constraints
                    // contradict via the non-throwing path, and if only the throwing
                    // catch below notified, a weighting heuristic would never see
                    // those conflicts and its weights would never update.
                    for (auto & observer : _imp->conflict_observers)
                        observer->note_conflict(_imp->propagator_constraint_index[propagator_id], _imp->propagator_scope[propagator_id],
                            tracker.last_contradiction_reason(), state);
                }
                else {
                    if (tracker.did_anything_since_last_call_by_propagation_queue()) {
                        ++_imp->effectful_propagations;
                        if (_imp->propagator_stats_wanted) [[unlikely]]
                            ++_imp->effectful_by_propagator[propagator_id];
                    }
                    switch (propagator_state) {
                    case PropagatorState::Enable: break;
                    case PropagatorState::EnableButIdempotent:
                        // An ignored claim (aliased trigger scope, see install)
                        // just behaves like Enable. Every other claiming run is
                        // recorded, even one that inferred nothing: the record
                        // protects the claimant from being re-woken by anything
                        // it had already seen, and a no-op run saw everything
                        // recorded so far just the same. A run that ended before
                        // the round's first inference has nothing to be
                        // protected from, though, and leaving it out keeps the
                        // boundary replay on its claim-free fast path in rounds
                        // where the claimants all came up empty early.
                        if (! _imp->idempotence_claims_ignored[propagator_id]) {
                            if (check_idempotent_claims) [[unlikely]] {
                                RefinedWatchContext recheck_watches{*_imp, propagator_id, {}};
                                recheck_idempotence_claim_or_throw(_imp->propagation_functions[propagator_id], state, tracker, logger,
                                    recheck_watches, _imp->constraint_ids[_imp->propagator_constraint_index[propagator_id]]);
                            }
                            if (const auto seen = tracker.count_inferences(); 0 != seen)
                                _imp->idempotent_run_claims.emplace_back(seen, propagator_id);
                        }
                        break;
                    case PropagatorState::DisableUntilBacktrack: _imp->to_disable.push_back(propagator_id); break;
                    }
                }
            }
            catch (const TrackedPropagationFailed &) {
                contradiction = true;
                ++_imp->contradicting_propagations;
                if (_imp->propagator_stats_wanted) [[unlikely]]
                    ++_imp->contradictions_by_propagator[propagator_id];
                // Exactly one propagator contradiction ends each propagate(), so this
                // fires at most once per call. Non-propagator contradiction paths
                // (initialisers, the objective bound) never reach here, so they are
                // not attributed to any constraint.
                for (auto & observer : _imp->conflict_observers)
                    observer->note_conflict(_imp->propagator_constraint_index[propagator_id], _imp->propagator_scope[propagator_id],
                        tracker.last_contradiction_reason(), state);
            }

            if (contradiction || (optional_abort_flag && optional_abort_flag->load()))
                break;
        }

        // Drop any fired payloads left undelivered (e.g. a propagator was woken but a
        // contradiction ended the loop before it ran); they must not leak into the next
        // propagate(). In the normal case each propagator already cleared its own.
        for (auto owner : _imp->pending_inbox_owners)
            _imp->inbox_by_propagator[owner].clear();
        _imp->pending_inbox_owners.clear();

        return ! contradiction;
    };

    if (logger) {
        EagerProofLoggingInferenceTracker tracker{state};
        return run(tracker);
    }
    else {
        SimpleInferenceTracker tracker{state};
        return run(tracker);
    }
}

auto Propagators::fill_in_constraint_stats(Stats & stats) const -> void
{
    stats.n_propagators += _imp->propagation_functions.size();
    stats.propagations += _imp->total_propagations;
    stats.effectful_propagations += _imp->effectful_propagations;
    stats.contradicting_propagations += _imp->contradicting_propagations;
    for (const auto & ignored : _imp->idempotence_claims_ignored)
        stats.idempotence_downgrades += ignored;

    // The per-constraint-type block is registered only when it was asked for,
    // rather than always and empty: an unasked-for component has not done
    // nothing, it has not run, and a line on every solve saying which
    // environment variable to set is noise rather than a finding.
    if (! _imp->propagator_stats_wanted)
        return;

    // Group by type, and count the distinct constraints behind each group ---
    // a parent and a child constraint share one ConstraintID but have different
    // types, so a constraint can legitimately be counted under two of them.
    const auto unknown_type = _imp->constraint_type_names.size();
    vector<PropagatorCallStats::Row> rows(unknown_type + 1);
    vector<set<int>> constraints_per_type(rows.size());
    for (const auto & [index, name] : enumerate(_imp->constraint_type_names))
        rows[index].type = name;
    // A propagator installed on the raw Propagators, rather than by a Constraint
    // going through Constraint::install(), is labelled by nothing. AutoTable is the
    // one today: it installs a presolver-derived propagator under
    // CurrentlyUnnamedConstraint, having no posted-constraint identity to use. (The
    // learned-nogoods store is *not* an example, though it looks like one: Nogoods is
    // a Constraint with its own constraint_type(), and solve.cc installs it the
    // ordinary way, so it gets a `nogoods` row.)
    rows[unknown_type].type = "unlabelled";

    for (std::size_t p = 0; p != _imp->propagation_functions.size(); ++p) {
        const auto type = -1 == _imp->propagator_type_index[p] ? unknown_type : static_cast<std::size_t>(_imp->propagator_type_index[p]);
        auto & row = rows[type];
        ++row.propagators;
        row.calls += _imp->calls_by_propagator[p];
        row.effectful += _imp->effectful_by_propagator[p];
        row.contradictions += _imp->contradictions_by_propagator[p];
        row.nanos += _imp->nanos_by_propagator[p];
        constraints_per_type[type].insert(_imp->propagator_constraint_index[p]);
    }
    for (const auto & [index, constraints] : enumerate(constraints_per_type))
        rows[index].constraints = constraints.size();

    std::erase_if(rows, [](const auto & row) { return 0 == row.propagators; });
    // Busiest first, by calls and then by name, so that the summary line can
    // just take the front row and two runs of the same model list their rows in
    // the same order.
    sort(rows, [](const auto & a, const auto & b) { return a.calls != b.calls ? a.calls > b.calls : a.type < b.type; });

    stats.add_component(make_shared<PropagatorCallStats>(move(rows), PropagatorStatsWanted::Time == *_imp->propagator_stats_wanted));
}

auto Propagators::add_component_stats(std::shared_ptr<const ComponentStats> component) -> void
{
    _imp->stats->add_component(move(component));
}

auto Propagators::report(StatsNote note) -> void
{
    _imp->stats->report(move(note));
}

auto Propagators::trigger_on_change(IntegerVariableID var, int t) -> void
{
    overloaded{
        [&](const SimpleIntegerVariableID & v) {
            if (_imp->iv_triggers.size() <= v.index)
                _imp->iv_triggers.resize(v.index + 1);
            _imp->iv_triggers[v.index].ids_and_masks.emplace_back(t,
                (1 << to_underlying(Inference::InteriorValuesChanged)) | (1 << to_underlying(Inference::BoundsChanged)) |
                    (1 << to_underlying(Inference::Instantiated)));
        },                                                                                   //
        [&](const ViewOfIntegerVariableID & v) { trigger_on_change(v.actual_variable, t); }, //
        [&](const ConstantIntegerVariableID &) {}                                            //
    }
        .visit(var);
}

auto Propagators::trigger_on_bounds(IntegerVariableID var, int t) -> void
{
    overloaded{
        [&](const SimpleIntegerVariableID & v) {
            if (_imp->iv_triggers.size() <= v.index)
                _imp->iv_triggers.resize(v.index + 1);
            _imp->iv_triggers[v.index].ids_and_masks.emplace_back(
                t, (1 << to_underlying(Inference::BoundsChanged)) | (1 << to_underlying(Inference::Instantiated)));
        },                                                                                   //
        [&](const ViewOfIntegerVariableID & v) { trigger_on_bounds(v.actual_variable, t); }, //
        [&](const ConstantIntegerVariableID &) {}                                            //
    }
        .visit(var);
}

auto Propagators::trigger_on_instantiated(IntegerVariableID var, int t) -> void
{
    overloaded{
        [&](const SimpleIntegerVariableID & v) {
            if (_imp->iv_triggers.size() <= v.index)
                _imp->iv_triggers.resize(v.index + 1);
            _imp->iv_triggers[v.index].ids_and_masks.emplace_back(t, (1 << to_underlying(Inference::Instantiated)));
        },                                                                                         //
        [&](const ViewOfIntegerVariableID & v) { trigger_on_instantiated(v.actual_variable, t); }, //
        [&](const ConstantIntegerVariableID &) {}                                                  //
    }
        .visit(var);
}

auto Propagators::increase_degree(IntegerVariableID var) -> void
{
    overloaded{
        [&](const SimpleIntegerVariableID & v) {
            if (_imp->degrees.size() < v.index + 1)
                _imp->degrees.resize(v.index + 1);
            ++_imp->degrees[v.index];
        },                                                                              //
        [&](const ViewOfIntegerVariableID & v) { increase_degree(v.actual_variable); }, //
        [&](const ConstantIntegerVariableID &) {}                                       //
    }
        .visit(var);
}

auto Propagators::degree_of(IntegerVariableID var) const -> long
{
    return overloaded{
        [&](const SimpleIntegerVariableID & v) -> long {
            if (v.index >= _imp->degrees.size())
                return 0;
            else
                return _imp->degrees[v.index];
        },                                                                                       //
        [&](const ViewOfIntegerVariableID & v) -> long { return degree_of(v.actual_variable); }, //
        [&](const ConstantIntegerVariableID &) -> long { return 0; }                             //
    }
        .visit(var);
}

auto Propagators::number_of_constraints() const -> std::size_t
{
    return _imp->constraint_ids.size();
}

auto Propagators::number_of_propagators() const -> std::size_t
{
    return _imp->propagation_functions.size();
}

auto Propagators::note_propagator_types(std::size_t first_propagator, const string & constraint_type) -> void
{
    // Installation is serial, so [first_propagator, end) is exactly what this
    // constraint and its children installed. Anything in there already labelled
    // is a child's, which has its own type and keeps it; look before interning,
    // so that a constraint which installed nothing but a child does not put a
    // name in the table that no row will ever be grouped under.
    const auto end = _imp->propagator_type_index.size();
    auto unlabelled = first_propagator;
    while (unlabelled < end && -1 != _imp->propagator_type_index[unlabelled])
        ++unlabelled;
    if (unlabelled == end)
        return;

    auto found = std::ranges::find(_imp->constraint_type_names, constraint_type);
    if (found == _imp->constraint_type_names.end()) {
        _imp->constraint_type_names.push_back(constraint_type);
        found = _imp->constraint_type_names.end() - 1;
    }
    const auto type_index = static_cast<int>(found - _imp->constraint_type_names.begin());

    for (auto p = unlabelled; p != end; ++p)
        if (-1 == _imp->propagator_type_index[p])
            _imp->propagator_type_index[p] = type_index;
}

auto Propagators::constraint_index_of_propagator(int propagator_id) const -> int
{
    return _imp->propagator_constraint_index[propagator_id];
}

auto Propagators::constraint_id_for_index(int constraint_index) const -> const ConstraintID &
{
    return _imp->constraint_ids[constraint_index];
}

auto Propagators::scope_of_propagator(int propagator_id) const -> const vector<SimpleIntegerVariableID> &
{
    return _imp->propagator_scope[propagator_id];
}

auto Propagators::constraint_indices_of_variable(SimpleIntegerVariableID var) const -> const vector<int> &
{
    if (var.index >= _imp->var_constraint_indices.size()) {
        static const vector<int> none;
        return none;
    }
    return _imp->var_constraint_indices[var.index];
}

auto Propagators::scope_of_constraint(int constraint_index) const -> const vector<SimpleIntegerVariableID> &
{
    return _imp->constraint_scope[constraint_index];
}

auto Propagators::analyse_optional_interior_pruning_by_pair() const -> vector<optional<OptionalInteriorPruningVerdict>>
{
    const auto & pairs = _imp->optional_interior_prunings;

    // For each variable, up to two distinct constraints that its holes affect.
    // Two are all that is ever needed: a pair wants an observer other than its
    // own constraint, and of two distinct observers at most one can be that.
    struct Observers
    {
        int first = -1, second = -1;
    };
    vector<Observers> observers;
    auto add_observer = [&](const SimpleIntegerVariableID & var, int constraint_index) -> bool {
        if (observers.size() <= var.index)
            observers.resize(var.index + 1);
        auto & r = observers[var.index];
        if (r.first == -1) {
            r.first = constraint_index;
            return true;
        }
        if (r.first != constraint_index && r.second == -1) {
            r.second = constraint_index;
            return true;
        }
        return false;
    };
    auto observer_other_than = [&](const SimpleIntegerVariableID & var, int constraint_index) -> optional<int> {
        if (observers.size() <= var.index)
            return nullopt;
        const auto & r = observers[var.index];
        if (r.first != -1 && r.first != constraint_index)
            return r.first;
        if (r.second != -1 && r.second != constraint_index)
            return r.second;
        return nullopt;
    };

    // A pair is live unless something (a presolver, say) has retired its
    // propagator.
    vector<uint8_t> in_a_pair(_imp->propagation_functions.size(), 0);
    vector<uint8_t> live(pairs.size(), 0);
    for (const auto & [k, entry] : enumerate(pairs)) {
        in_a_pair[entry.id] = 1;
        live[k] = ! _imp->permanently_disabled[entry.id];
    }

    // The sources: everything that always runs. That is every live propagator
    // outside a pair, and the fallback of every live pair, whether or not it is
    // the one currently chosen --- counting it either way is what keeps
    // switching a pruning on from ever taking an observer away.
    for (std::size_t p = 0; p < _imp->propagation_functions.size(); ++p)
        if (! in_a_pair[p] && ! _imp->permanently_disabled[p])
            for (const auto & v : _imp->propagator_hole_sensitivity[p])
                add_observer(v, _imp->propagator_constraint_index[p]);
    for (const auto & [k, entry] : enumerate(pairs))
        if (live[k])
            for (const auto & v : entry.fallback.hole_sensitivity)
                add_observer(v, entry.constraint_index);

    // Then the least fixpoint: a pruning is needed once a hole in a target
    // would affect some other constraint, and from then on its own sensitivity
    // counts, which may reach further pairs.
    vector<vector<int>> pairs_targeting;
    for (const auto & [k, entry] : enumerate(pairs))
        if (live[k])
            for (const auto & t : entry.targets) {
                if (pairs_targeting.size() <= t.index)
                    pairs_targeting.resize(t.index + 1);
                pairs_targeting[t.index].push_back(k);
            }

    vector<uint8_t> needed(pairs.size(), 0);
    vector<int> observed_by(pairs.size(), -1);
    vector<SimpleIntegerVariableID> newly_observed;
    auto consider = [&](std::size_t k) {
        if (needed[k] || ! live[k])
            return;
        const auto & entry = pairs[k];
        for (const auto & t : entry.targets)
            if (auto observer = observer_other_than(t, entry.constraint_index)) {
                needed[k] = 1;
                observed_by[k] = *observer;
                for (const auto & v : entry.pruning.hole_sensitivity)
                    if (add_observer(v, entry.constraint_index))
                        newly_observed.push_back(v);
                return;
            }
    };

    for (std::size_t k = 0; k < pairs.size(); ++k)
        consider(k);
    while (! newly_observed.empty()) {
        auto v = newly_observed.back();
        newly_observed.pop_back();
        if (v.index < pairs_targeting.size())
            for (auto k : pairs_targeting[v.index])
                consider(k);
    }

    vector<optional<OptionalInteriorPruningVerdict>> result(pairs.size());
    for (const auto & [k, entry] : enumerate(pairs))
        if (live[k])
            result[k] = OptionalInteriorPruningVerdict{.constraint_id = _imp->constraint_ids[entry.constraint_index],
                .targets = entry.targets,
                .needed = 0 != needed[k],
                .observed_by = observed_by[k] >= 0 ? optional<ConstraintID>{_imp->constraint_ids[observed_by[k]]} : nullopt};
    return result;
}

auto Propagators::analyse_optional_interior_pruning() const -> vector<OptionalInteriorPruningVerdict>
{
    vector<OptionalInteriorPruningVerdict> result;
    for (auto & verdict : analyse_optional_interior_pruning_by_pair())
        if (verdict)
            result.push_back(move(*verdict));
    return result;
}

auto Propagators::choose_optional_interior_pruning() -> vector<OptionalInteriorPruningVerdict>
{
    vector<OptionalInteriorPruningVerdict> result;
    std::size_t kept = 0;
    auto by_pair = analyse_optional_interior_pruning_by_pair();
    for (std::size_t k = 0; k < by_pair.size(); ++k) {
        auto & verdict = by_pair[k];
        if (! verdict)
            continue;

        // Switching a pair swaps which member its slot runs, whose trigger
        // entries are live, and whose idempotence verdict applies.
        auto & entry = _imp->optional_interior_prunings[k];
        if (verdict->needed != entry.pruning_live) {
            std::swap(_imp->propagation_functions[entry.id], entry.stashed);
            entry.pruning_live = verdict->needed;
            const auto & live = entry.pruning_live ? entry.pruning : entry.fallback;
            const auto & idle = entry.pruning_live ? entry.fallback : entry.pruning;
            for (const auto & t : idle.triggers)
                _imp->iv_triggers[t.var_index].ids_and_masks[t.position].second = 0;
            for (const auto & t : live.triggers)
                _imp->iv_triggers[t.var_index].ids_and_masks[t.position].second = t.mask;
            _imp->idempotence_claims_ignored[entry.id] = live.claims_ignored ? 1 : 0;
        }

        if (verdict->needed) {
            ++kept;
            report(StatsNote{.level = StatsLevel::Detailed,
                .component = "interior_pruning",
                .constraint = verdict->constraint_id,
                .text = "kept, because holes in what it prunes affect " + as_string(*verdict->observed_by)});
        }
        result.push_back(move(*verdict));
    }

    if (! result.empty())
        report(StatsNote{.level = StatsLevel::General,
            .component = "interior_pruning",
            .constraint = nullopt,
            .text = "switched " + std::to_string(result.size() - kept) + " of " + std::to_string(result.size()) +
                " optional interior prunings off, since nothing else is affected by the holes they would make"});

    return result;
}

auto Propagators::add_conflict_observer(ConflictObserver * observer) -> void
{
    _imp->conflict_observers.push_back(observer);
}

auto Propagators::conflict_observers() const -> const vector<ConflictObserver *> &
{
    return _imp->conflict_observers;
}
