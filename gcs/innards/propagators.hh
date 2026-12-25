#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROPAGATORS_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_PROPAGATORS_HH

#include <gcs/constraint.hh>
#include <gcs/expression.hh>
#include <gcs/extensional.hh>
#include <gcs/innards/inference_tracker-fwd.hh>
#include <gcs/innards/justification.hh>
#include <gcs/innards/literal.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators-fwd.hh>
#include <gcs/innards/reason.hh>
#include <gcs/innards/state.hh>
#include <gcs/lifetime.hh>
#include <gcs/problem.hh>
#include <gcs/stats.hh>

#include <any>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <span>
#include <type_traits>
#include <typeindex>
#include <utility>
#include <vector>

namespace gcs::innards
{
    class ConflictObserver;

    /**
     * \brief Back-channel through which a RefinedWatchContext registers refined
     * watches with the engine.
     *
     * Implemented by the Propagators internals. It exists so that
     * RefinedWatchContext — which appears in propagator function signatures, above
     * the Propagators class — can edit the watch index without depending on it.
     *
     * \ingroup Innards
     */
    class RefinedWatchSink
    {
    public:
        virtual ~RefinedWatchSink() = default;

        /**
         * \brief Arm a refined watch owned by the given propagator: when `literal`
         * next becomes entailed, append `payload` to that propagator's fired set and
         * wake it. Watches armed while propagating are restored on backtrack.
         */
        virtual auto add_refined_watch(int owner_propagator, const Literal & literal, std::uint32_t payload) -> void = 0;

        /**
         * \brief Whether the given propagator currently has any refined watch armed
         * on the given variable. Reads the (backtrack-consistent) watch index, so a
         * propagator can use it to recompute its watched set without keeping its own
         * state. \sa RefinedWatchContext::is_watching
         */
        [[nodiscard]] virtual auto is_watching(int owner_propagator, const IntegerVariableID & var) const -> bool = 0;

        /**
         * \brief Remove every refined watch owned by the given propagator, trailed so
         * backtrack restores them in lockstep with any watches re-armed afterwards.
         * \sa RefinedWatchContext::clear_watches
         */
        virtual auto clear_refined_watches(int owner_propagator) -> void = 0;

        /**
         * \brief Read this propagator's backtrackable scratch value for `key`, or 0
         * if never set. \sa RefinedWatchContext::watch_state
         */
        [[nodiscard]] virtual auto watch_state_get(int owner_propagator, std::uint32_t key) const -> std::uint64_t = 0;

        /**
         * \brief Set this propagator's backtrackable scratch value for `key`. The
         * write is trailed on the same per-propagate() trail as the watch edits and
         * undone on backtrack, so a propagator's own bookkeeping stays in lockstep
         * with its restored watches. \sa RefinedWatchContext::set_watch_state
         */
        virtual auto watch_state_set(int owner_propagator, std::uint32_t key, std::uint64_t value) -> void = 0;
    };

    /**
     * \brief The refined-watch context handed to a propagator each time it runs.
     *
     * A propagator that registers refined per-literal watches (rather than, or in
     * addition to, the coarse \ref Triggers) is told which of its watches fired
     * since it last ran, via the opaque payloads it chose at registration time, so
     * it can do work proportional to what changed instead of rescanning its state.
     * A watch is consumed when it fires; the propagator re-arms a replacement via
     * watch() if it still wants to hear about that literal.
     *
     * The context is forwarded only to propagators whose function accepts it (see
     * PropagationFunctionImpl), so propagators that use only the coarse \ref
     * Triggers are unaffected and see no overhead.
     *
     * \ingroup Innards
     */
    class RefinedWatchContext
    {
    private:
        RefinedWatchSink * _sink = nullptr;
        int _owner = -1;
        std::span<const std::uint32_t> _fired_payloads;

    public:
        RefinedWatchContext() = default;

        RefinedWatchContext(RefinedWatchSink & sink, int owner_propagator, std::span<const std::uint32_t> fired_payloads) :
            _sink(&sink), _owner(owner_propagator), _fired_payloads(fired_payloads)
        {
        }

        /**
         * \brief The payloads of this propagator's refined watches that fired
         * since it last ran, in no particular order.
         *
         * Empty for a propagator that uses only coarse triggers.
         */
        [[nodiscard]] auto fired_payloads() const -> std::span<const std::uint32_t>
        {
            return _fired_payloads;
        }

        /**
         * \brief Arm a refined watch: when `literal` next becomes entailed
         * (test_literal == DefinitelyTrue), this propagator is woken and handed
         * `payload` among its fired_payloads(). A watch registered while
         * propagating is restored on backtrack.
         */
        auto watch(const Literal & literal, std::uint32_t payload) const -> void
        {
            _sink->add_refined_watch(_owner, literal, payload);
        }

        /**
         * \brief Whether this propagator currently has any refined watch armed on
         * `var`. Lets a propagator recompute which variables it should watch each
         * time it runs, without tracking that set itself (which would have to be
         * kept consistent with backtracking); the watch index already is.
         */
        [[nodiscard]] auto is_watching(const IntegerVariableID & var) const -> bool
        {
            return _sink->is_watching(_owner, var);
        }

        /**
         * \brief Drop every refined watch this propagator currently has armed.
         *
         * For a propagator whose natural pattern is to recompute its whole watched
         * set each wake (rather than moving watches individually, like a
         * two-watched-literal clause): clear, then re-arm the fresh set with watch().
         * The removals are trailed like watch(), so backtrack restores exactly the
         * pre-wake watch set. Only variables in the propagator's declared scope (its
         * triggers and scope_only) are searched, so a propagator must watch only
         * variables it has declared in scope -- the intended usage in any case, and
         * what lets degree/adjacency see them. watch_state is independent and left
         * untouched; reset any of it the new watch set no longer matches.
         */
        auto clear_watches() const -> void
        {
            _sink->clear_refined_watches(_owner);
        }

        /**
         * \brief Read this propagator's backtrackable scratch value for `key` (0 if
         * never set). It is restored on backtrack in lockstep with the watches, so a
         * propagator can keep per-watch bookkeeping in it -- e.g. which two positions
         * of a clause it watches -- without having to make that bookkeeping
         * backtrack-consistent itself.
         */
        [[nodiscard]] auto watch_state(std::uint32_t key) const -> std::uint64_t
        {
            return _sink->watch_state_get(_owner, key);
        }

        /// \brief Set this propagator's backtrackable scratch value for `key`.
        auto set_watch_state(std::uint32_t key, std::uint64_t value) const -> void
        {
            _sink->watch_state_set(_owner, key, value);
        }
    };

    class PropagationFunctionImplBase
    {
    public:
        virtual ~PropagationFunctionImplBase() = default;

        PropagationFunctionImplBase() = default;
        PropagationFunctionImplBase(const PropagationFunctionImplBase &) = delete;
        PropagationFunctionImplBase(PropagationFunctionImplBase &&) = default;

        auto operator=(const PropagationFunctionImplBase &) -> PropagationFunctionImplBase & = delete;
        auto operator=(PropagationFunctionImplBase &&) -> PropagationFunctionImplBase & = default;

        [[nodiscard]] virtual auto operator()(const State & state, SimpleInferenceTracker & tracker, ProofLogger * const logger,
            const RefinedWatchContext & watches) -> PropagatorState = 0;
        [[nodiscard]] virtual auto operator()(const State & state, EagerProofLoggingInferenceTracker & tracker, ProofLogger * const logger,
            const RefinedWatchContext & watches) -> PropagatorState = 0;
    };

    template <typename Func_>
    class PropagationFunctionImpl : public PropagationFunctionImplBase
    {
    private:
        Func_ _f;

    public:
        PropagationFunctionImpl(Func_ && f) : _f(std::move(f))
        {
        }

        [[nodiscard]] virtual auto operator()(const State & state, SimpleInferenceTracker & tracker, ProofLogger * const logger,
            [[maybe_unused]] const RefinedWatchContext & watches) -> PropagatorState override
        {
            if constexpr (std::is_invocable_v<Func_ &, const State &, SimpleInferenceTracker &, ProofLogger * const, const RefinedWatchContext &>)
                return _f(state, tracker, logger, watches);
            else
                return _f(state, tracker, logger);
        }

        [[nodiscard]] virtual auto operator()(const State & state, EagerProofLoggingInferenceTracker & tracker, ProofLogger * const logger,
            [[maybe_unused]] const RefinedWatchContext & watches) -> PropagatorState override
        {
            if constexpr (std::is_invocable_v<Func_ &, const State &, EagerProofLoggingInferenceTracker &, ProofLogger * const,
                              const RefinedWatchContext &>)
                return _f(state, tracker, logger, watches);
            else
                return _f(state, tracker, logger);
        }
    };

    class PropagationFunction
    {
    private:
        std::unique_ptr<PropagationFunctionImplBase> _impl;

    public:
        template <typename Func_>
        PropagationFunction(Func_ && f) : _impl(std::make_unique<PropagationFunctionImpl<Func_>>(std::move(f)))
        {
        }

        [[nodiscard]] auto operator()(
            const State & state, SimpleInferenceTracker & tracker, ProofLogger * const logger, const RefinedWatchContext & watches) -> PropagatorState
        {
            return _impl->operator()(state, tracker, logger, watches);
        }

        [[nodiscard]] auto operator()(const State & state, EagerProofLoggingInferenceTracker & tracker, ProofLogger * const logger,
            const RefinedWatchContext & watches) -> PropagatorState
        {
            return _impl->operator()(state, tracker, logger, watches);
        }
    };

    // Like PropagationFunction, but for initialisers: a type-erased wrapper that
    // can be invoked with either inference tracker, so the proofs-off initialiser
    // pass can use the lean SimpleInferenceTracker too. (A plain std::function
    // would pin the tracker type to one or the other.)
    class InitialisationFunctionImplBase
    {
    public:
        virtual ~InitialisationFunctionImplBase() = default;

        InitialisationFunctionImplBase() = default;
        InitialisationFunctionImplBase(const InitialisationFunctionImplBase &) = delete;
        InitialisationFunctionImplBase(InitialisationFunctionImplBase &&) = default;

        auto operator=(const InitialisationFunctionImplBase &) -> InitialisationFunctionImplBase & = delete;
        auto operator=(InitialisationFunctionImplBase &&) -> InitialisationFunctionImplBase & = default;

        virtual auto operator()(State & state, SimpleInferenceTracker & tracker, ProofLogger * const logger) -> void = 0;
        virtual auto operator()(State & state, EagerProofLoggingInferenceTracker & tracker, ProofLogger * const logger) -> void = 0;
    };

    template <typename Func_>
    class InitialisationFunctionImpl : public InitialisationFunctionImplBase
    {
    private:
        Func_ _f;

    public:
        InitialisationFunctionImpl(Func_ && f) : _f(std::move(f))
        {
        }

        auto operator()(State & state, SimpleInferenceTracker & tracker, ProofLogger * const logger) -> void override
        {
            _f(state, tracker, logger);
        }

        auto operator()(State & state, EagerProofLoggingInferenceTracker & tracker, ProofLogger * const logger) -> void override
        {
            _f(state, tracker, logger);
        }
    };

    class InitialisationFunction
    {
    private:
        std::unique_ptr<InitialisationFunctionImplBase> _impl;

    public:
        template <typename Func_>
        InitialisationFunction(Func_ && f) : _impl(std::make_unique<InitialisationFunctionImpl<Func_>>(std::move(f)))
        {
        }

        auto operator()(State & state, SimpleInferenceTracker & tracker, ProofLogger * const logger) -> void
        {
            _impl->operator()(state, tracker, logger);
        }

        auto operator()(State & state, EagerProofLoggingInferenceTracker & tracker, ProofLogger * const logger) -> void
        {
            _impl->operator()(state, tracker, logger);
        }
    };

    /**
     * \brief Priority for initialisers, controlling the order in which they run.
     *
     * Initialisers run in the order SimpleDefinition, Cheap, Expensive. Within
     * the same priority they run in registration order.
     *
     * \ingroup Innards
     * \sa Propagators::install_initialiser
     */
    enum class InitialiserPriority
    {
        SimpleDefinition,
        Cheap,
        Expensive
    };

    constexpr std::size_t number_of_initialiser_priorities = 3;

    /**
     * \brief Which side of a variable's domain a definitional bound restricts.
     *
     * \ingroup Innards
     * \sa Propagators::define_bound
     */
    enum class Bound
    {
        Lower,
        Upper
    };

    /**
     * \brief Tell Propagators when a Constraint's propagators should be triggered.
     *
     * Every propagator will be called at least once, when search starts.
     * Propagators must assume they may be called at any time, even if their
     * events have not triggered.
     *
     * Only the strongest condition needs to be registered: if a variable is
     * instantiated, then bounds and change events will also trigger, and if a
     * variable's bounds change then change events will trigger.
     *
     * \ingroup Innards
     * \sa Propagators::install
     */
    struct Triggers
    {
        std::vector<IntegerVariableID> on_change = {};
        std::vector<IntegerVariableID> on_bounds = {};
        std::vector<IntegerVariableID> on_instantiated = {};

        /**
         * \brief Refined per-literal watches to arm when the constraint is
         * installed: each (literal, payload) wakes this propagator, handing it
         * payload, when literal first becomes entailed. These install-time watches
         * are the persistent baseline (not undone on backtrack); watches the
         * propagator arms later via RefinedWatchContext::watch are restored on
         * backtrack. \sa RefinedWatchContext
         */
        std::vector<std::pair<Literal, std::uint32_t>> refined = {};

        /**
         * \brief Variables that are in the propagator's scope but arm no wake.
         *
         * A propagator's *scope* — the variables it constrains — is a distinct
         * notion from how it is *woken*. Scope drives each variable's degree (for
         * the dom_then_deg / dom-wdeg branchers), the variable→constraint
         * adjacency, and the idempotence-aliasing check; waking is what the coarse
         * triggers and \ref refined watches do. For an ordinary propagator the two
         * coincide, so listing a variable in on_change/on_bounds/on_instantiated
         * serves both. A propagator woken *only* by refined watches it arms
         * dynamically (its install-time \ref refined and coarse triggers being
         * empty) would otherwise have an empty scope and so be invisible to
         * degree-based heuristics and the aliasing check. List its variables here
         * to declare them in scope without arming a coarse trigger: they raise
         * degree and count as algorithmic positions for aliasing, but generate no
         * wake of their own. \sa RefinedWatchContext
         */
        std::vector<IntegerVariableID> scope_only = {};

        /**
         * \brief Override which variables' holes affect this propagator's
         * propagation.
         *
         * A *hole* in a variable is a value removed from strictly between its
         * bounds, and holes in a variable *affect a propagator's propagation*
         * if one could ever give that propagator something new to infer.
         * Precisely, for every variable not listed: from any domains, no
         * number of such removals ever gives this propagator an inference it
         * could not already have made. The question is what the propagator
         * concludes, not what it does on the way there --- one that walks a
         * domain only to find its extremes is unaffected, and so is a linear
         * inequality, whose bound can snap past a hole it never looked at,
         * since the inference is the same either way. This is what
         * Propagators::analyse_optional_interior_pruning() uses to decide
         * whether anything could observe an interior value that an optional
         * pruning would remove.
         *
         * Left unset, it is derived from the triggers, which is right whenever
         * the triggers follow the usual rule of registering the coarsest wake
         * that suffices: holes affect every on_change and scope_only variable,
         * and the variable of every \ref refined literal that is not a bound
         * (`==`, `!=`, in or out of a range); an on_bounds or on_instantiated
         * variable is unaffected. Set it when that is wrong: when a propagator
         * registers scope_only but only ever watches bounds literals, for
         * instance, it can say so with an empty list. Views are resolved to
         * their underlying variable and constants are ignored; listing a
         * variable here does not put it in the propagator's scope.
         *
         * Getting this wrong in the direction of listing too few variables
         * never makes the solver unsound. It can only make it propagate less
         * than it would otherwise, by switching an optional pruning off when
         * this propagator could in fact have seen the difference.
         *
         * \sa Propagators::install_with_optional_interior_pruning()
         */
        std::optional<std::vector<IntegerVariableID>> holes_affect_propagation = std::nullopt;
    };

    /**
     * \brief The outcome of analysing one pair installed with
     * Propagators::install_with_optional_interior_pruning().
     *
     * \ingroup Innards
     * \sa Propagators::analyse_optional_interior_pruning()
     */
    struct OptionalInteriorPruningVerdict
    {
        /// The constraint that installed the pair.
        ConstraintID constraint_id;

        /// The pair's targets, views resolved and constants dropped.
        std::vector<SimpleIntegerVariableID> targets;

        /// Whether something could observe the interior values the pruning
        /// removes, so that the pruning is worth running.
        bool needed;

        /// When needed, a constraint that holes in a target would affect, and
        /// so the reason it is needed (one such, if there are several). Never
        /// the pair's own constraint.
        std::optional<ConstraintID> observed_by;
    };

    /**
     * \brief Every Constraint creates one or more propagation functions, which
     * are given to a Propagators instance to manage.
     *
     * \ingroup Innards
     */
    class Propagators
    {
    private:
        struct Imp;
        std::unique_ptr<Imp> _imp;

        auto shared_derived_data_slot(const void * key, std::type_index type) -> std::any &;

        auto trigger_on_change(IntegerVariableID, int id) -> void;
        auto trigger_on_bounds(IntegerVariableID, int id) -> void;
        auto trigger_on_instantiated(IntegerVariableID, int id) -> void;
        auto increase_degree(IntegerVariableID) -> void;

        // Does the work of install(), and returns the new propagator's id.
        auto install_returning_id(const ConstraintID &, PropagationFunction &&, const Triggers &) -> int;

        // What analyse_optional_interior_pruning() returns, but with one entry
        // per pair, nullopt for a retired one, so that a caller can find the
        // pair a verdict is about.
        [[nodiscard]] auto analyse_optional_interior_pruning_by_pair() const -> std::vector<std::optional<OptionalInteriorPruningVerdict>>;

    public:
        /**
         * \name Constructors, destructors, etc.
         */
        ///@{
        /**
         * \brief Construct over the Stats a search will fill in.
         *
         * The reference is the diagnostic bus: a component reports a decision
         * through \ref report at the moment it makes it, rather than leaving
         * something to be drained at teardown, which is what makes
         * SolveCallbacks::stats_report worth having. The Stats must outlive
         * this; gcs::solve_with() constructs it first for exactly that reason.
         */
        explicit Propagators(Stats & stats GCS_LIFETIME_BOUND);
        ~Propagators();

        Propagators(const Propagators &) = delete;
        auto operator=(const Propagators &) -> Propagators & = delete;

        Propagators(Propagators &&);
        auto operator=(Propagators &&) -> Propagators &;

        ///@}

        /**
         * \name One-off operations for things that follow immediately from a Constraint's definition.
         */
        ///@{

        /**
         * \brief Define a variable's lower or upper bound as part of a Constraint's
         * proof model.
         *
         * Emits an OPB constraint, and installs a SimpleDefinition-priority
         * initialiser that RUPs the bound into the State at search start. If
         * the bound is already implied by the variable's existing domain, no
         * OPB constraint is emitted and no initialiser is installed. If the
         * bound would make the variable's domain empty, the initialiser
         * raises a contradiction at search start — the OPB constraint
         * remains, so the proof reader sees a self-describing reason.
         */
        auto define_bound(const State &, innards::ProofModel * const, IntegerVariableID var, Bound which, Integer val) -> void;

        ///@}

        /**
         * \name Turning a Constraint into propagators
         */
        ///@{

        /**
         * Install the specified propagation function, which makes use of
         * InferenceTracker to handle tracking inference levels. All
         * constraints are called at least once when search starts, even if no
         * Triggers are specified, and a constraint may be called even if its
         * trigger condition is not met.
         *
         * The ConstraintID identifies which posted constraint this propagator
         * belongs to (the same identity the proof log uses); pass the owning
         * Constraint's constraint_id(). Several propagators may share one
         * ConstraintID. This is recorded so that, for example, a search
         * heuristic can attribute a domain wipeout back to a constraint. It is
         * passed explicitly rather than held as mutable "current constraint"
         * state so it cannot be mis-sequenced.
         */
        auto install(const ConstraintID & constraint_id, PropagationFunction &&, const Triggers & trigger_vars) -> void;

        /**
         * \brief Install a propagator whose pruning of some variables' interior
         * values is optional, together with a fallback that does the rest of
         * its work without it.
         *
         * `pruning` and `fallback` are two implementations of the same
         * propagation, differing only in that `pruning` also removes interior
         * values of `targets` (values strictly between their bounds) that
         * `fallback` leaves alone: a generalised arc consistent and a bounds
         * consistent propagator for the same constraint, say. One of the two is
         * live at a time, and until something chooses, it is `pruning`, so
         * installing a pair propagates exactly as installing `pruning` alone
         * would.
         * analyse_optional_interior_pruning() works out whether the pruning is
         * worth keeping.
         *
         * Declaring a pair makes two promises, both about the constraint as a
         * whole, meaning everything installed under the same ConstraintID. They
         * are what makes switching the pruning off lose nothing but interior
         * values nobody could see; break one and the solver stays sound, but
         * propagates less than the pruning would have.
         *
         * - **The two differ only in the targets' interiors.** `pruning` is at
         *   least as strong as `fallback`, and wherever `fallback` and the
         *   constraint's other propagators all have nothing left to do,
         *   `pruning` could remove nothing but interior values of the targets:
         *   no bound, and nothing from any other variable. A bounds consistent
         *   fallback that is only bounds consistent with respect to some other
         *   variable's bounds breaks this --- Element over an array of variables
         *   gets the result's bounds from the entries' bounds, where the
         *   generalised arc consistent propagator sees the holes in them --- and
         *   so cannot be paired.
         * - **The constraint cannot see those values itself.** None of its
         *   other propagators --- `fallback` included, and any other pair it
         *   installs --- can tell whether the values `pruning` would remove are
         *   there. A fallback usually keeps this by being unaffected by its
         *   targets' holes; any other propagator that they do affect keeps it
         *   by being an exact support test for the constraint, because `pruning`
         *   removes only values the constraint has no support for, and a
         *   supporting tuple contains only supported values. This is what lets
         *   the analysis ignore a constraint's own sensitivity to its targets,
         *   without which a constraint that they do affect (Element's index
         *   propagator, which its result's holes affect, for instance) would
         *   always keep its pruning. Any other constraint's sensitivity always
         *   counts.
         *
         * The pair is one propagator id, which runs whichever member is live;
         * the other costs nothing, not even a wake. Each member is woken only by
         * its own triggers, with its own hole sensitivity (see
         * Triggers::holes_affect_propagation) and its own verdict on whether its
         * idempotence claims can be trusted, just as if it had been installed
         * alone in the pair's place. For degree and adjacency the pair counts
         * once, over the union of the two scopes. Both members must use coarse
         * triggers only: a refined watch is delivered to a propagator id, and
         * could not say which member armed it.
         */
        auto install_with_optional_interior_pruning(const ConstraintID & constraint_id, const std::vector<IntegerVariableID> & targets,
            PropagationFunction && pruning, const Triggers & pruning_triggers, PropagationFunction && fallback, const Triggers & fallback_triggers)
            -> void;

        /**
         * Fetch, creating it empty on the first ask, the object that every
         * constraint deriving data from the same shared input is to share.
         *
         * Constraints share bulk input by sharing an ArrayParam, which is a
         * shared_ptr: the twenty Table constraints of a crossword all read one
         * dictionary. Anything derived from that input *alone* is then the same
         * for all of them, so deriving it per constraint buys nothing and costs
         * twenty copies of a structure that would otherwise stay in cache. This
         * is where such a thing goes.
         *
         * The key is the address of the input it is derived from, which is what
         * "the same input" means for an ArrayParam. That is safe because the
         * store lives exactly as long as this Propagators, i.e. one solve, and
         * the propagator that put an address here holds a handle to that input
         * for the same span: an owned or shared ArrayParam keeps the data
         * alive, and a borrowed one is required to be backed by storage
         * outliving every copy of the handle. Either way the address cannot be
         * recycled underneath the entry naming it. The type is part of the key
         * too, so two constraints deriving different things from one input get
         * a slot each.
         *
         * Deliberately hands back an empty object rather than taking a factory:
         * whether the data is worth deriving at all, and when, is the caller's
         * business --- the compact table decides that some way into the search,
         * and only for some of the constraints that share the slot.
         */
        template <typename Data_>
        [[nodiscard]] auto shared_derived_data(const void * key) -> std::shared_ptr<Data_>
        {
            auto & slot = shared_derived_data_slot(key, std::type_index{typeid(Data_)});
            if (! slot.has_value())
                slot = std::make_shared<Data_>();
            return std::any_cast<std::shared_ptr<Data_>>(slot);
        }

        /**
         * Retire every propagator belonging to any of the given constraints for
         * the rest of the search, returning how many were retired (a constraint
         * that installed none, or whose propagators were already disabled,
         * contributes nothing). Ids this Propagators has never seen are ignored.
         *
         * This is for a Presolver that has installed something strictly stronger
         * than a set of already-installed propagators and wants to measure what
         * the redundant ones cost --- see the difference-logic presolver, whose
         * global propagator subsumes every donor's single-edge bound push.
         * Disabling is *not* removing: the constraint keeps its OPB row, its
         * entry in the scope and adjacency tables, and its contribution to every
         * variable's degree, so a branching heuristic sees exactly the same
         * problem and the search tree is unchanged. Consequently the caller is
         * responsible for the soundness argument --- disabling a propagator
         * whose inferences are not all made by something else loses propagation
         * silently, and no proof will complain, because a proof only certifies
         * what was derived.
         *
         * The effect is permanent, deliberately unlike
         * PropagatorState::DisableUntilBacktrack, whose lifetime is scoped to a
         * propagate() call. Intended to be called before search starts (a
         * Presolver runs at the root); calling it later is safe but only ever
         * takes effect from the next propagator dequeue onwards.
         *
         * Takes a whole batch rather than one constraint at a time because it
         * has to scan the propagators to find them: one call per constraint
         * would make disabling m of them quadratic, which for a difference-logic
         * model with a dense edge set is the dominant cost.
         */
        auto disable_propagators_for_constraints(std::span<const ConstraintID> constraint_ids) -> std::size_t;

        /**
         * Install an initialiser, which will be called once before search
         * starts. Initialisers run in priority order
         * (\c SimpleDefinition before \c Cheap before \c Expensive); within
         * the same priority they run in registration order.
         *
         * A Presolver may install one too, and it will run after that presolver
         * returns rather than being silently dropped --- which is what a
         * constraint installed by a presolver needs, since a constraint that
         * introduces a proof-only variable does that work in an initialiser.
         * Priorities then order only what that round installed: an initialiser
         * registered after an earlier-priority one has already run cannot be
         * made to precede it.
         */
        auto install_initialiser(InitialisationFunction &&, InitialiserPriority priority = InitialiserPriority::SimpleDefinition) -> void;

        /**
         * Say which constraint any initialisers installed from now on belong
         * to, or nullopt for none. This only affects constraint-group RUP hints
         * (see ProofOptions::emit_rup_group_hints), where what an initialiser
         * derives can be needed by the constraint's propagators.
         */
        auto set_installing_constraint(const std::optional<ConstraintID> &) -> void;

        /**
         * Install an initialiser whose only job is to immediately raise a
         * contradiction with the given Justification (RUP, explicit, or
         * none) and Reason, and say so. Convenience wrapper around
         * install_initialiser; intended for cases where the OPB encoding
         * emitted by define_proof_model collapses to a trivially-false
         * constraint and we want propagation to detect that up front.
         *
         * Templated on the justification type so a RUP justification can carry
         * a typed assertion hint (JustifyUsingRUP{hints::Foo{owner}}) and the
         * up-front contradiction names the constraint it came from, exactly as
         * the constraint's in-search inferences do.
         *
         * A constraint that works out at install time that it is the empty
         * relation is the solver answering correctly, so this is a note and not
         * an exception --- but it is the one answer a non-expert cannot tell
         * apart from "your constraints genuinely conflict", which is what
         * StatsLevel::Important is for. So `what_is_wrong` is reported as a
         * StatsNote at Important, here, before the initialiser is installed:
         * the model is broken whether or not the initialiser is ever reached,
         * an earlier one having got there first.
         *
         * Write `what_is_wrong` for that reader --- name the kind of constraint
         * and what is wrong with it, and stop. The consequence is appended
         * here, since it belongs to installing an initial contradiction rather
         * than to any one thing that was wrong, and the constraint's identity is
         * added by render() from the ConstraintID.
         *
         * `constraint_type` is the note's component. A constraint has no
         * ComponentStats block of its own, and its Constraint::constraint_type()
         * --- `table`, `power`, `element_2d` --- is what "which component said
         * it" means for one. It is rendered only below Important, which is where
         * a reader who knows what a `table` is would be reading.
         */
        template <typename Justification_>
        auto install_initial_contradiction(const ConstraintID & constraint, const std::string & constraint_type, const std::string & what_is_wrong,
            Justification_ why, Reason reason = NoReason{}, InitialiserPriority priority = InitialiserPriority::SimpleDefinition) -> void
        {
            report(StatsNote{.level = StatsLevel::Important,
                .component = constraint_type,
                .constraint = constraint,
                .text = what_is_wrong + ", so the model is unsatisfiable before search starts"});

            install_initialiser([why = std::move(why), reason = std::move(reason)](const State &, auto & inference,
                                    ProofLogger * const logger) -> void { inference.contradiction(logger, why, reason); },
                priority);
        }

        ///@}

        /**
         * \name Propagation
         */
        ///@{

        /**
         * Propagate every constraint, until either a fixed point or a contradiction is reached. Every
         * supplied guess seeds the propagation queue with the propagators watching its variable; if no
         * guesses are supplied, requeue every constraint before we start. Pass more than one guess when
         * several changes were applied to the state before propagating (for example a branch decision
         * together with a branch-and-bound objective bound), so that propagators watching any of them are
         * woken.
         */
        [[nodiscard]] auto propagate(const Literals & guesses, State &, ProofLogger * const, std::atomic<bool> * optional_abort_flag = nullptr) const
            -> bool;

        /**
         * \brief Call every initialiser that has not run yet, or run until a
         * contradiction is reached.
         *
         * Called once before search starts, and again after each Presolver: a
         * presolver can install a constraint, and a constraint can install an
         * initialiser, so there is a second (and third, ...) round to run. Each
         * call picks up where the last one left off, so an initialiser runs
         * exactly once however many rounds there are.
         *
         * Returns false if an initialiser reached a contradiction, meaning the
         * problem is unsatisfiable.
         */
        [[nodiscard]] auto initialise(State &, ProofLogger * const) -> bool;

        ///@}

        /**
         * \name Statistics
         */
        ///@{

        /**
         * Populate propagation statistics.
         *
         * \sa Stats
         */
        auto fill_in_constraint_stats(Stats &) const -> void;

        /**
         * \brief Label every propagator installed since `first_propagator` that
         * is not labelled already with the type of the constraint it came from.
         *
         * Called by Constraint::install(), which is the one place that knows both a
         * constraint's type and which propagators it installed. Every Constraint
         * runs through it; a propagator installed on the raw Propagators by a
         * presolver does not, and comes out unlabelled (AutoTable is the one such
         * today). The
         * already-labelled exemption is what keeps a *child* constraint's
         * propagators labelled with the child's own type: a child is installed
         * from within its parent's prepare(), so the child's own install() has
         * labelled them before the parent's call gets here.
         *
         * The labels are what the per-constraint-type propagator report is
         * grouped by; they carry the type (`subcircuit`, `all_different`), not
         * the identity, for which see constraint_id_for_index().
         */
        auto note_propagator_types(std::size_t first_propagator, const std::string & constraint_type) -> void;

        /**
         * \brief Register a component's stats block with the search's Stats.
         *
         * For a Presolver, or a constraint installed by one, that keeps a block
         * of its own: this is what puts it into Stats::components() so that it
         * is reported. Registering the same block twice does nothing, so a
         * constraint installed many times contributes one entry.
         */
        auto add_component_stats(std::shared_ptr<const ComponentStats>) -> void;

        /**
         * \brief Report one decision to the search's Stats, now.
         *
         * \sa StatsNote
         */
        auto report(StatsNote) -> void;

        ///@}

        /**
         * \name Information about constraints
         */
        ///@{

        /**
         * How many constraints is this variable involved in?
         */
        auto degree_of(IntegerVariableID) const -> long;

        /**
         * How many propagators have been installed. Valid propagator ids run
         * from zero to this minus one.
         */
        [[nodiscard]] auto number_of_propagators() const -> std::size_t;

        /**
         * How many distinct constraints (by ConstraintID) installed at least
         * one propagator? Equivalently, the number of valid dense constraint
         * indices, which run from zero to this minus one.
         */
        [[nodiscard]] auto number_of_constraints() const -> std::size_t;

        /**
         * The dense constraint index of the propagator with the given id (as
         * supplied to a propagation function and used internally by propagate).
         * Propagators sharing a ConstraintID share an index; indices are
         * assigned densely in order of first sight of each ConstraintID.
         */
        [[nodiscard]] auto constraint_index_of_propagator(int propagator_id) const -> int;

        /**
         * The ConstraintID for a dense constraint index, as returned by
         * constraint_index_of_propagator. The inverse of the first-sight
         * indexing.
         */
        [[nodiscard]] auto constraint_id_for_index(int constraint_index) const -> const ConstraintID &;

        /**
         * The scope of the propagator with the given id: its trigger variables
         * (across all trigger kinds) with views resolved to their underlying
         * simple variable and duplicates removed. Indexed by propagator id.
         */
        [[nodiscard]] auto scope_of_propagator(int propagator_id) const -> const std::vector<SimpleIntegerVariableID> &;

        /**
         * The dense constraint indices of every constraint the given variable
         * participates in (it appears in the scope of one of that constraint's
         * propagators), deduplicated. Empty for a variable that no propagator
         * triggers on. This is scope_of_propagator transposed and aggregated by
         * constraint — the adjacency a weighted-degree heuristic sums over.
         */
        [[nodiscard]] auto constraint_indices_of_variable(SimpleIntegerVariableID) const -> const std::vector<int> &;

        /**
         * The scope of the constraint with the given dense index: the union of
         * its propagators' scopes (views resolved, deduplicated). Used to count
         * how many of a constraint's variables are still unassigned (the
         * |fut|>1 filter in a weighted-degree heuristic).
         */
        [[nodiscard]] auto scope_of_constraint(int constraint_index) const -> const std::vector<SimpleIntegerVariableID> &;

        ///@}

        /**
         * \name Optional interior pruning
         */
        ///@{

        /**
         * \brief Work out, for every pair installed by
         * install_with_optional_interior_pruning(), whether anything could
         * observe the interior values its pruning removes.
         *
         * A pair's pruning is needed when holes in one of its targets would
         * affect a live propagator of some other constraint (see
         * Triggers::holes_affect_propagation). A needed pruning's own hole
         * sensitivity then counts too, which can make another pair's pruning
         * needed, so the answer is a least fixpoint: every pruning starts off,
         * and only what is reachable from the propagators that always run gets
         * switched on. The difference from starting with everything on and
         * switching off whatever nothing is affected by is in the cycles: two
         * prunings that could each observe the other, and that nothing else
         * observes, both stay off.
         *
         * A pair's fallback always counts as live here, whichever of the two
         * currently is, which keeps the computation monotone. Permanently
         * disabled propagators (disable_propagators_for_constraints()) are
         * affected by nothing, and a pair whose propagator is disabled is left
         * out of the answer.
         *
         * Only propagators are consulted. The branching heuristic is not: a
         * pruning switched off can change what a heuristic sees, and so the
         * shape of the search, but never which solutions exist, and the search
         * only reports a solution once every variable is fixed. Nor is the
         * objective, which is only ever bounded, or read once fixed.
         *
         * This analyses and returns one verdict per pair, in installation
         * order; it switches nothing.
         * choose_optional_interior_pruning() acts on it.
         */
        [[nodiscard]] auto analyse_optional_interior_pruning() const -> std::vector<OptionalInteriorPruningVerdict>;

        /**
         * \brief Analyse as analyse_optional_interior_pruning() does, and make
         * each pair's needed or unneeded pruning live or not accordingly.
         *
         * A needed pair runs its pruning propagator and an unneeded one its
         * fallback, so calling this again after more has been installed
         * re-decides every pair rather than only switching prunings off.
         * gcs::solve_with() calls it once, after the last presolver, which is
         * the point at which what is installed is final. It swaps which member
         * a pair's propagator runs, so it must not be called while propagation
         * is under way; like disable_propagators_for_constraints(), it is
         * meant to be called before search starts.
         *
         * Reports what it decided: a summary at StatsLevel::General, and, at
         * StatsLevel::Detailed, each pruning kept and which constraint
         * observes it. Returns the verdicts it acted on.
         */
        auto choose_optional_interior_pruning() -> std::vector<OptionalInteriorPruningVerdict>;

        ///@}

        /**
         * \name Conflict observation
         */
        ///@{

        /**
         * Attach a borrowed conflict observer, notified by propagate() whenever
         * a propagator wipes out a domain. The observer is borrowed: the caller
         * owns it and must keep it alive for the duration of the search. A
         * conflict is a Propagators event (it carries the failing constraint's
         * index, scope, and reason, all from here), so the observer lives with
         * the rest of the conflict-observation machinery rather than on State.
         *
         * Several observers may be attached: a seq_search can chain several
         * stateful branchers, each carrying its own weighting, and every one
         * must see every conflict. Each is notified, in the order attached.
         *
         * \sa ConflictObserver
         */
        auto add_conflict_observer(ConflictObserver * observer) -> void;

        /**
         * The conflict observers currently attached, in the order they were
         * added; empty if there are none.
         *
         * \sa Propagators::add_conflict_observer()
         */
        [[nodiscard]] auto conflict_observers() const -> const std::vector<ConflictObserver *> &;

        ///@}
    };

    /**
     * Whether the GCS_CHECK_IDEMPOTENT_CLAIMS re-run checker is on in this
     * process (see PropagatorState::EnableButIdempotent).
     *
     * The environment is read once, by the first call, and Propagators::propagate()
     * makes that call the first time it runs. So the variable has to be set before
     * anything in the process propagates, not merely before the solve it is meant
     * to cover; setting it any later leaves the checker off for the whole process,
     * silently. The constraint test harness calls this to check that it did.
     *
     * \ingroup Innards
     */
    [[nodiscard]] auto idempotent_claim_checker_enabled() -> bool;
}

#endif
