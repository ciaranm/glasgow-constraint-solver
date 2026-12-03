#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_STATE_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_STATE_HH

#include <gcs/current_state.hh>
#include <gcs/innards/large_domain_guard.hh>
#include <gcs/innards/literal.hh>
#include <gcs/innards/state-fwd.hh>
#include <gcs/innards/variable_id_utils.hh>
#include <gcs/integer.hh>
#include <gcs/interval_set.hh>
#include <util/generator.hh>
#include <util/overloaded.hh>

#include <any>
#include <functional>
#include <memory>
#include <optional>
#include <tuple>

namespace gcs::innards
{
    /**
     * \defgroup Innards Solver innards
     */

    /**
     * \brief Used to indicate a point for backtracking
     *
     * \sa State::guess()
     * \sa State::backtrack()
     * \ingroup Innards
     */
    struct Timestamp
    {
        unsigned long long when;
        unsigned long long how_many_guesses;
        std::optional<unsigned long long> how_many_extra_proof_conditions;

        explicit Timestamp(unsigned long long w, unsigned long long g, std::optional<unsigned long long> p) :
            when(w), how_many_guesses(g), how_many_extra_proof_conditions(p)
        {
        }
    };

    /**
     * \brief Is a Literal's state known?
     *
     * \sa State::test_literal
     * \ingroup Innards
     */
    enum class LiteralIs
    {
        DefinitelyFalse,
        DefinitelyTrue,
        Undecided
    };

    using ConstraintState = std::any;

    struct ConstraintStateHandle
    {
        unsigned long index;
    };

    namespace state_detail
    {
        // Helpers for decomposing variable IDs into a (direct-or-simple,
        // view-flags) representation. Kept in the header so member function
        // templates of State can use them without paying for std::generator,
        // std::function or copies in the common iteration paths.

        inline auto deview(const SimpleIntegerVariableID & var) -> std::tuple<SimpleIntegerVariableID, bool, Integer>
        {
            return std::tuple{var, false, 0_i};
        }

        inline auto deview(const ViewOfIntegerVariableID & var) -> std::tuple<SimpleIntegerVariableID, bool, Integer>
        {
            return std::tuple{var.actual_variable, var.negate_first, var.then_add};
        }

        inline auto deview(const ConstantIntegerVariableID & var) -> std::tuple<ConstantIntegerVariableID, bool, Integer>
        {
            return std::tuple{var, false, 0_i};
        }

        inline auto deview(const IntegerVariableID & var) -> std::tuple<DirectIntegerVariableID, bool, Integer>
        {
            return overloaded{
                [&](const SimpleIntegerVariableID & v) { return std::tuple{DirectIntegerVariableID{v}, false, 0_i}; },
                [&](const ConstantIntegerVariableID & v) { return std::tuple{DirectIntegerVariableID{v}, false, 0_i}; },
                [&](const ViewOfIntegerVariableID & v) { return std::tuple{DirectIntegerVariableID{v.actual_variable}, v.negate_first, v.then_add}; },
            }
                .visit(var);
        }

        inline auto apply_view(Integer v, bool negate_first, Integer then_add) -> Integer
        {
            return (negate_first ? -v : v) + then_add;
        }

        template <typename SimpleFn_, typename ConstantFn_>
        auto visit_actual(const SimpleIntegerVariableID & v, SimpleFn_ && sf, ConstantFn_ &&) -> decltype(sf(v))
        {
            return sf(v);
        }

        template <typename SimpleFn_, typename ConstantFn_>
        auto visit_actual(const ConstantIntegerVariableID & v, SimpleFn_ &&, ConstantFn_ && cf) -> decltype(cf(v))
        {
            return cf(v);
        }

        template <typename SimpleFn_, typename ConstantFn_>
        auto visit_actual(const DirectIntegerVariableID & v, SimpleFn_ && sf, ConstantFn_ && cf)
        {
            return overloaded{sf, cf}.visit(v);
        }
    }

    /**
     * \brief Keeps track of the current state, at a point inside search.
     *
     * This class handles backtracking, and keeping track of which variables
     * have changed for propagation. For end users, part of its API is exposed
     * through the CurrentState class.
     *
     * \ingroup Innards
     * \sa CurrentState
     */
    class State
    {
    private:
        struct Imp;
        std::unique_ptr<Imp> _imp;

        [[nodiscard]] auto change_state_for_equal(const SimpleIntegerVariableID & var, Integer value) -> Inference;

        [[nodiscard]] auto change_state_for_not_equal(const SimpleIntegerVariableID & var, Integer value) -> Inference;

        [[nodiscard]] auto change_state_for_less_than(const SimpleIntegerVariableID & var, Integer value) -> Inference;

        [[nodiscard]] auto change_state_for_greater_than_or_equal(const SimpleIntegerVariableID & var, Integer value) -> Inference;

        [[nodiscard]] auto change_state_for_not_in_range(const SimpleIntegerVariableID & var, Integer lo, Integer hi) -> Inference;

        [[nodiscard]] auto change_state_for_in_range(const SimpleIntegerVariableID & var, Integer lo, Integer hi) -> Inference;

        [[nodiscard]] inline auto state_of(const SimpleIntegerVariableID &) -> IntervalSet<Integer> &;
        [[nodiscard]] inline auto state_of(const SimpleIntegerVariableID &) const -> const IntervalSet<Integer> &;

        // Non-inline sibling of state_of() for use from member function templates
        // defined in this header. The for_each_value_* templates need the IntervalSet
        // by const reference from a header-visible context; state_of() is `inline` only
        // in the C++ sense (its body lives in state.cc), so calling it from a header
        // template fails to link. This helper is defined out-of-line in state.cc.
        // Internal state.cc paths keep using state_of() unchanged so the compiler
        // retains its previous freedom to inline that call.
        [[nodiscard]] auto state_of_for_iteration(const SimpleIntegerVariableID &) const -> const IntervalSet<Integer> &;

    public:
        /**
         * \name Constructors, destructors, etc.
         */
        ///@{

        explicit State();
        State(State &&) noexcept;
        ~State();

        State(const State &) = delete;
        auto operator=(const State &) -> State & = delete;

        /**
         * Used by Problem::initial_state() to get started, and for
         * CurrentState::clone(). The clone starts at a root of its own: it holds
         * what is live here, with nothing to backtrack to.
         */
        [[nodiscard]] auto clone() const -> State;

        ///@}

        /**
         * \name Variable management.
         */
        ///@{

        /**
         * Used by Problem::create_integer_variable(), which you should be
         * calling instead of this. Allocates a new SimpleIntegerVariableID and
         * tracks its state. Only legal at the root epoch: a variable created
         * inside an epoch would outlive it.
         *
         * \sa Problem::create_integer_variable()
         */
        [[nodiscard]] auto allocate_integer_variable_with_state(Integer lower, Integer upper) -> SimpleIntegerVariableID;

        /**
         * Tell us beforehand what the next SimpleIntegerVariableID to be
         * created will be, when we then call
         * create_variable_with_state_but_separate_proof_definition(). Care
         * must be taken when using this because the variable ID returned will
         * not yet be valid.
         */
        [[nodiscard]] auto what_variable_id_will_be_created_next() const -> SimpleIntegerVariableID;

        ///@}

        /**
         * \name Inference
         */
        ///@{

        /**
         * Infer that a Literal must hold.
         */
        [[nodiscard]] auto infer(const Literal & lit) -> Inference;

        /**
         * Infer that a Literal must hold. Performance overload for if we
         * know we have an IntegerVariableCondition.
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto infer(const VariableConditionFrom<VarType_> & lit) -> Inference;

        /**
         * Infer that a given IntegerVariableID or more specific type must be
         * equal to a particular value. Performance overload of State::infer().
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto infer_equal(const VarType_ &, Integer value) -> Inference;

        /**
         * Infer that a given IntegerVariableID or more specific type must not
         * equal to a particular value. Performance overload of State::infer().
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto infer_not_equal(const VarType_ &, Integer value) -> Inference;

        /**
         * Infer that a given IntegerVariableID or more specific type must be less
         * than a particular value. Performance overload of State::infer().
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto infer_less_than(const VarType_ &, Integer value) -> Inference;

        /**
         * Infer that a given IntegerVariableID or more specific type must be
         * greater than or equal to a particular value. Performance overload of
         * State::infer().
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto infer_greater_than_or_equal(const VarType_ &, Integer value) -> Inference;

        /**
         * Infer that a given IntegerVariableID or more specific type must not take
         * any value in the closed interval [lo, hi]. The whole contiguous range is
         * removed in a single pass (see IntervalSet::erase_range). Performance and
         * clarity overload for a run of infer_not_equal() calls over a contiguous
         * range; see InferenceTracker::infer_not_in_range for the matching
         * single-proof-line range inference. A range with lo > hi is a no-op.
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto infer_not_in_range(const VarType_ &, Integer lo, Integer hi) -> Inference;

        /**
         * Infer that a given IntegerVariableID or more specific type must take a
         * value in the closed interval [lo, hi], i.e. both bounds restrictions at
         * once. A range with lo > hi is a contradiction.
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto infer_in_range(const VarType_ &, Integer lo, Integer hi) -> Inference;

        ///@}

        /**
         * \name Branching and guessing.
         */
        ///@{

        /**
         * Guess that the specified condition holds (which may be a range
         * condition, for interval accept/reject branching). Does not deal with
         * backtracking directly.
         *
         * \sa State::new_epoch()
         */
        auto guess(const Literal & lit) -> void;

        /**
         * Add an additional proof condition, similar to guess except that it
         * does not go away on backtrack unless subsearch is specified. For
         * use in autotabulation and similar.
         */
        auto add_extra_proof_condition(const Literal & lit) -> void;

        /**
         * Return the current set of guesses. Includes any extra proof
         * conditions added using add_extra_proof_condition().
         *
         * \sa State::guess()
         */
        auto guesses() const -> std::generator<Literal>;

        /**
         * Create a new epoch, that can be backtracked to. Only legal if we are in a fully
         * propagated state. Costs nothing up front: a domain or constraint state is
         * saved onto the trail when it is first changed (or, for constraint state,
         * reached) in the epoch. If subsearch is true, also clears anything from
         * add_extra_proof_condition() when backtracking.
         *
         * \sa State::guess()
         */
        [[nodiscard]] auto new_epoch(bool subsearch = false) -> Timestamp;

        /**
         * Backtrack to the specified Timestamp. Behaviour is currently
         * undefined for anything except nice simple chronological
         * backtracking.
         *
         * \sa State::new_epoch()
         */
        auto backtrack(Timestamp) -> void;

        /**
         * Register a callback that will be called once when we backtrack from
         * the current epoch.
         */
        auto on_backtrack(std::function<auto()->void>) -> void;

        ///@}

        /**
         * \name Variable state queries.
         */
        ///@{

        /**
         * What is the smallest value in this variable's domain?
         *
         * \sa State::bounds()
         */
        [[nodiscard]] auto lower_bound(const IntegerVariableID) const -> Integer;

        /**
         * What is the largest value in this variable's domain?
         *
         * \sa State::bounds()
         */
        [[nodiscard]] auto upper_bound(const IntegerVariableID) const -> Integer;

        /**
         * Is the specified value present in the variable's domain? Call using
         * either IntegerVariableID or one of its more specific types.
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto in_domain(const VarType_ &, Integer) const -> bool;

        /**
         * What are the smallest and largest values in this variable's domain?
         * Call using either IntegerVariableIDLike or one of its more specific
         * types.
         *
         * \sa State::lower_bound()
         * \sa State::upper_bound()
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto bounds(const VarType_ &) const -> std::pair<Integer, Integer>;

        /**
         * Does this variable have a single value left in its domain, and if
         * so, what is it? Call using either IntegerVariableID or one of its
         * more specific types.
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto optional_single_value(const VarType_ &) const -> std::optional<Integer>;

        /**
         * How many values are left in this variable's domain? Call using
         * either IntegerVariableID or one of its more specific types.
         *
         * \sa State::has_single_value()
         * \sa State::optional_single_value()
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto domain_size(const VarType_ &) const -> Integer;

        /**
         * Does this variable have a single value left in its domain?
         *
         * \sa State::optional_single_value()
         */
        [[nodiscard]] auto has_single_value(const IntegerVariableID) const -> bool;

        /**
         * Provide a generator that iterates over each value in a variable's domain,
         * **in ascending order**. The variable's domain must not be modified whilst
         * the generator is alive. Call using either IntegerVariableID or one of its
         * more specific types.
         *
         * Ascending in the *variable's own* values, which for a negated view is the
         * reverse of the underlying domain's order: the walk goes backwards over the
         * stored intervals, which costs nothing, rather than sorting afterwards,
         * which would. Getting this wrong made value_order::smallest_first() hand
         * out the largest value first, and made it indistinguishable from
         * largest_first (issue #890).
         *
         * \sa State::each_value_mutable(), State::for_each_value_immutable()
         */
        template <IntegerVariableIDLike VarType_>
        auto each_value_immutable(const VarType_ &) const -> std::generator<Integer>;

        /**
         * Provide a generator that iterates over each value in a variable's domain,
         * **in ascending order**. The variable's domain may be modified whilst the
         * generator is alive, but the generator will run over the values
         * pre-modification. Call using either IntegerVariableID or one of its more
         * specific types.
         *
         * Ascending in the variable's own values; see State::each_value_immutable()
         * for what that means for a negated view.
         *
         * \sa State::each_value_immutable(), State::for_each_value_mutable()
         */
        template <IntegerVariableIDLike VarType_>
        auto each_value_mutable(const VarType_ &) const -> std::generator<Integer>;

        /**
         * Non-coroutine alternative to each_value_immutable(). Calls \p cb(value)
         * for each value in the variable's domain, in ascending order --- of the
         * variable's own values, so a negated view walks the stored intervals
         * backwards (issue #890). Avoids the
         * std::generator frame allocation, the std::function the view-application
         * needs in the generator version, and copying the underlying IntervalSet.
         *
         * The variable's domain must not be modified during the callback. If \p cb
         * returns \c bool, returning \c false stops iteration early.
         *
         * \sa State::each_value_immutable(), State::for_each_value_mutable()
         */
        template <IntegerVariableIDLike VarType_, typename Callback_>
        auto for_each_value_immutable(const VarType_ & var, Callback_ && cb) const -> void
        {
            auto [actual_var, negate_first, then_add] = state_detail::deview(var);
            state_detail::visit_actual(
                actual_var,
                [&, negate_first = negate_first, then_add = then_add](const SimpleIntegerVariableID & v) {
                    LargeDomainIterationCounter guard{"the number of values one for_each_value_immutable() call has visited"};
                    auto step = [&](Integer i) {
                        guard.step();
                        return cb(state_detail::apply_view(i, negate_first, then_add));
                    };
                    // A negated view reverses the underlying domain's order, so
                    // walking the stored set backwards is what hands the view's
                    // values out ascending.
                    if (negate_first)
                        state_of_for_iteration(v).for_each_reversed(step);
                    else
                        state_of_for_iteration(v).for_each(step);
                },
                [&, negate_first = negate_first, then_add = then_add](
                    const ConstantIntegerVariableID & v) { cb(state_detail::apply_view(v.const_value, negate_first, then_add)); });
        }

        /**
         * Non-coroutine alternative to each_value_mutable(). The variable's
         * domain may be modified by \p cb; iteration walks a snapshot of the
         * pre-modification domain, in ascending order of the variable's own
         * values (issue #890). If \p cb returns \c bool, returning \c false
         * stops iteration early.
         *
         * \sa State::each_value_mutable(), State::for_each_value_immutable()
         */
        template <IntegerVariableIDLike VarType_, typename Callback_>
        auto for_each_value_mutable(const VarType_ & var, Callback_ && cb) const -> void
        {
            auto [actual_var, negate_first, then_add] = state_detail::deview(var);
            state_detail::visit_actual(
                actual_var,
                [&, negate_first = negate_first, then_add = then_add](const SimpleIntegerVariableID & v) {
                    auto snapshot = state_of_for_iteration(v);
                    LargeDomainIterationCounter guard{"the number of values one for_each_value_mutable() call has visited"};
                    auto step = [&](Integer i) {
                        guard.step();
                        return cb(state_detail::apply_view(i, negate_first, then_add));
                    };
                    if (negate_first)
                        snapshot.for_each_reversed(step);
                    else
                        snapshot.for_each(step);
                },
                [&, negate_first = negate_first, then_add = then_add](
                    const ConstantIntegerVariableID & v) { cb(state_detail::apply_view(v.const_value, negate_first, then_add)); });
        }

        /**
         * Return the contents of the domain.
         */
        template <IntegerVariableIDLike VarType_>
        auto copy_of_values(const VarType_ &) const -> IntervalSet<Integer>;

        /**
         * Returns true if the variable's domain intersects with the given
         * IntervalSet. Equivalent to (but cheaper than)
         * \c set.contains_any_of(state.copy_of_values(var)) — the common case
         * of a SimpleIntegerVariableID with no view offset walks the stored
         * interval set against \p set without copying.
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto domain_intersects_with(const VarType_ &, const IntervalSet<Integer> & set) const -> bool;

        /**
         * Returns true if every value left in the variable's domain is in the
         * given IntervalSet. Equivalent to "for all v in domain(var), v in set" —
         * but walks the stored interval set against \p set via merge, with no copy
         * in the common case of a SimpleIntegerVariableID with no view offset, and
         * stops at the first value of the domain that \p set does not cover.
         *
         * This is the containment counterpart of domain_intersects_with(), and is
         * the interval-level way to ask a question that would otherwise be a
         * per-value walk of the domain (issue #833).
         */
        template <IntegerVariableIDLike VarType_>
        [[nodiscard]] auto domain_is_subset_of(const VarType_ &, const IntervalSet<Integer> & set) const -> bool;

        /**
         * Returns true if the two variables' domains share any value.
         * Equivalent to "for some v in domain(var1), v in domain(var2)" —
         * but the common case of two SimpleIntegerVariableIDs with no view
         * offsets walks both stored interval sets directly via merge, no
         * copy of either side. Constant on either side short-circuits via
         * in_domain on the other.
         */
        [[nodiscard]] auto domains_intersect(const IntegerVariableID &, const IntegerVariableID &) const -> bool;

        /**
         * Returns true if this variable's domain is potentially not just
         * contiguous values. May spuriously claim holes are present.
         */
        [[nodiscard]] auto domain_has_holes(const IntegerVariableID) const -> bool;

        /**
         * Is the specified Literal definitely true, definitly false, or unknown?
         *
         * \sa is_literally_true_or_false()
         */
        [[nodiscard]] auto test_literal(const Literal &) const -> LiteralIs;

        /**
         * Is the specified IntegerVariableCondition definitely true,
         * definitly false, or unknown?
         *
         * \sa is_literally_true_or_false()
         */
        [[nodiscard]] auto test_literal(const IntegerVariableCondition &) const -> LiteralIs;

        /**
         * A TrueLiteral is definitely true. Performance overload.
         */
        [[nodiscard]] inline auto test_literal(const TrueLiteral &) const -> LiteralIs
        {
            return LiteralIs::DefinitelyTrue;
        }

        /**
         * A FalseLiteral is definitely true. Performance overload.
         */
        [[nodiscard]] inline auto test_literal(const FalseLiteral &) const -> LiteralIs
        {
            return LiteralIs::DefinitelyFalse;
        }

        /**
         * Is the specified Literal definitely true? Exactly
         * `test_literal(lit) == LiteralIs::DefinitelyTrue`, but without
         * establishing which of the other two answers applies when it is not.
         *
         * That distinction is not free. `x != v` is settled as entailed by a
         * single in_domain, and test_literal then calls has_single_value purely
         * to tell DefinitelyFalse from Undecided; each bounds operator likewise
         * reads both bounds where entailment needs one. A caller that only asks
         * whether a literal holds should ask this instead: it is the same
         * question, with the part of the answer it was going to discard not
         * computed.
         *
         * \sa State::test_literal()
         */
        [[nodiscard]] auto literal_is_entailed(const Literal &) const -> bool;

        /**
         * Is the specified IntegerVariableCondition definitely true?
         *
         * \sa State::literal_is_entailed(const Literal &)
         */
        [[nodiscard]] auto literal_is_entailed(const IntegerVariableCondition &) const -> bool;

        /**
         * A TrueLiteral is entailed. Performance overload.
         */
        [[nodiscard]] inline auto literal_is_entailed(const TrueLiteral &) const -> bool
        {
            return true;
        }

        /**
         * A FalseLiteral is not entailed. Performance overload.
         */
        [[nodiscard]] inline auto literal_is_entailed(const FalseLiteral &) const -> bool
        {
            return false;
        }

        /**
         * Return the single value held by this IntegerVariableID, or throw
         * VariableDoesNotHaveUniqueValue.
         *
         * \sa State::optional_single_value()
         * \sa State::has_single_value()
         */
        [[nodiscard]] auto operator()(const IntegerVariableID &) const -> Integer;

        ///@}

        /**
         * \name CurrentState related functions
         */
        ///@{

        /**
         * Give a CurrentState of ourself, for passing to end users.
         */
        [[nodiscard]] auto current() -> CurrentState;

        ///@}

        /**
         * \name Constraint state related functions.
         */
        ///@{

        /**
         * Store a given std::any value as a constraint state that is accessible via
         * the returned handle and restores on backtrack.
         *
         * A slot is copied onto the trail the first time it is reached in each search
         * node, which for a propagator's own state is every node it runs in, so only
         * add state that genuinely has to backtrack. Data that must survive
         * backtracking (a cache of proof lines already emitted, say) or that never
         * changes after install is not constraint state at all: capture it in the
         * propagator, by shared_ptr if it is mutable.
         */
        [[nodiscard]] auto add_constraint_state(const ConstraintState c) -> ConstraintStateHandle;

        /**
         * Return the constraint state for the given handle. The first call for a
         * handle in an epoch saves the slot's value onto the trail, since what is
         * done with the reference cannot be seen from here.
         */
        [[nodiscard]] auto get_constraint_state(const ConstraintStateHandle h) const -> ConstraintState &;

        ///@}
    };
}

#endif
