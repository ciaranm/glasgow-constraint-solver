#include <gcs/exception.hh>
#include <gcs/innards/large_domain_guard.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/state.hh>
#include <gcs/innards/variable_id_utils.hh>
#include <gcs/problem.hh>
#include <util/overloaded.hh>

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <list>
#include <string>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <format>
#else
#include <fmt/core.h>
#endif

using namespace gcs;
using namespace gcs::innards;

using std::function;
using std::generator;
using std::get_if;
using std::list;
using std::make_optional;
using std::make_unique;
using std::move;
using std::nullopt;
using std::optional;
using std::pair;
using std::string;
using std::tuple;
using std::vector;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::format;
#else
using fmt::format;
#endif

namespace
{
    auto deview(const SimpleIntegerVariableID & var) -> tuple<SimpleIntegerVariableID, bool, Integer>
    {
        return tuple{var, false, 0_i};
    }

    auto deview(const ViewOfIntegerVariableID & var) -> tuple<SimpleIntegerVariableID, bool, Integer>
    {
        return tuple{var.actual_variable, var.negate_first, var.then_add};
    }

    auto deview(const ConstantIntegerVariableID & var) -> tuple<ConstantIntegerVariableID, bool, Integer>
    {
        return tuple{var, false, 0_i};
    }

    auto deview(const IntegerVariableID & var) -> tuple<DirectIntegerVariableID, bool, Integer>
    {
        return overloaded{
            [&](const SimpleIntegerVariableID & var) { return tuple{DirectIntegerVariableID{var}, false, 0_i}; },   //
            [&](const ConstantIntegerVariableID & var) { return tuple{DirectIntegerVariableID{var}, false, 0_i}; }, //
            [&](const ViewOfIntegerVariableID & var) {
                return tuple{DirectIntegerVariableID{var.actual_variable}, var.negate_first, var.then_add};
            }, //
        }
            .visit(var);
    }

    auto apply_view(Integer v, bool negate_first, Integer then_add) -> Integer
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
        return overloaded{
            sf, //
            cf  //
        }
            .visit(v);
    }
}

namespace
{
    // What a slot held before the epoch that saved it first changed it, and which
    // epoch had saved it before that, so that backtracking can put both back.
    template <typename T_>
    struct TrailEntry
    {
        unsigned long long index;
        unsigned long long previously_saved_in;
        T_ old_value;
    };

    // Where an epoch's saves begin on each trail, and the serial that marks a slot
    // as already saved in it.
    struct EpochMark
    {
        unsigned long long serial;
        std::size_t domain_trail_size;
        std::size_t constraint_state_trail_size;
    };
}

// There is one live copy of every domain and every constraint state, changed in
// place. A slot is saved onto its trail the first time it is about to change in an
// epoch, and backtracking pops the trail down to the epoch's mark, so entering an
// epoch costs nothing and leaving one costs what changed in it. saved_in records
// which epoch last saved each slot. Serials are never reused, so a sibling epoch at
// the same depth never mistakes a stale stamp for its own. Writes at the root
// epoch (serial 0) are never saved, because nothing backtracks past it.
struct State::Imp
{
    vector<IntervalSet<Integer>> domains{};
    vector<unsigned long long> domain_saved_in{};
    // Only the first domain_trail_size entries are live. The rest are kept, and
    // saving and restoring both copy-assign, so that each side reuses the storage
    // it already has rather than allocating and freeing a domain that has spilled
    // out of its inline intervals each time.
    vector<TrailEntry<IntervalSet<Integer>>> domain_trail{};
    std::size_t domain_trail_size = 0;

    vector<ConstraintState> constraint_states{};
    vector<unsigned long long> constraint_state_saved_in{};
    vector<TrailEntry<ConstraintState>> constraint_state_trail{};

    vector<EpochMark> epochs{EpochMark{0, 0, 0}};
    unsigned long long current_serial = 0;
    unsigned long long next_serial = 1;

    list<vector<function<auto()->void>>> on_backtracks{};
    vector<Literal> guesses{};
    vector<Literal> extra_proof_conditions{};

    // Called immediately before the first mutation of a domain, including one that
    // will leave it empty: the search backtracks out of a contradiction, so the
    // domain it emptied has to come back too.
    auto save_domain(unsigned long long index) -> void
    {
        if (domain_saved_in[index] != current_serial)
            save_domain_onto_trail(index);
    }

    // Out of line so that the test above is all that each change_state_for_* inlines.
    [[gnu::noinline]] auto save_domain_onto_trail(unsigned long long index) -> void
    {
        auto & saved_in = domain_saved_in[index];
        if (domain_trail_size == domain_trail.size())
            domain_trail.push_back(TrailEntry<IntervalSet<Integer>>{index, saved_in, domains[index]});
        else {
            auto & entry = domain_trail[domain_trail_size];
            entry.index = index;
            entry.previously_saved_in = saved_in;
            entry.old_value = domains[index];
        }
        ++domain_trail_size;
        saved_in = current_serial;
    }

    // A propagator reaches its constraint state through a mutable reference from a
    // const State, so there is no telling a read from a write: the first access in
    // an epoch saves it.
    auto save_constraint_state(unsigned long long index) -> void
    {
        auto & saved_in = constraint_state_saved_in[index];
        if (saved_in != current_serial) {
            constraint_state_trail.push_back(TrailEntry<ConstraintState>{index, saved_in, constraint_states[index]});
            saved_in = current_serial;
        }
    }
};

State::State() : _imp(make_unique<Imp>())
{
    _imp->on_backtracks.emplace_back();
}

State::State(State && other) noexcept : _imp(move(other._imp))
{
}

State::~State() = default;

auto State::clone() const -> State
{
    // The clone starts at a root of its own, holding what is live here now. Neither
    // caller backtracks it: one clones Problem's initial state, which is a root
    // already, and CurrentState::clone() only reads.
    auto result = State{};
    result._imp->domains = _imp->domains;
    result._imp->domain_saved_in.assign(_imp->domains.size(), 0);
    result._imp->constraint_states = _imp->constraint_states;
    result._imp->constraint_state_saved_in.assign(_imp->constraint_states.size(), 0);
    return result;
}

auto State::allocate_integer_variable_with_state(Integer lower, Integer upper) -> SimpleIntegerVariableID
{
    if (lower > upper)
        throw InvalidProblemDefinitionException{"variable created with lower bound greater than upper bound"};
    // Every route to a variable comes through here, including the auxiliaries
    // constraints mint for themselves, so this is the one place that can stop a
    // domain too wide for the proof model to be written (issue #852). It refuses
    // rather than narrowing: silently shrinking a declared domain would change
    // what the model means. An auxiliary may be wider than a declared variable,
    // because it may range over a view's values (Integer::max_auxiliary_value());
    // Problem holds declared domains to the bounded range itself.
    //
    // The numbers are spelled out because this message can reach someone who is
    // using the solver rather than working on it: naming only the constants
    // would send them to the source to find out what they are.
    if (lower < Integer::min_auxiliary_value() || upper > Integer::max_auxiliary_value())
        throw IntegerOverflow{format("auxiliary variable created with domain {}..{}, which is outside the widest supported "
                                     "auxiliary domain of {}..{} (Integer::min_auxiliary_value() .. "
                                     "Integer::max_auxiliary_value()); the proof model cannot be written for a domain "
                                     "this wide",
            lower.raw_value, upper.raw_value, Integer::min_auxiliary_value().raw_value, Integer::max_auxiliary_value().raw_value)};
    // A variable created inside an epoch would outlive the epoch, still holding
    // whatever its domain had become, so only the root may create one. The
    // autotabulation presolver, the one thing that creates a variable after
    // searching, backtracks to the root first.
    if (_imp->epochs.size() != 1)
        throw UnexpectedException{"variable created inside a search epoch"};
    _imp->domains.emplace_back(lower, upper);
    _imp->domain_saved_in.push_back(0);
    return SimpleIntegerVariableID{_imp->domains.size() - 1};
}

auto State::what_variable_id_will_be_created_next() const -> SimpleIntegerVariableID
{
    return SimpleIntegerVariableID{_imp->domains.size()};
}

auto State::state_of(const SimpleIntegerVariableID & v) -> IntervalSet<Integer> &
{
    return _imp->domains[v.index];
}

auto State::state_of(const SimpleIntegerVariableID & v) const -> const IntervalSet<Integer> &
{
    return _imp->domains[v.index];
}

auto State::state_of_for_iteration(const SimpleIntegerVariableID & v) const -> const IntervalSet<Integer> &
{
    return _imp->domains[v.index];
}

auto State::change_state_for_equal(const SimpleIntegerVariableID & var, Integer value) -> Inference
{
    auto & set = state_of(var);
    if (! set.contains(value))
        return Inference::Contradiction;
    if (set.lower() == set.upper())
        return Inference::NoChange;
    _imp->save_domain(var.index);
    set.clear();
    set.insert_at_end(value);
    return Inference::Instantiated;
}

auto State::change_state_for_not_equal(const SimpleIntegerVariableID & var, Integer value) -> Inference
{
    auto & set = state_of(var);
    if (! set.contains(value))
        return Inference::NoChange;
    if (set.lower() == set.upper())
        return Inference::Contradiction;
    bool is_bound = (value == set.lower() || value == set.upper());
    _imp->save_domain(var.index);
    set.erase(value);
    if (set.lower() == set.upper())
        return Inference::Instantiated;
    return is_bound ? Inference::BoundsChanged : Inference::InteriorValuesChanged;
}

auto State::change_state_for_less_than(const SimpleIntegerVariableID & var, Integer value) -> Inference
{
    auto & set = state_of(var);
    if (set.upper() < value)
        return Inference::NoChange;
    _imp->save_domain(var.index);
    set.erase_greater_than(value - 1_i);
    if (set.empty())
        return Inference::Contradiction;
    if (set.lower() == set.upper())
        return Inference::Instantiated;
    return Inference::BoundsChanged;
}

auto State::change_state_for_greater_than_or_equal(const SimpleIntegerVariableID & var, Integer value) -> Inference
{
    auto & set = state_of(var);
    if (set.lower() >= value)
        return Inference::NoChange;
    _imp->save_domain(var.index);
    set.erase_less_than(value);
    if (set.empty())
        return Inference::Contradiction;
    if (set.lower() == set.upper())
        return Inference::Instantiated;
    return Inference::BoundsChanged;
}

auto State::change_state_for_not_in_range(const SimpleIntegerVariableID & var, Integer lo, Integer hi) -> Inference
{
    if (lo > hi)
        return Inference::NoChange;
    auto & set = state_of(var);
    auto old_lower = set.lower(), old_upper = set.upper();
    // Cheap rejects first: the range cannot touch the domain if it sits entirely
    // outside the current bounds, and need not change anything if it falls wholly
    // in a gap (contains_any_of is O(intervals)).
    if (hi < old_lower || lo > old_upper)
        return Inference::NoChange;
    if (! set.contains_any_of(IntervalSet<Integer>{lo, hi}))
        return Inference::NoChange;
    _imp->save_domain(var.index);
    set.erase_range(lo, hi);
    if (set.empty())
        return Inference::Contradiction;
    if (set.lower() == set.upper())
        return Inference::Instantiated;
    return (set.lower() != old_lower || set.upper() != old_upper) ? Inference::BoundsChanged : Inference::InteriorValuesChanged;
}

auto State::change_state_for_in_range(const SimpleIntegerVariableID & var, Integer lo, Integer hi) -> Inference
{
    if (lo > hi)
        return Inference::Contradiction;
    auto & set = state_of(var);
    auto old_lower = set.lower(), old_upper = set.upper();
    if (old_lower >= lo && old_upper <= hi)
        return Inference::NoChange;
    _imp->save_domain(var.index);
    set.erase_less_than(lo);
    if (! set.empty())
        set.erase_greater_than(hi);
    if (set.empty())
        return Inference::Contradiction;
    if (set.lower() == set.upper())
        return Inference::Instantiated;
    return Inference::BoundsChanged;
}

namespace
{
    auto infer_equal_on_constant(Integer const_value, Integer value) -> Inference
    {
        return const_value == value ? Inference::NoChange : Inference::Contradiction;
    }

    auto infer_not_equal_on_constant(Integer const_value, Integer value) -> Inference
    {
        return const_value != value ? Inference::NoChange : Inference::Contradiction;
    }

    auto infer_less_than_on_constant(Integer const_value, Integer value) -> Inference
    {
        return const_value < value ? Inference::NoChange : Inference::Contradiction;
    }

    auto infer_greater_than_or_equal_on_constant(Integer const_value, Integer value) -> Inference
    {
        return const_value >= value ? Inference::NoChange : Inference::Contradiction;
    }
}

auto State::infer(const Literal & lit) -> Inference
{
    return overloaded{
        [&](const IntegerVariableCondition & cond) -> Inference { return infer(cond); }, //
        [&](const TrueLiteral &) { return Inference::NoChange; },                        //
        [&](const FalseLiteral &) { return Inference::Contradiction; }                   //
    }
        .visit(lit);
}

template <IntegerVariableIDLike VarType_>
auto State::infer(const VariableConditionFrom<VarType_> & cond) -> Inference
{
    switch (cond.op) {
        using enum VariableConditionOperator;
    case Equal: return infer_equal(cond.var, cond.value);
    case NotEqual: return infer_not_equal(cond.var, cond.value);
    case Less: return infer_less_than(cond.var, cond.value);
    case GreaterEqual: return infer_greater_than_or_equal(cond.var, cond.value);
    case InRange: return infer_in_range(cond.var, cond.value, cond.upper_value);
    case NotInRange: return infer_not_in_range(cond.var, cond.value, cond.upper_value);
    }
    throw NonExhaustiveSwitch{};
}

template <IntegerVariableIDLike VarType_>
auto State::infer_equal(const VarType_ & var, Integer value) -> Inference
{
    auto [actual_var, negate_first, then_add] = deview(var);
    auto adjusted = (negate_first ? -value + then_add : value - then_add);
    return visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_equal(v, adjusted); },
        [&](const ConstantIntegerVariableID & v) { return infer_equal_on_constant(v.const_value, adjusted); });
}

template <IntegerVariableIDLike VarType_>
auto State::infer_not_equal(const VarType_ & var, Integer value) -> Inference
{
    auto [actual_var, negate_first, then_add] = deview(var);
    auto adjusted = (negate_first ? -value + then_add : value - then_add);
    return visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_not_equal(v, adjusted); },
        [&](const ConstantIntegerVariableID & v) { return infer_not_equal_on_constant(v.const_value, adjusted); });
}

template <IntegerVariableIDLike VarType_>
auto State::infer_less_than(const VarType_ & var, Integer value) -> Inference
{
    auto [actual_var, negate_first, then_add] = deview(var);
    if (negate_first) {
        auto adjusted = -value + then_add + 1_i;
        return visit_actual(
            actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_greater_than_or_equal(v, adjusted); },
            [&](const ConstantIntegerVariableID & v) { return infer_greater_than_or_equal_on_constant(v.const_value, adjusted); });
    }
    else {
        auto adjusted = value - then_add;
        return visit_actual(
            actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_less_than(v, adjusted); },
            [&](const ConstantIntegerVariableID & v) { return infer_less_than_on_constant(v.const_value, adjusted); });
    }
}

template <IntegerVariableIDLike VarType_>
auto State::infer_greater_than_or_equal(const VarType_ & var, Integer value) -> Inference
{
    auto [actual_var, negate_first, then_add] = deview(var);
    if (negate_first) {
        auto adjusted = -value + then_add + 1_i;
        return visit_actual(
            actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_less_than(v, adjusted); },
            [&](const ConstantIntegerVariableID & v) { return infer_less_than_on_constant(v.const_value, adjusted); });
    }
    else {
        auto adjusted = value - then_add;
        return visit_actual(
            actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_greater_than_or_equal(v, adjusted); },
            [&](const ConstantIntegerVariableID & v) { return infer_greater_than_or_equal_on_constant(v.const_value, adjusted); });
    }
}

template <IntegerVariableIDLike VarType_>
auto State::infer_not_in_range(const VarType_ & var, Integer lo, Integer hi) -> Inference
{
    if (lo > hi)
        return Inference::NoChange;
    auto [actual_var, negate_first, then_add] = deview(var);
    // Map [lo, hi] from the view's frame back to the actual variable's frame. A
    // negated view reverses the order, so the endpoints swap; the result is still
    // a contiguous closed interval [alo, ahi] with alo <= ahi.
    auto alo = negate_first ? then_add - hi : lo - then_add;
    auto ahi = negate_first ? then_add - lo : hi - then_add;
    return visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_not_in_range(v, alo, ahi); },
        [&](const ConstantIntegerVariableID & v) {
            return (alo <= v.const_value && v.const_value <= ahi) ? Inference::Contradiction : Inference::NoChange;
        });
}

template <IntegerVariableIDLike VarType_>
auto State::infer_in_range(const VarType_ & var, Integer lo, Integer hi) -> Inference
{
    if (lo > hi)
        return Inference::Contradiction;
    auto [actual_var, negate_first, then_add] = deview(var);
    auto alo = negate_first ? then_add - hi : lo - then_add;
    auto ahi = negate_first ? then_add - lo : hi - then_add;
    return visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) { return change_state_for_in_range(v, alo, ahi); },
        [&](const ConstantIntegerVariableID & v) {
            return (alo <= v.const_value && v.const_value <= ahi) ? Inference::NoChange : Inference::Contradiction;
        });
}

auto State::guess(const Literal & lit) -> void
{
    switch (infer(lit)) {
    case Inference::NoChange:
    case Inference::BoundsChanged:
    case Inference::InteriorValuesChanged:
    case Inference::Instantiated:
        _imp->guesses.push_back(lit);
        break;

    [[unlikely]] case Inference::Contradiction:
        throw UnexpectedException{"couldn't infer a branch variable"};
    }
}

auto State::add_extra_proof_condition(const Literal & lit) -> void
{
    _imp->extra_proof_conditions.push_back(lit);
}

auto State::lower_bound(const IntegerVariableID var) const -> Integer
{
    // Fast path: the overwhelmingly common case is a plain
    // SimpleIntegerVariableID with no view, where we can read the stored
    // bound directly. This skips two std::variant visits (deview then the
    // overloaded visit), which profiling showed to dominate per-node time.
    if (const auto * simple = get_if<SimpleIntegerVariableID>(&var))
        return state_of(*simple).lower();
    auto [actual_var, negate_first, then_add] = deview(var);
    auto raw = overloaded{
        [&](const SimpleIntegerVariableID & v) { return negate_first ? state_of(v).upper() : state_of(v).lower(); }, //
        [&](const ConstantIntegerVariableID & v) { return v.const_value; }                                           //
    }
                   .visit(actual_var);
    return (negate_first ? -raw : raw) + then_add;
}

auto State::upper_bound(const IntegerVariableID var) const -> Integer
{
    if (const auto * simple = get_if<SimpleIntegerVariableID>(&var))
        return state_of(*simple).upper();
    auto [actual_var, negate_first, then_add] = deview(var);
    auto raw = overloaded{
        [&](const SimpleIntegerVariableID & v) { return negate_first ? state_of(v).lower() : state_of(v).upper(); }, //
        [&](const ConstantIntegerVariableID & v) { return v.const_value; }                                           //
    }
                   .visit(actual_var);
    return (negate_first ? -raw : raw) + then_add;
}

template <IntegerVariableIDLike VarType_>
auto State::bounds(const VarType_ & var) const -> pair<Integer, Integer>
{
    // Fast path for a plain SimpleIntegerVariableID with no view, skipping the
    // deview and visit_actual std::variant visits. Only the general
    // IntegerVariableID caller can hold a view or constant; the concrete
    // instantiations already avoid the variant machinery.
    if constexpr (std::is_same_v<VarType_, IntegerVariableID>) {
        if (const auto * simple = get_if<SimpleIntegerVariableID>(&var)) {
            const auto & set = state_of(*simple);
            return pair{set.lower(), set.upper()};
        }
    }
    auto [actual_var, negate_first, then_add] = deview(var);
    auto raw = visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) { return pair{state_of(v).lower(), state_of(v).upper()}; },
        [&](const ConstantIntegerVariableID & v) { return pair{v.const_value, v.const_value}; });
    if (negate_first)
        return pair{-raw.second + then_add, -raw.first + then_add};
    else
        return pair{raw.first + then_add, raw.second + then_add};
}

template <IntegerVariableIDLike VarType_>
auto State::in_domain(const VarType_ & var, const Integer val) const -> bool
{
    if constexpr (std::is_same_v<VarType_, IntegerVariableID>) {
        if (const auto * simple = get_if<SimpleIntegerVariableID>(&var))
            return state_of(*simple).contains(val);
    }
    auto [actual_var, negate_first, then_add] = deview(var);
    auto adjusted = (negate_first ? -val + then_add : val - then_add);
    return visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) { return state_of(v).contains(adjusted); },
        [&](const ConstantIntegerVariableID & v) { return v.const_value == adjusted; });
}

auto State::domain_has_holes(const IntegerVariableID var) const -> bool
{
    auto [actual_var, _1, _2] = deview(var);
    return overloaded{
        [&](const SimpleIntegerVariableID & v) { return state_of(v).has_holes(); }, //
        [](const ConstantIntegerVariableID &) { return false; }                     //
    }
        .visit(actual_var);
}

template <IntegerVariableIDLike VarType_>
auto State::optional_single_value(const VarType_ & var) const -> optional<Integer>
{
    if constexpr (std::is_same_v<VarType_, IntegerVariableID>) {
        if (const auto * simple = get_if<SimpleIntegerVariableID>(&var)) {
            const auto & set = state_of(*simple);
            if (set.lower() == set.upper())
                return make_optional(set.lower());
            return nullopt;
        }
    }
    auto [actual_var, negate_first, then_add] = deview(var);
    auto raw = visit_actual(
        actual_var,
        [&](const SimpleIntegerVariableID & v) -> optional<Integer> {
            const auto & set = state_of(v);
            if (set.lower() == set.upper())
                return make_optional(set.lower());
            return nullopt;
        },
        [&](const ConstantIntegerVariableID & v) -> optional<Integer> { return make_optional(v.const_value); });

    return raw.transform([negate_first = negate_first, then_add = then_add](Integer v) { return apply_view(v, negate_first, then_add); });
}

auto State::has_single_value(const IntegerVariableID var) const -> bool
{
    if (const auto * simple = get_if<SimpleIntegerVariableID>(&var)) {
        const auto & set = state_of(*simple);
        return set.lower() == set.upper();
    }
    auto [actual_var, _1, _2] = deview(var);
    return overloaded{
        [&](const SimpleIntegerVariableID & v) { return state_of(v).lower() == state_of(v).upper(); }, //
        [](const ConstantIntegerVariableID &) { return true; }                                         //
    }
        .visit(actual_var);
}

template <IntegerVariableIDLike VarType_>
auto State::domain_size(const VarType_ & var) const -> Integer
{
    if constexpr (std::is_same_v<VarType_, IntegerVariableID>) {
        if (const auto * simple = get_if<SimpleIntegerVariableID>(&var))
            return Integer(state_of(*simple).size());
    }
    auto [actual_var, _1, _2] = deview(var);
    return visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) { return Integer(state_of(v).size()); }, //
        [](const ConstantIntegerVariableID &) { return Integer{1}; });
}

template <IntegerVariableIDLike VarType_>
auto State::copy_of_values(const VarType_ & var) const -> IntervalSet<Integer>
{
    auto [actual_var, negate_first, then_add] = deview(var);
    auto raw = visit_actual(
        actual_var, [&](const SimpleIntegerVariableID & v) -> IntervalSet<Integer> { return state_of(v); },
        [&](const ConstantIntegerVariableID & v) -> IntervalSet<Integer> { return IntervalSet<Integer>{v.const_value, v.const_value}; });
    if (! negate_first && then_add == 0_i)
        return raw;
    IntervalSet<Integer> result;
    if (negate_first) {
        // Each stored interval [l, u] becomes [-u + then_add, -l + then_add],
        // and negation reverses the order, so iterate in reverse to keep
        // result intervals sorted for insert_at_end.
        std::vector<std::pair<Integer, Integer>> intervals;
        for (auto p : raw.each_interval())
            intervals.push_back(p);
        for (auto it = intervals.rbegin(); it != intervals.rend(); ++it)
            result.insert_at_end(-it->second + then_add, -it->first + then_add);
    }
    else {
        for (const auto & [l, u] : raw.each_interval())
            result.insert_at_end(l + then_add, u + then_add);
    }
    return result;
}

template <IntegerVariableIDLike VarType_>
auto State::domain_is_subset_of(const VarType_ & var, const IntervalSet<Integer> & set) const -> bool
{
    auto [actual_var, negate_first, then_add] = deview(var);
    if (negate_first) {
        // Negated views are rare, and the same story as domain_intersects_with:
        // materialise the view's values via copy_of_values, which handles the
        // negation and the re-sort it forces.
        return set.contains_all_of(copy_of_values(var));
    }
    return visit_actual(
        actual_var,
        [&](const SimpleIntegerVariableID & v) -> bool {
            // Common case: walk the stored interval set against `set` directly,
            // no copy.
            if (then_add == 0_i)
                return set.contains_all_of(state_of(v));
            // An offset would need an offset-aware merge-walk; materialise
            // instead, as domain_intersects_with does for the same reason.
            return set.contains_all_of(copy_of_values(var));
        },
        [&](const ConstantIntegerVariableID & v) -> bool { return set.contains(v.const_value + then_add); });
}

template <IntegerVariableIDLike VarType_>
auto State::domain_intersects_with(const VarType_ & var, const IntervalSet<Integer> & set) const -> bool
{
    auto [actual_var, negate_first, then_add] = deview(var);
    if (negate_first) {
        // Negated views are rare. Fall back to materialising the view's
        // values via copy_of_values, which already handles negation.
        return copy_of_values(var).contains_any_of(set);
    }
    return visit_actual(
        actual_var,
        [&](const SimpleIntegerVariableID & v) -> bool {
            // Common case: SimpleIntegerVariableID with no view offset. Walk
            // the stored interval set against `set` directly via IntervalSet's
            // merge-walk; no copy.
            if (then_add == 0_i)
                return state_of(v).contains_any_of(set);
            // Rare case: a non-trivial offset means we'd need an offset-aware
            // merge-walk. Fall back to materialising the shifted domain — the
            // copy cost is the price of a feature that almost no Element-style
            // caller actually exercises.
            return copy_of_values(var).contains_any_of(set);
        },
        [&](const ConstantIntegerVariableID & v) -> bool { return set.contains(v.const_value + then_add); });
}

auto State::domains_intersect(const IntegerVariableID & var1, const IntegerVariableID & var2) const -> bool
{
    // Fast path for the common no-view case (cf. the SimpleIntegerVariableID
    // fast paths above, #513): both plain SimpleIntegerVariableIDs walk the two
    // stored interval sets directly, skipping deview and the nested visit_actual
    // dispatch. This is a hot path for GAC element / count support checks.
    if (const auto * s1 = get_if<SimpleIntegerVariableID>(&var1))
        if (const auto * s2 = get_if<SimpleIntegerVariableID>(&var2))
            return state_of(*s1).contains_any_of(state_of(*s2));

    auto [actual1, neg1, add1] = deview(var1);
    auto [actual2, neg2, add2] = deview(var2);
    if (neg1 || neg2) {
        // Negated views are rare. Materialise one side's values via
        // copy_of_values (which handles negation) and reuse the
        // var-vs-IntervalSet path. Pick the negated side to materialise
        // so the other side stays in its stored form for the merge-walk
        // when possible.
        if (neg1)
            return domain_intersects_with(var2, copy_of_values(var1));
        else
            return domain_intersects_with(var1, copy_of_values(var2));
    }
    return visit_actual(
        actual1,
        [&](const SimpleIntegerVariableID & v1) -> bool {
            return visit_actual(
                actual2,
                [&](const SimpleIntegerVariableID & v2) -> bool {
                    // Common case: both Simple with no view offsets — walk
                    // the two stored interval sets in merge order without
                    // copying either side.
                    if (add1 == 0_i && add2 == 0_i)
                        return state_of(v1).contains_any_of(state_of(v2));
                    // At least one side has an offset; fall back to the
                    // IntervalSet overload. copy_of_values handles the offset.
                    return domain_intersects_with(var1, copy_of_values(var2));
                },
                [&](const ConstantIntegerVariableID & v2) -> bool { return in_domain(var1, v2.const_value + add2); });
        },
        [&](const ConstantIntegerVariableID & v1) -> bool { return in_domain(var2, v1.const_value + add1); });
}

namespace
{
    auto each_value_generator(IntervalSet<Integer> set, std::function<auto(Integer)->Integer> apply, bool descending_underlying) -> generator<Integer>
    {
        // Counted as the values are handed out rather than checked against the
        // domain's width up front: a caller that reads one value from a very
        // wide domain -- which is what a branching heuristic does -- is doing
        // nothing wrong, and only a caller that walks the whole thing is.
        LargeDomainIterationCounter guard{"the number of values one each_value_*() generator has yielded"};
        if (descending_underlying) {
            // A negated view maps the underlying domain order onto its own
            // reversed, so walking the stored set backwards is what yields the
            // view's values in ascending order. See the ascending() note in the
            // header: this costs nothing, where re-sorting afterwards would.
            for (auto i : set.each_reversed()) {
                guard.step();
                co_yield apply(i);
            }
        }
        else {
            for (auto i : set.each()) {
                guard.step();
                co_yield apply(i);
            }
        }
    }

    auto each_value_constant_generator(Integer val, std::function<auto(Integer)->Integer> apply) -> generator<Integer>
    {
        co_yield apply(val);
    }
}

template <IntegerVariableIDLike VarType_>
auto State::each_value_immutable(const VarType_ & var) const -> generator<Integer>
{
    auto [actual_var, negate_first, then_add] = deview(var);

    auto apply = [negate_first = negate_first, then_add = then_add](Integer v) -> Integer { return apply_view(v, negate_first, then_add); };

    return visit_actual(
        actual_var,
        [&, negate_first = negate_first](const SimpleIntegerVariableID & v) { return each_value_generator(state_of(v), apply, negate_first); },
        [&](const ConstantIntegerVariableID & v) { return each_value_constant_generator(v.const_value, apply); });
}

template <IntegerVariableIDLike VarType_>
auto State::each_value_mutable(const VarType_ & var) const -> generator<Integer>
{
    auto [actual_var, negate_first, then_add] = deview(var);

    auto apply = [negate_first = negate_first, then_add = then_add](Integer v) -> Integer { return apply_view(v, negate_first, then_add); };

    return visit_actual(
        actual_var,
        [&, negate_first = negate_first](const SimpleIntegerVariableID & v) { return each_value_generator(state_of(v), apply, negate_first); },
        [&](const ConstantIntegerVariableID & v) { return each_value_constant_generator(v.const_value, apply); });
}

auto State::operator()(const IntegerVariableID & i) const -> Integer
{
    if (auto result = optional_single_value(i))
        return *result;
    throw VariableDoesNotHaveUniqueValue{"Integer variable " + debug_string(i) + " does not have a unique value"};
}

auto State::new_epoch(bool subsearch) -> Timestamp
{
    _imp->current_serial = _imp->next_serial++;
    _imp->epochs.push_back(EpochMark{_imp->current_serial, _imp->domain_trail_size, _imp->constraint_state_trail.size()});
    _imp->on_backtracks.emplace_back();

    return Timestamp{
        _imp->epochs.size() - 1, _imp->guesses.size(), subsearch ? make_optional<unsigned long long>(_imp->extra_proof_conditions.size()) : nullopt};
}

auto State::backtrack(Timestamp t) -> void
{
    if (_imp->epochs.size() > t.when) {
        // Every epoch being left has its saves above the mark of the oldest of them,
        // so one pass down to that mark puts back what each slot held before it.
        const auto & mark = _imp->epochs[t.when];
        while (_imp->domain_trail_size > mark.domain_trail_size) {
            auto & entry = _imp->domain_trail[--_imp->domain_trail_size];
            _imp->domains[entry.index] = entry.old_value;
            _imp->domain_saved_in[entry.index] = entry.previously_saved_in;
        }
        auto & constraint_state_trail = _imp->constraint_state_trail;
        while (constraint_state_trail.size() > mark.constraint_state_trail_size) {
            auto & entry = constraint_state_trail.back();
            _imp->constraint_states[entry.index] = std::move(entry.old_value);
            _imp->constraint_state_saved_in[entry.index] = entry.previously_saved_in;
            constraint_state_trail.pop_back();
        }
        _imp->epochs.resize(t.when);
        _imp->current_serial = _imp->epochs.back().serial;
    }

    _imp->guesses.erase(_imp->guesses.begin() + t.how_many_guesses, _imp->guesses.end());
    if (t.how_many_extra_proof_conditions)
        _imp->extra_proof_conditions.erase(
            _imp->extra_proof_conditions.begin() + *t.how_many_extra_proof_conditions, _imp->extra_proof_conditions.end());

    while (_imp->on_backtracks.size() > t.when) {
        for (auto & f : _imp->on_backtracks.back())
            f();
        _imp->on_backtracks.pop_back();
    }
}

auto State::guesses() const -> generator<Literal>
{
    return [](const auto & extra_proof_conditions, const auto & guesses) -> generator<Literal> {
        for (auto & g : extra_proof_conditions)
            co_yield g;
        for (auto & g : guesses)
            co_yield g;
    }(_imp->extra_proof_conditions, _imp->guesses);
}

auto State::test_literal(const Literal & lit) const -> LiteralIs
{
    return overloaded{
        [&](const IntegerVariableCondition & cond) -> LiteralIs { return test_literal(cond); }, //
        [](const TrueLiteral &) { return LiteralIs::DefinitelyTrue; },                          //
        [](const FalseLiteral &) { return LiteralIs::DefinitelyFalse; }                         //
    }
        .visit(lit);
}

auto State::test_literal(const IntegerVariableCondition & cond) const -> LiteralIs
{
    switch (cond.op) {
        using enum VariableConditionOperator;
    case Equal:
        if (! in_domain(cond.var, cond.value))
            return LiteralIs::DefinitelyFalse;
        else if (has_single_value(cond.var))
            return LiteralIs::DefinitelyTrue;
        else
            return LiteralIs::Undecided;

    case Less:
        if (lower_bound(cond.var) < cond.value) {
            if (upper_bound(cond.var) < cond.value)
                return LiteralIs::DefinitelyTrue;
            else
                return LiteralIs::Undecided;
        }
        else
            return LiteralIs::DefinitelyFalse;

    case GreaterEqual:
        if (upper_bound(cond.var) >= cond.value) {
            if (lower_bound(cond.var) >= cond.value)
                return LiteralIs::DefinitelyTrue;
            else
                return LiteralIs::Undecided;
        }
        else
            return LiteralIs::DefinitelyFalse;

    case NotEqual:
        if (! in_domain(cond.var, cond.value))
            return LiteralIs::DefinitelyTrue;
        else if (has_single_value(cond.var))
            return LiteralIs::DefinitelyFalse;
        else
            return LiteralIs::Undecided;

    case InRange:
        if (lower_bound(cond.var) >= cond.value && upper_bound(cond.var) <= cond.upper_value)
            return LiteralIs::DefinitelyTrue;
        else if (! domain_intersects_with(cond.var, IntervalSet<Integer>{cond.value, cond.upper_value}))
            return LiteralIs::DefinitelyFalse;
        else
            return LiteralIs::Undecided;

    case NotInRange:
        if (! domain_intersects_with(cond.var, IntervalSet<Integer>{cond.value, cond.upper_value}))
            return LiteralIs::DefinitelyTrue;
        else if (lower_bound(cond.var) >= cond.value && upper_bound(cond.var) <= cond.upper_value)
            return LiteralIs::DefinitelyFalse;
        else
            return LiteralIs::Undecided;
    }

    throw NonExhaustiveSwitch{};
}

auto State::literal_is_entailed(const Literal & lit) const -> bool
{
    return overloaded{
        [&](const IntegerVariableCondition & cond) -> bool { return literal_is_entailed(cond); }, //
        [](const TrueLiteral &) { return true; },                                                 //
        [](const FalseLiteral &) { return false; }                                                //
    }
        .visit(lit);
}

// Each arm is the DefinitelyTrue arm of test_literal above, and nothing else: the
// reads that only separate DefinitelyFalse from Undecided are not made. For
// NotEqual that is a whole has_single_value call saved on the common answer, and
// for the bounds operators one of the two bounds. See the header for why a caller
// would want this rather than test_literal.
auto State::literal_is_entailed(const IntegerVariableCondition & cond) const -> bool
{
    switch (cond.op) {
        using enum VariableConditionOperator;
    case Equal:
        // Entailed exactly when the domain is the single value: that implies the
        // in_domain test_literal makes, and is one read rather than two.
        return optional_single_value(cond.var) == cond.value;

    case NotEqual: return ! in_domain(cond.var, cond.value);

    case Less: return upper_bound(cond.var) < cond.value;

    case GreaterEqual: return lower_bound(cond.var) >= cond.value;

    case InRange: return lower_bound(cond.var) >= cond.value && upper_bound(cond.var) <= cond.upper_value;

    case NotInRange: return ! domain_intersects_with(cond.var, IntervalSet<Integer>{cond.value, cond.upper_value});
    }

    throw NonExhaustiveSwitch{};
}

auto State::on_backtrack(std::function<auto()->void> f) -> void
{
    _imp->on_backtracks.back().push_back(move(f));
}

auto State::current() -> CurrentState
{
    return CurrentState{*this};
}

auto innards::State::add_constraint_state(const ConstraintState c) -> ConstraintStateHandle
{
    _imp->constraint_states.push_back(c);
    _imp->constraint_state_saved_in.push_back(0);
    return ConstraintStateHandle{static_cast<unsigned long>(_imp->constraint_states.size() - 1)};
}

auto innards::State::get_constraint_state(const ConstraintStateHandle h) const -> ConstraintState &
{
    _imp->save_constraint_state(h.index);
    return _imp->constraint_states[h.index];
}

namespace gcs
{
    template auto State::in_domain(const IntegerVariableID &, Integer) const -> bool;
    template auto State::in_domain(const SimpleIntegerVariableID &, Integer) const -> bool;
    template auto State::in_domain(const ViewOfIntegerVariableID &, Integer) const -> bool;
    template auto State::in_domain(const ConstantIntegerVariableID &, Integer) const -> bool;

    template auto State::optional_single_value(const IntegerVariableID &) const -> optional<Integer>;
    template auto State::optional_single_value(const SimpleIntegerVariableID &) const -> optional<Integer>;
    template auto State::optional_single_value(const ViewOfIntegerVariableID &) const -> optional<Integer>;
    template auto State::optional_single_value(const ConstantIntegerVariableID &) const -> optional<Integer>;

    template auto State::bounds(const IntegerVariableID & var) const -> pair<Integer, Integer>;
    template auto State::bounds(const SimpleIntegerVariableID & var) const -> pair<Integer, Integer>;
    template auto State::bounds(const ViewOfIntegerVariableID & var) const -> pair<Integer, Integer>;
    template auto State::bounds(const ConstantIntegerVariableID & var) const -> pair<Integer, Integer>;

    template auto State::domain_size(const IntegerVariableID &) const -> Integer;
    template auto State::domain_size(const SimpleIntegerVariableID &) const -> Integer;

    template auto State::each_value_immutable(const IntegerVariableID &) const -> generator<Integer>;
    template auto State::each_value_immutable(const SimpleIntegerVariableID &) const -> generator<Integer>;
    template auto State::each_value_immutable(const ViewOfIntegerVariableID &) const -> generator<Integer>;
    template auto State::each_value_immutable(const ConstantIntegerVariableID &) const -> generator<Integer>;

    template auto State::each_value_mutable(const IntegerVariableID &) const -> generator<Integer>;
    template auto State::each_value_mutable(const SimpleIntegerVariableID &) const -> generator<Integer>;
    template auto State::each_value_mutable(const ViewOfIntegerVariableID &) const -> generator<Integer>;
    template auto State::each_value_mutable(const ConstantIntegerVariableID &) const -> generator<Integer>;

    template auto State::copy_of_values(const IntegerVariableID &) const -> IntervalSet<Integer>;
    template auto State::copy_of_values(const SimpleIntegerVariableID &) const -> IntervalSet<Integer>;
    template auto State::copy_of_values(const ViewOfIntegerVariableID &) const -> IntervalSet<Integer>;
    template auto State::copy_of_values(const ConstantIntegerVariableID &) const -> IntervalSet<Integer>;

    template auto State::domain_intersects_with(const IntegerVariableID &, const IntervalSet<Integer> &) const -> bool;
    template auto State::domain_intersects_with(const SimpleIntegerVariableID &, const IntervalSet<Integer> &) const -> bool;
    template auto State::domain_intersects_with(const ViewOfIntegerVariableID &, const IntervalSet<Integer> &) const -> bool;
    template auto State::domain_intersects_with(const ConstantIntegerVariableID &, const IntervalSet<Integer> &) const -> bool;

    template auto State::domain_is_subset_of(const IntegerVariableID &, const IntervalSet<Integer> &) const -> bool;
    template auto State::domain_is_subset_of(const SimpleIntegerVariableID &, const IntervalSet<Integer> &) const -> bool;
    template auto State::domain_is_subset_of(const ViewOfIntegerVariableID &, const IntervalSet<Integer> &) const -> bool;
    template auto State::domain_is_subset_of(const ConstantIntegerVariableID &, const IntervalSet<Integer> &) const -> bool;

    template auto State::infer(const VariableConditionFrom<IntegerVariableID> &) -> Inference;
    template auto State::infer(const VariableConditionFrom<SimpleIntegerVariableID> &) -> Inference;
    template auto State::infer(const VariableConditionFrom<ViewOfIntegerVariableID> &) -> Inference;
    template auto State::infer(const VariableConditionFrom<ConstantIntegerVariableID> &) -> Inference;

    template auto State::infer_equal(const IntegerVariableID &, Integer) -> Inference;
    template auto State::infer_equal(const SimpleIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_equal(const ViewOfIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_equal(const ConstantIntegerVariableID &, Integer) -> Inference;

    template auto State::infer_not_equal(const IntegerVariableID &, Integer) -> Inference;
    template auto State::infer_not_equal(const SimpleIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_not_equal(const ViewOfIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_not_equal(const ConstantIntegerVariableID &, Integer) -> Inference;

    template auto State::infer_less_than(const IntegerVariableID &, Integer) -> Inference;
    template auto State::infer_less_than(const SimpleIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_less_than(const ViewOfIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_less_than(const ConstantIntegerVariableID &, Integer) -> Inference;

    template auto State::infer_greater_than_or_equal(const IntegerVariableID &, Integer) -> Inference;
    template auto State::infer_greater_than_or_equal(const SimpleIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_greater_than_or_equal(const ViewOfIntegerVariableID &, Integer) -> Inference;
    template auto State::infer_greater_than_or_equal(const ConstantIntegerVariableID &, Integer) -> Inference;

    template auto State::infer_not_in_range(const IntegerVariableID &, Integer, Integer) -> Inference;
    template auto State::infer_not_in_range(const SimpleIntegerVariableID &, Integer, Integer) -> Inference;
    template auto State::infer_not_in_range(const ViewOfIntegerVariableID &, Integer, Integer) -> Inference;
    template auto State::infer_not_in_range(const ConstantIntegerVariableID &, Integer, Integer) -> Inference;

    template auto State::infer_in_range(const IntegerVariableID &, Integer, Integer) -> Inference;
    template auto State::infer_in_range(const SimpleIntegerVariableID &, Integer, Integer) -> Inference;
    template auto State::infer_in_range(const ViewOfIntegerVariableID &, Integer, Integer) -> Inference;
    template auto State::infer_in_range(const ConstantIntegerVariableID &, Integer, Integer) -> Inference;
}
