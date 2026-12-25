#include <gcs/constraint.hh>
#include <gcs/constraints/in.hh>
#include <gcs/exception.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/propagators.hh>
#include <gcs/innards/state.hh>
#include <gcs/presolver.hh>
#include <gcs/problem.hh>

#include <gcs/constraints/linear.hh>

#include <util/overloaded.hh>

#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <format>
#else
#include <fmt/core.h>
#endif

#include <algorithm>
#include <deque>
#include <regex>
#include <tuple>
#include <unordered_set>

using namespace gcs;
using namespace gcs::innards;

using std::deque;
using std::generator;
using std::make_unique;
using std::move;
using std::nullopt;
using std::optional;
using std::regex;
using std::regex_match;
using std::size_t;
using std::smatch;
using std::string;
using std::to_string;
using std::tuple;
using std::unique_ptr;
using std::unordered_set;
using std::vector;
using std::ranges::minmax_element;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::format;
#else
using fmt::format;
#endif

NamingError::NamingError(const string & w) : MessageException(w)
{
}

struct Problem::Imp
{
    State initial_state{};
    deque<unique_ptr<Constraint>> constraints{};
    deque<tuple<SimpleIntegerVariableID, Integer, Integer, string>> integer_variables{};
    deque<unique_ptr<Presolver>> presolvers{};
    vector<IntegerVariableID> problem_variables{};
    optional<Objective> optional_objective{};
    unordered_set<string> names;
    unsigned long long next_anon_variable = 0;
    unsigned long long next_constraint_number = 0;
};

Problem::Problem() : _imp(make_unique<Imp>())
{
}

Problem::~Problem() = default;

auto Problem::check_name(const string & name) -> const string &
{
    // Basic regex to check valid characters
    regex allowed{R"(_*[a-zA-Z][a-zA-Z0-9\[\]_\-\{\}]*)"};

    smatch m;
    if (! regex_match(name, m, allowed))
        throw NamingError{"Illegal variable name '" + name + "'"};

    // Use a stack to check for balanced brackets
    deque<char> stack;
    for (char c : name) {
        if (c == '[' || c == '{') {
            stack.push_back(c);
        }
        else if (c == ']' || c == '}') {
            if (stack.empty())
                throw NamingError{"Unbalanced brackets in variable name '" + name + "'"};
            char open = stack.back();
            stack.pop_back();
            if ((c == ']' && open != '[') || (c == '}' && open != '{'))
                throw NamingError{"Mismatched brackets in variable name '" + name + "'"};
        }
    }
    if (! stack.empty())
        throw NamingError{"Unbalanced brackets in variable name '" + name + "'"};

    // The name is valid, but check for duplicates. Return a reference to the
    // interned copy in _imp->names (whose elements have stable addresses for the
    // set's lifetime) rather than to the caller's argument, so that a NamedConstraint
    // can hold a string_view into it that stays valid for the whole solve.
    auto [it, inserted] = _imp->names.insert(name);
    if (! inserted)
        throw NamingError{"Duplicate variable name '" + name + "'"};

    return *it;
}

namespace
{
    // A declared domain is an input, so it must lie in the bounded range
    // (dev_docs/integer-ranges.md). State allows auxiliaries further, so this
    // is checked here rather than there. The numbers are spelled out because
    // this message reaches people using the solver rather than working on it.
    auto require_declared_domain_bounded(Integer lower, Integer upper) -> void
    {
        if (lower < Integer::min_bounded_value() || upper > Integer::max_bounded_value())
            throw innards::IntegerOverflow{format("variable created with domain {}..{}, which is outside the widest supported domain of {}..{} "
                                                  "(Integer::min_bounded_value() .. Integer::max_bounded_value())",
                lower.raw_value, upper.raw_value, Integer::min_bounded_value().raw_value, Integer::max_bounded_value().raw_value)};
    }
}

auto Problem::create_integer_variable(Integer lower, Integer upper, const optional<string> & name) -> SimpleIntegerVariableID
{
    if (lower > upper)
        throw InvalidProblemDefinitionException{"variable has lower bound > upper bound"};
    require_declared_domain_bounded(lower, upper);

    auto result = _imp->initial_state.allocate_integer_variable_with_state(lower, upper);
    _imp->integer_variables.emplace_back(result, lower, upper, name ? check_name(*name) : "_" + to_string(++_imp->next_anon_variable));
    _imp->problem_variables.push_back(result);
    return result;
}

auto Problem::create_integer_variable(const vector<Integer> & domain, const optional<string> & name) -> SimpleIntegerVariableID
{
    if (domain.empty())
        throw InvalidProblemDefinitionException{"variable has empty domain"};

    auto [min, max] = minmax_element(domain);
    require_declared_domain_bounded(*min, *max);

    auto result = _imp->initial_state.allocate_integer_variable_with_state(*min, *max);
    _imp->integer_variables.emplace_back(result, *min, *max, name ? check_name(*name) : "_" + to_string(++_imp->next_anon_variable));
    _imp->problem_variables.push_back(result);

    post(In{result, domain});

    return result;
}

auto Problem::create_integer_variable_vector(size_t how_many, Integer lower, Integer upper, const optional<string> & name)
    -> vector<IntegerVariableID>
{
    vector<IntegerVariableID> result;
    result.reserve(how_many);
    for (size_t n = 0; n < how_many; ++n)
        result.push_back(create_integer_variable(lower, upper, name.transform([&](const string & s) { return s + "[" + to_string(n) + "]"; })));
    return result;
}

auto Problem::create_state_for_new_search(ProofModel * const model) const -> State
{
    auto result = _imp->initial_state.clone();
    if (model) {
        for (auto & [id, lower, upper, name] : _imp->integer_variables)
            model->set_up_integer_variable(id, lower, upper, name, nullopt);
    }
    return result;
}

auto Problem::post(const Constraint & c) -> void
{
    auto cloned = c.clone();
    cloned->set_constraint_id(NumberedConstraint{++_imp->next_constraint_number});
    _imp->constraints.push_back(std::move(cloned));
}

auto Problem::post_named(const Constraint & c, const string & name) -> void
{
    auto cloned = c.clone();
    cloned->set_constraint_id(NamedConstraint{check_name(name)});
    _imp->constraints.push_back(std::move(cloned));
}

auto Problem::post_autonumbered(const Constraint & c, unsigned long long expected_number) -> void
{
    // Re-post a constraint that was auto-numbered `_expected_number` (e.g. when
    // reading a .scp back in). The label is reproduced by Problem's own
    // auto-numbering rather than passed as a name -- `_N` names are reserved, so
    // post_named rejects them -- but we validate that the number Problem is
    // about to assign matches, so any drift in post order fails loudly here
    // instead of silently relabelling the constraint.
    if (expected_number != _imp->next_constraint_number + 1)
        throw NamingError{"asked to auto-number constraint _" + to_string(expected_number) + ", but the next auto-number is _" +
            to_string(_imp->next_constraint_number + 1)};
    post(c);
}

auto Problem::post(SumLessThanEqual<Weighted<IntegerVariableID>> expr) -> void
{
    post(LinearLessThanEqual(move(expr.lhs), expr.rhs));
}

auto Problem::post_named(SumLessThanEqual<Weighted<IntegerVariableID>> expr, const string & name) -> void
{
    post_named(LinearLessThanEqual(move(expr.lhs), expr.rhs), name);
}

auto Problem::post(SumEquals<Weighted<IntegerVariableID>> expr) -> void
{
    post(LinearEquality(move(expr.lhs), expr.rhs));
}

auto Problem::post_named(SumEquals<Weighted<IntegerVariableID>> expr, const string & name) -> void
{
    post_named(LinearEquality(move(expr.lhs), expr.rhs), name);
}

auto Problem::add_presolver(const Presolver & p) -> void
{
    _imp->presolvers.push_back(p.clone());
}

auto Problem::create_propagators(State & state, Stats & stats, ProofModel * const optional_proof_model) const -> Propagators
{
    Propagators result{stats};
    for (auto & c : _imp->constraints) {
        auto cc = c->clone();
        // clone() is deliberately id-agnostic; each post/install site sets the id.
        // post() assigns a fresh number; here we preserve the original's, since
        // define_proof_model builds @c[id][...] labels that must match the .scp.
        cc->set_constraint_id(c->constraint_id());
        // One provenance comment per constraint: install() emits this
        // constraint's OPB rows (near enough) contiguously after it.
        if (optional_proof_model)
            optional_proof_model->begin_constraint_block_comment(cc->constraint_type(), cc->constraint_id());
        result.set_installing_constraint(cc->constraint_id());
        move(*cc).install(result, state, optional_proof_model);
    }
    result.set_installing_constraint(nullopt);

    return result;
}

auto Problem::each_presolver() const -> generator<Presolver &>
{
    for (auto & p : _imp->presolvers)
        co_yield *p;
}

auto Problem::minimise(IntegerVariableID var) -> void
{
    _imp->optional_objective = Objective{var, ObjectiveDirection::Minimise};
}

auto Problem::maximise(IntegerVariableID var) -> void
{
    _imp->optional_objective = Objective{var, ObjectiveDirection::Maximise};
}

auto Problem::optional_objective() const -> optional<Objective>
{
    return _imp->optional_objective;
}

auto Problem::all_normal_variables() const -> const vector<IntegerVariableID> &
{
    return _imp->problem_variables;
}

auto Problem::each_variable_with_bounds_and_name() const -> generator<tuple<IntegerVariableID, Integer, Integer, string>>
{
    return [](const auto & integer_variables) -> generator<tuple<IntegerVariableID, Integer, Integer, string>> {
        for (auto & v : integer_variables)
            co_yield v;
    }(_imp->integer_variables);
}

auto Problem::each_constraint() const -> generator<const Constraint &>
{
    return [](const auto & constraints) -> generator<const Constraint &> {
        for (const auto & c : constraints)
            co_yield *c;
    }(_imp->constraints);
}
