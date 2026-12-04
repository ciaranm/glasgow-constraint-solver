#include <gcs/constraints/innards/tabulation.hh>
#include <gcs/exception.hh>
#include <gcs/expression.hh>
#include <gcs/innards/environment.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/state.hh>

#include <algorithm>
#include <cstdlib>

#include <util/enumerate.hh>
#include <util/overloaded.hh>

using namespace gcs;
using namespace gcs::innards;

using std::function;
using std::get_if;
using std::move;
using std::nullopt;
using std::optional;
using std::size_t;
using std::string;
using std::vector;
using std::ranges::find;
using std::ranges::stable_sort;

namespace
{
    auto condition_holds_at(const IntegerVariableCondition & cond, Integer val) -> bool
    {
        switch (cond.op) {
            using enum VariableConditionOperator;
        case Equal: return val == cond.value;
        case NotEqual: return val != cond.value;
        case GreaterEqual: return val >= cond.value;
        case Less: return val < cond.value;
        case InRange: return val >= cond.value && val <= cond.upper_value;
        case NotInRange: return val < cond.value || val > cond.upper_value;
        }
        throw NonExhaustiveSwitch{};
    }
}

auto gcs::innards::build_table_in_proof(const vector<IntegerVariableID> & vars, const vector<DeterminedVariable> & determined_vars,
    const optional<TabulationReification> & reification, const function<auto(const vector<Integer> &)->bool> & accept, const string & selector_name,
    const string & comment, State & state, ProofLogger * const logger) -> optional<ExtensionalData>
{
    // a reification variable is branched on first, so that its Free values
    // can cut their whole subtree down to one wildcard tuple.
    optional<size_t> reification_pos;
    if (reification) {
        auto where = find(vars, reification->var);
        if (where == vars.end())
            throw UnexpectedException{"tabulation reification variable is not among the variables being enumerated"};
        reification_pos = static_cast<size_t>(where - vars.begin());
    }

    // the proof's case split branches once per enumeration tree node, so branch
    // on small domains first to minimise the internal node count. If a
    // functionally determined variable is available, the largest-domained one
    // goes last instead, and its whole level of the tree is skipped: the
    // header explains why the case split still closes there.
    optional<size_t> determined_last;
    const DeterminedVariable * determined_choice = nullptr;
    for (const auto & d : determined_vars) {
        auto where = find(vars, d.var);
        if (where == vars.end())
            throw UnexpectedException{"tabulation determined variable is not among the variables being enumerated"};
        auto pos = static_cast<size_t>(where - vars.begin());
        if (pos == reification_pos)
            throw UnexpectedException{"tabulation reification variable cannot be claimed as determined"};
        if ((! determined_last) || state.domain_size(vars[pos]) > state.domain_size(vars[*determined_last])) {
            determined_last = pos;
            determined_choice = &d;
        }
    }

    vector<size_t> order;
    for (size_t idx = 0; idx < vars.size(); ++idx)
        if (idx != determined_last && idx != reification_pos)
            order.push_back(idx);
    stable_sort(order, {}, [&](size_t idx) { return state.domain_size(vars[idx]); });
    if (reification_pos)
        order.insert(order.begin(), *reification_pos);
    if (determined_last)
        order.push_back(*determined_last);

    vector<vector<IntegerOrWildcard>> permitted;
    vector<Integer> assignment(vars.size(), 0_i);
    size_t depth = 0;

    auto future_var_id = state.what_variable_id_will_be_created_next();

    // How many leaves the enumeration tree has below a node at this depth,
    // capped: the product of the remaining variables' domain sizes. A `cases`
    // line over a subtree branches about once per node of it, and VeriPB gives
    // up beyond 65,536 branches, so a subtree bigger than this is split at its
    // root by RUP instead.
    constexpr unsigned long long max_cases_leaves = 8192;
    auto leaves_below = [&](size_t from_depth) -> unsigned long long {
        unsigned long long leaves = 1;
        for (size_t idx = from_depth; idx < order.size(); ++idx) {
            leaves *= state.domain_size(vars[order[idx]]).raw_value;
            if (leaves > max_cases_leaves)
                return max_cases_leaves + 1;
        }
        return leaves;
    };

    // Whether any branch has enumerated the determined variable's level rather
    // than skipping it (an Iff's negated side does). Until one has, the
    // determined variable stays out of the `cases` lists: unit propagation
    // pins it in every branch, and listing it would name an equality atom for
    // every value of its domain, two definition lines each, for nothing.
    bool determined_enumerated = false;

    WPBSum trail;
    auto record = [&](ProofLogger * const logger, size_t n_assigned) {
        vector<IntegerOrWildcard> tuple(vars.size(), Wildcard{});
        for (size_t k = 0; k < n_assigned; ++k)
            tuple[order[k]] = assignment[order[k]];
        permitted.push_back(move(tuple));

        if (logger && logger->get_assertion_level() == AssertionLevel::Off) {
            Integer sel_value(permitted.size() - 1);
            logger->names_and_ids_tracker().create_literals_for_introduced_variable_value(future_var_id, sel_value, selector_name);
            trail += 1_i * (future_var_id == sel_value);

            WPBSum forward_implication, reverse_implication;
            forward_implication += Integer(n_assigned) * (future_var_id != sel_value);
            reverse_implication += 1_i * (future_var_id == sel_value);

            for (const auto & [idx, entry] : enumerate(permitted.back()))
                if (const auto * val = get_if<Integer>(&entry)) {
                    forward_implication += 1_i * (vars[idx] == *val);
                    reverse_implication += 1_i * (vars[idx] != *val);
                }

            logger->emit_red_proof_line(
                forward_implication >= Integer(n_assigned), {{future_var_id == sel_value, FalseLiteral{}}}, ProofLevel::Current);
            logger->emit_red_proof_line(reverse_implication >= 1_i, {{future_var_id == sel_value, TrueLiteral{}}}, ProofLevel::Current);
        }
    };

    function<void(ProofLogger * const, TabulationBranch)> search = [&](ProofLogger * const logger, TabulationBranch branch) {
        if (depth == vars.size()) {
            if (accept(assignment))
                record(logger, vars.size());
        }
        else if (determined_last && depth == vars.size() - 1 && TabulationBranch::Holds == branch) {
            // the one remaining variable is functionally determined by the
            // assigned prefix: no iteration over its domain. The candidate is
            // still checked against the domain and the acceptance test, so a
            // wrong value() cannot inject a bad tuple; a wrongly missed one
            // fails verification at the enclosing `cases` line.
            if (auto val = determined_choice->value(assignment); val && state.in_domain(vars[order[depth]], *val)) {
                assignment[order[depth]] = *val;
                if (accept(assignment))
                    record(logger, vars.size());
            }
        }
        else {
            if (determined_last && depth == vars.size() - 1)
                determined_enumerated = true;
            for (auto val : state.each_value_mutable(vars[order[depth]])) {
                assignment[order[depth]] = val;
                auto child_branch = branch;
                if (reification && 0 == depth) {
                    child_branch = reification->branch(val);
                    if (TabulationBranch::Free == child_branch) {
                        // every completion of this reification value is
                        // accepted: one tuple, wildcard everywhere else,
                        // covers the whole subtree, and its reverse
                        // implication closes that branch of the enclosing
                        // `cases` line without the subtree ever being visited.
                        record(logger, depth + 1);
                        continue;
                    }
                }
                ++depth;
                search(logger, child_branch);
                --depth;
            }
        }

        // The subtree below this node is a case split over the remaining
        // variables' values: every complete assignment is either rejected by
        // the encoding outright or selects its tuple through the tuple's
        // reverse implication, and a determined variable is pinned by the
        // rest. So the largest subtree small enough for VeriPB's branch limit
        // is one `cases` line, and a node above it is RUP from its children's
        // lines, as every node used to be.
        if (logger && logger->get_assertion_level() == AssertionLevel::Off) {
            auto subtree_leaves = leaves_below(depth);
            if (subtree_leaves <= max_cases_leaves && (0 == depth || leaves_below(depth - 1) > max_cases_leaves)) {
                WPBSum backtrack = trail;
                for (size_t idx = 0; idx < depth; ++idx)
                    backtrack += 1_i * (vars[order[idx]] != assignment[order[idx]]);
                vector<ProofLiteralOrFlag> remaining_values;
                for (size_t idx = depth; idx < order.size(); ++idx) {
                    if (determined_last && idx == order.size() - 1 && ! determined_enumerated)
                        continue;
                    for (auto val : state.each_value_mutable(vars[order[idx]]))
                        remaining_values.emplace_back(ProofLiteral{vars[order[idx]] == val});
                }
                logger->emit_cases_proof_line_under_reason({}, move(backtrack) >= 1_i, remaining_values, ProofLevel::Current);
            }
            else if (subtree_leaves > max_cases_leaves) {
                WPBSum backtrack = trail;
                for (size_t idx = 0; idx < depth; ++idx)
                    backtrack += 1_i * (vars[order[idx]] != assignment[order[idx]]);
                logger->emit_rup_proof_line(backtrack >= 1_i, ProofLevel::Current);
            }
        }
    };

    if (logger && logger->get_assertion_level() == AssertionLevel::Off)
        logger->emit_proof_comment(comment);
    search(logger, TabulationBranch::Holds);

    if (permitted.empty())
        return nullopt;

    auto sel = state.allocate_integer_variable_with_state(0_i, Integer(permitted.size() - 1));
    if (sel != future_var_id)
        throw UnexpectedException{"something went horribly wrong with variable IDs"};

    // `sel` remains a State variable because the derivation above introduced its
    // literals against that identity; the propagator no longer uses it.
    auto n_tuples = permitted.size();
    // No shared support masks, for the same reason AutoTable::run() passes none:
    // Propagators::shared_derived_data() keys them on the address of the tupleset
    // they were derived from, and `permitted` was built here and is about to be
    // moved into the single propagator that reads it. Two tabulations of the same
    // relation produce equal tuples at different addresses, so there is nothing
    // for a second caller to find. Table::prepare shares because its tuples come
    // from the user, who can hand the same buffer to twenty constraints.
    return ExtensionalData{vector<IntegerVariableID>{vars}, move(permitted), ExtensionalLiveTuples::create(state, n_tuples),
        ExtensionalCompactTable::create_for_auto(state, n_tuples)};
}

auto gcs::innards::reify_tabulation(const ReificationCondition & reif, TabulationVariables & enum_vars,
    function<auto(const vector<Integer> &)->bool> base_accept, vector<DeterminedVariable> base_determined) -> ReifiedTabulation
{
    return overloaded{                                                                                                    //
        [&](const reif::MustHold &) -> ReifiedTabulation { return {move(base_accept), move(base_determined), nullopt}; }, //
        [&](const reif::MustNotHold &) -> ReifiedTabulation {
            return {[base_accept = move(base_accept)](const vector<Integer> & vals) { return ! base_accept(vals); }, {}, nullopt};
        },
        [&](const reif::If & r) -> ReifiedTabulation {
            auto pcond = enum_vars.position_of(r.cond.var);
            std::erase_if(base_determined, [&](const DeterminedVariable & d) { return d.var == r.cond.var; });
            return {[base_accept = move(base_accept), cond = r.cond, pcond](
                        const vector<Integer> & vals) { return (! condition_holds_at(cond, vals[pcond])) || base_accept(vals); },
                move(base_determined),
                TabulationReification{r.cond.var,
                    [cond = r.cond](Integer val) { return condition_holds_at(cond, val) ? TabulationBranch::Holds : TabulationBranch::Free; }}};
        },
        [&](const reif::NotIf & r) -> ReifiedTabulation {
            auto pcond = enum_vars.position_of(r.cond.var);
            return {[base_accept = move(base_accept), cond = r.cond, pcond](
                        const vector<Integer> & vals) { return (! condition_holds_at(cond, vals[pcond])) || ! base_accept(vals); },
                {}, TabulationReification{r.cond.var, [cond = r.cond](Integer val) {
                                              return condition_holds_at(cond, val) ? TabulationBranch::Negated : TabulationBranch::Free;
                                          }}};
        },
        [&](const reif::Iff & r) -> ReifiedTabulation {
            auto pcond = enum_vars.position_of(r.cond.var);
            std::erase_if(base_determined, [&](const DeterminedVariable & d) { return d.var == r.cond.var; });
            return {[base_accept = move(base_accept), cond = r.cond, pcond](
                        const vector<Integer> & vals) { return condition_holds_at(cond, vals[pcond]) == base_accept(vals); },
                move(base_determined),
                TabulationReification{r.cond.var,
                    [cond = r.cond](Integer val) { return condition_holds_at(cond, val) ? TabulationBranch::Holds : TabulationBranch::Negated; }}};
        }}
        .visit(reif);
}

auto gcs::innards::default_tabulation_threshold() -> long long
{
    // 100 by default: a guess, see the header. A malformed override is ignored
    // with a warning, and one past long long is clamped (it already means
    // "always tabulate"); see environment.hh.
    static const long long threshold = count_as_long_long(non_negative_count_from_environment("GCS_TABULATION_THRESHOLD", 100));
    return threshold;
}

auto gcs::innards::want_tabulation(const std::variant<consistency::Auto, consistency::BC, consistency::Tabulated> & level,
    const vector<IntegerVariableID> & enum_vars, const vector<DeterminedVariable> & determined_vars, const State & initial_state) -> bool
{
    return overloaded{                                        //
        [&](const consistency::Tabulated &) { return true; }, //
        [&](const consistency::BC &) { return false; },       //
        [&](const consistency::Auto &) {
            // build_table_in_proof skips the largest-domained determined
            // variable's level (picked the same way here, first of equal
            // maxima), so neither the enumeration nor the proof derivation
            // pays for it: leave it out of the budget.
            optional<IntegerVariableID> skip;
            for (const auto & d : determined_vars)
                if ((! skip) || initial_state.domain_size(d.var) > initial_state.domain_size(*skip))
                    skip = d.var;

            long long size = 1;
            for (const auto & v : enum_vars)
                if (v != skip && mul_overflows(size, initial_state.domain_size(v).raw_value, &size))
                    return false;
            return size <= default_tabulation_threshold();
        }}
        .visit(level);
}

auto gcs::innards::want_tabulation(
    const std::variant<consistency::Auto, consistency::BC, consistency::GAC, consistency::Dynamic, consistency::Tabulated> & level,
    const vector<IntegerVariableID> & enum_vars, const vector<DeterminedVariable> & determined_vars, const State & initial_state) -> bool
{
    return overloaded{                                       //
        [&](const consistency::GAC &) { return false; },     //
        [&](const consistency::Dynamic &) { return false; }, //
        [&](const auto & other) {
            return want_tabulation(
                std::variant<consistency::Auto, consistency::BC, consistency::Tabulated>{other}, enum_vars, determined_vars, initial_state);
        }}
        .visit(level);
}
