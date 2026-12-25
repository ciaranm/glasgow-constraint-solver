#include <gcs/innards/assertion_hints.hh>
#include <gcs/innards/integer_overflow.hh>
#include <gcs/innards/interval_tree.hh>
#include <gcs/innards/proofs/bits_encoding.hh>
#include <gcs/innards/proofs/hints.hh>
#include <gcs/innards/proofs/names_and_ids_tracker.hh>
#include <gcs/innards/proofs/pol_builder.hh>
#include <gcs/innards/proofs/proof_error.hh>
#include <gcs/innards/proofs/proof_line-fwd.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/innards/proofs/proof_model.hh>
#include <gcs/innards/proofs/proof_only_variables-fwd.hh>
#include <gcs/innards/proofs/proof_only_variables.hh>
#include <gcs/innards/proofs/simplify_literal.hh>
#include <gcs/innards/variable_id_utils.hh>

#include <algorithm>
#include <cstdlib>
#include <exception>
#include <fstream>
#include <gcs/proof.hh>
#include <list>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#include <nlohmann/json.hpp>

#include <version>

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
#include <format>
#include <print>
#else
#include <fmt/core.h>
#endif

#include <util/overloaded.hh>

using namespace gcs;
using namespace gcs::innards;

using std::any_of;
using std::fstream;
using std::function;
using std::generator;
using std::get_if;
using std::ios;
using std::ios_base;
using std::list;
using std::make_shared;
using std::make_unique;
using std::map;
using std::max;
using std::min;
using std::nullopt;
using std::optional;
using std::pair;
using std::set;
using std::shared_ptr;
using std::string;
using std::stringstream;
using std::to_string;
using std::unordered_map;
using std::variant;
using std::vector;
using std::visit;
using std::ranges::sort;

#if defined(__cpp_lib_print) && defined(__cpp_lib_format)
using std::format;
using std::print;
#else
using fmt::format;
using fmt::print;
#endif

namespace
{
    /**
     * How wide a variable's definition range has to be before an at-least-one
     * over it is stated as an interval cover rather than one term per value.
     *
     * See need_constraint_saying_variable_takes_at_least_one_value_over_cover for
     * why this is a threshold rather than an unconditional rewrite. The value only
     * has to separate "a domain someone wrote out by hand" from "a domain nobody
     * could name" --- every case the cover exists for is orders of magnitude above
     * it --- so it is not tuned, and no measurement here is sensitive to it.
     */
    const auto at_least_one_cover_threshold = 100_i;

    // These three tables are read on every literal rendered into every proof
    // line, so they are hashed rather than tree-ordered. Nothing iterates
    // them. The hashes just have to spread structured small integers; the
    // magic constant is the usual 64-bit golden-ratio mix.
    constexpr auto hash_combine(std::size_t seed, std::size_t v) -> std::size_t
    {
        return seed ^ (v + 0x9e3779b97f4a7c15ULL + (seed << 6) + (seed >> 2));
    }

    struct HashSimpleOrProofOnlyVariable
    {
        [[nodiscard]] auto operator()(const SimpleOrProofOnlyIntegerVariableID & id) const -> std::size_t
        {
            return visit(overloaded{//
                             [&](const SimpleIntegerVariableID & v) { return hash_combine(1, v.index); },
                             [&](const ProofOnlySimpleIntegerVariableID & v) { return hash_combine(2, v.index); }},
                id);
        }
    };

    // A variable's atoms, one table per condition family, storing only the
    // positive polarity (the negative-op condition is the flipped literal:
    // every allocation registers the pair together). Read on every condition
    // rendered into every proof line, hence value-keyed tables per variable
    // rather than one big map over whole condition objects.
    // The two halves of an atom's defining reification: forward and reverse
    // lines (or, for a direct-encoded 0/1 variable, the literal itself).
    using AtomDefs = pair<variant<ProofLine, XLiteral>, variant<ProofLine, XLiteral>>;

    struct VariableAtoms
    {
        std::unordered_map<long long, XLiteral> eq; // Equal; NotEqual is the flip
        std::unordered_map<long long, XLiteral> ge; // GreaterEqual; Less is the flip
        map<pair<Integer, Integer>, XLiteral> in;   // InRange by (lo, hi); NotInRange is the flip
        // The defining lines for the eq and ge atoms that have them (an atom
        // can exist in eq/ge above without defs, e.g. an introduced
        // variable's values). Value-keyed like the literal tables.
        std::unordered_map<long long, AtomDefs> eq_defs;
        std::unordered_map<long long, AtomDefs> ge_defs;
        // The line pinning a boundary ge atom to the value the variable's
        // declared bounds force, for the atoms that got one (see
        // ensure_boundary_pin). Filled when the pin is actually emitted, which
        // for an atom needed during model building is at proof start rather
        // than here.
        std::unordered_map<long long, ProofLine> ge_pins;
        // The values ensure_boundary_pin has taken responsibility for, which
        // during model building runs ahead of ge_pins by the length of the
        // delayed-step queue. Asking twice for the same pin must not emit it
        // twice, and the queued step is the only record that the first ask
        // happened.
        std::unordered_set<long long> ge_pins_arranged;
        // The declared bounds (track_bounds), and the range the variable's own
        // bit sum spans over every assignment of its bits (track_bits), copied
        // here from their hash maps so that order_literal_holds_at_top, asked
        // for every reason literal rendered into every proof line, answers from
        // this dense table.
        optional<pair<Integer, Integer>> declared_bounds;
        optional<pair<Integer, Integer>> bits_span;
    };

    struct HashView
    {
        [[nodiscard]] auto operator()(const ViewOfIntegerVariableID & view) const -> std::size_t
        {
            auto h = hash_combine(view.negate_first ? 3 : 4, view.actual_variable.index);
            return hash_combine(h, static_cast<std::size_t>(view.then_add.raw_value));
        }
    };

    struct HashProofFlag
    {
        [[nodiscard]] auto operator()(const ProofFlag & flag) const -> std::size_t
        {
            return hash_combine(flag.positive ? 5 : 6, flag.index);
        }
    };

    // The cake-style bracketed flag name `<kind>[id][n1_n2..][annotation?]`:
    // the number list joined by '_', the optional annotation in its own
    // brackets, mirroring cake_pb_cp's format_flag (cp_to_ilpScript.sml).
    // `kind` is cake's rendering class -- 'x' where the numbers are array
    // positions, 'v' where they are domain values. See #354.
    //
    // Shared rather than written out at each caller because
    // find_proof_flag has to rebuild *exactly* the string
    // create_proof_flag_values built: that is what makes the lookup a pure
    // function of (id, values, annotation) rather than a read of per-solve
    // state. One builder is what keeps "the same string" a fact rather than an
    // intention.
    //
    // Negative numbers render as `-N`, matching cake's format_int_list and the
    // solver's own eq/ge literals (i[X][eq-N]). VeriPB allows '-' in variable
    // names and in @labels alike (VeriPB-dev #191), so this is legal in the
    // labelled flag definitions too, and byte-matches cake over negative
    // domains.
    [[nodiscard]] auto bracketed_flag_name(char kind, const ConstraintID & id, const vector<long long> & numbers, const optional<string> & annotation)
        -> string
    {
        string name{kind};
        name += "[" + as_string(id) + "][";
        for (size_t k = 0; k < numbers.size(); ++k) {
            if (k != 0)
                name += "_";
            name += to_string(numbers[k]);
        }
        name += "]";
        if (annotation)
            name += "[" + *annotation + "]";
        return name;
    }

    // The name a ProofFlagKey denotes. Everything that keys on a flag key goes
    // through here rather than picking the kind character itself: the family is
    // what says which of create_proof_flag / create_proof_flag_values made the
    // flag, and x[id][1] and v[id][1] are different flags with the same
    // numbers, so a caller that hard-codes one of them silently conflates the
    // two.
    [[nodiscard]] auto flag_name_for_key(const ConstraintID & id, const ProofFlagKey & key) -> string
    {
        return bracketed_flag_name(ProofFlagFamily::Indices == key.family ? 'x' : 'v', id, key.values, key.annotation);
    }

    // A registered view V = s*X + c (s = -1 when negate_first, c = then_add) owns its
    // own encoded variable, so an interval stated on V's value scale has a counterpart
    // on X's. For s = +1 the interval just shifts; for s = -1 the order reverses, so
    // the endpoints swap, and the map is its own inverse. Width is preserved either
    // way -- which is why a width-1 request is the eq atom on both sides, and why the
    // interval links below never have to deal with one.
    auto interval_on_underlying(const ViewOfIntegerVariableID & view, Integer lo, Integer hi) -> std::pair<Integer, Integer>
    {
        return view.negate_first ? std::pair{view.then_add - hi, view.then_add - lo} : std::pair{lo - view.then_add, hi - view.then_add};
    }

    auto interval_on_view(const ViewOfIntegerVariableID & view, Integer lo, Integer hi) -> std::pair<Integer, Integer>
    {
        return view.negate_first ? std::pair{view.then_add - hi, view.then_add - lo} : std::pair{lo + view.then_add, hi + view.then_add};
    }
}

namespace
{
    // More lines than this go into the constraint's group instead. Each is
    // then written once, rather than by every step until it is deleted.
    constexpr std::size_t max_scaffolding_cited_by_id = 16;

    // Everything inferred at the root of the search, by anyone, is treated as
    // if it were from a constraint with this ID.
    const ConstraintID root_inferences_id = NamedConstraint{"root_inferences"};
}

struct NamesAndIDsTracker::Imp
{
    ProofModel * model = nullptr;
    ProofLogger * logger = nullptr;

    // Every c[id][role] label emitted so far. A label is how a proof step cites
    // a row, so two constraint rows must never share one; see
    // claim_constraint_row_labels, and note the variable-encoding namespaces are
    // deliberately not tracked here. Write-only while the model is being
    // defined, read-only afterwards, and derived entirely from (id, role) --- so
    // it needs no synchronisation under the intended one-OPB, N-thread model.
    set<string> emitted_constraint_row_labels;

    // Every flag created under a ConstraintID-keyed name, so that a caller
    // holding the key can find it (find_proof_flag). Filled by
    // make_proof_flag_named, which is the funnel for exactly those namespaces:
    // an f[index][stem] flag is anonymous and has no key. Same write-only
    // during model definition, read-only afterwards story as
    // emitted_constraint_row_labels, and for the same reason.
    map<string, optional<ProofFlag>> constraint_keyed_flags;

    // Every line an install initialiser published for someone else to cite, by
    // (id, role); see publish_derived_line. Unlike the two above this holds
    // proof line numbers, so it is per-solve state rather than a set derived
    // from names --- the same story as the boundary pins a few fields down, and
    // written at the same point in the solve, before the search starts.
    map<string, ProofLine> published_derived_lines;

    // #780: derivers for integer-indexed families of lines, and the memo of
    // what each has produced. Same per-solve story as published_derived_lines
    // above --- these hold proof line numbers --- but populated lazily, on the
    // first ask for a member, rather than up front. See
    // publish_derived_line_family.
    map<string, function<auto(ProofLogger &, Integer)->optional<ProofLine>>> derived_line_families;
    map<string, ProofLine> derived_family_lines;

    // #780 step 10: the two halves of a flag whose reification was emitted
    // *inside the proof* rather than as OPB rows, keyed by the flag's own PB
    // name. A model-side flag's halves carry `[r]` and `[f]` labels and are
    // cited by name; a `red`-minted one has line numbers and nothing else, so
    // a citer has to be told them. Per-solve state, like the two above and for
    // the same reason: a line number means nothing outside its own proof file.
    map<string, pair<ProofLine, ProofLine>> in_proof_reifications;
    // As any_flag_definers below: reification_half runs on every citation of
    // any flag's half, and where nothing was reified in the proof it should
    // cost a bool rather than a map lookup.
    bool any_in_proof_reifications = false;

    // #780 step 10: definers for keyed families of flags, and the set of keys
    // each has already been asked for. Same per-solve story as the two above.
    // See publish_flag_definer.
    map<string, function<auto(ProofLogger &, const ProofFlagKey &)->void>> flag_definers;
    std::set<string> defined_flag_keys;
    // Whether *any* constraint has published a definer, so that
    // ensure_flag_defined --- which every citation of anyone's flags now goes
    // through --- can decline in one bool test rather than formatting a
    // constraint name and looking it up. No encoding but StartCheckpoint
    // publishes one, and the time-indexed arm is the benchmark baseline.
    bool any_flag_definers = false;

    // #1111: the keyed families a constraint names on demand rather than up
    // front, as the predicate saying which keys are in the family. See
    // publish_flag_family.
    map<string, function<auto(const ProofFlagKey &)->bool>> flag_families;

    unordered_map<SimpleOrProofOnlyIntegerVariableID, ProofLine, HashSimpleOrProofOnlyVariable> variable_at_least_one_constraints;
    unordered_map<SimpleOrProofOnlyIntegerVariableID, map<vector<Integer>, ProofLine>, HashSimpleOrProofOnlyVariable>
        variable_at_least_one_over_cover_constraints;
    // Indexed by variable index (variables are allocated with sequential
    // indices, so these stay dense), one per id kind.
    vector<VariableAtoms> simple_variable_atoms;
    vector<VariableAtoms> proof_only_variable_atoms;

    [[nodiscard]] auto atoms_for(const SimpleOrProofOnlyIntegerVariableID & id) -> VariableAtoms &
    {
        auto & table = visit(overloaded{//
                                 [&](const SimpleIntegerVariableID &) -> vector<VariableAtoms> & { return simple_variable_atoms; },
                                 [&](const ProofOnlySimpleIntegerVariableID &) -> vector<VariableAtoms> & { return proof_only_variable_atoms; }},
            id);
        auto idx = visit([&](const auto & i) { return static_cast<vector<VariableAtoms>::size_type>(i.index); }, id);
        if (table.size() <= idx)
            table.resize(idx + 1);
        return table[idx];
    }

    [[nodiscard]] auto find_atoms(const SimpleOrProofOnlyIntegerVariableID & id) const -> const VariableAtoms *
    {
        // GCC 15's -Wdangling-reference sees a call returning a reference whose
        // argument list contains a temporary (the overloaded{...} visitor) and
        // assumes the reference might point into that temporary. It does not:
        // both lambdas return a reference to a member of *this, which outlives
        // the visitor by a long way. atoms_for() a few lines up is the same
        // construct and is not warned about -- only the const-qualified,
        // const-reference-returning copy trips the heuristic -- which is itself
        // a sign the diagnostic is guessing rather than analysing. Clang, whose
        // lifetime analysis is stricter in general, is silent here.
        // Cf. https://gcc.gnu.org/bugzilla/show_bug.cgi?id=107532 for the same
        // shape: a reference into the parent object, reported as dangling
        // because a temporary happened to be an argument.
#if defined(__GNUC__) && ! defined(__clang__)
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdangling-reference"
#endif
        const auto & table =
            visit(overloaded{//
                      [&](const SimpleIntegerVariableID &) -> const vector<VariableAtoms> & { return simple_variable_atoms; },
                      [&](const ProofOnlySimpleIntegerVariableID &) -> const vector<VariableAtoms> & { return proof_only_variable_atoms; }},
                id);
#if defined(__GNUC__) && ! defined(__clang__)
#pragma GCC diagnostic pop
#endif
        auto idx = visit([&](const auto & i) { return static_cast<vector<VariableAtoms>::size_type>(i.index); }, id);
        return idx < table.size() ? &table[idx] : nullptr;
    }

    // The single lookup behind xliteral_for and friends: resolve a condition
    // to its literal, flipping polarity for the negative ops.
    [[nodiscard]] auto find_condition(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond) const -> optional<XLiteral>
    {
        const auto * atoms = find_atoms(cond.var);
        if (! atoms)
            return nullopt;
        auto flip_if = [&](const XLiteral & x, bool negate) { return negate ? ! x : x; };
        switch (cond.op) {
            using enum VariableConditionOperator;
        case Equal:
        case NotEqual:
            if (auto it = atoms->eq.find(cond.value.raw_value); it != atoms->eq.end())
                return flip_if(it->second, NotEqual == cond.op);
            return nullopt;
        case GreaterEqual:
        case Less:
            if (auto it = atoms->ge.find(cond.value.raw_value); it != atoms->ge.end())
                return flip_if(it->second, Less == cond.op);
            return nullopt;
        case InRange:
        case NotInRange:
            if (auto it = atoms->in.find(pair{cond.value, cond.upper_value}); it != atoms->in.end())
                return flip_if(it->second, NotInRange == cond.op);
            return nullopt;
        }
        throw NonExhaustiveSwitch{};
    }

    // Record a condition's literal, normalised to the positive op so both
    // polarities are answerable from one entry. First store wins, matching
    // the emplace semantics this replaces.
    auto store_condition(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond, const XLiteral & x) -> void
    {
        auto & atoms = atoms_for(cond.var);
        switch (cond.op) {
            using enum VariableConditionOperator;
        case Equal: atoms.eq.try_emplace(cond.value.raw_value, x); return;
        case NotEqual: atoms.eq.try_emplace(cond.value.raw_value, ! x); return;
        case GreaterEqual: atoms.ge.try_emplace(cond.value.raw_value, x); return;
        case Less: atoms.ge.try_emplace(cond.value.raw_value, ! x); return;
        case InRange: atoms.in.try_emplace(pair{cond.value, cond.upper_value}, x); return;
        case NotInRange: atoms.in.try_emplace(pair{cond.value, cond.upper_value}, ! x); return;
        }
        throw NonExhaustiveSwitch{};
    }
    unordered_map<SimpleOrProofOnlyIntegerVariableID, pair<Integer, vector<pair<Integer, XLiteral>>>, HashSimpleOrProofOnlyVariable>
        integer_variable_bits_to_size_and_proof_vars;
    unordered_map<SimpleOrProofOnlyIntegerVariableID, pair<Integer, Integer>, HashSimpleOrProofOnlyVariable> integer_variable_definition_bounds;
    unordered_map<SimpleOrProofOnlyIntegerVariableID, pair<ProofLine, ProofLine>, HashSimpleOrProofOnlyVariable> integer_variable_bound_rows;
    // Variables (e.g. ArgSort's cake-named free-bit-sum sorted values) whose [lo, hi]
    // domain is NOT a trivial consequence of the OPB -- cake emits no bound line for
    // them and the bounds are only entailed through conditional channels -- so
    // need_gevar must not have ensure_boundary_pin pin their boundary order
    // literals; those bounds are instead established once, explicitly, by the
    // owning constraint's proof.
    std::set<SimpleOrProofOnlyIntegerVariableID> bounds_not_trivially_derivable;
    // The values with ge atoms, per variable, in value order: need_gevar's
    // order-encoding chain links join each new atom to its neighbours, which
    // needs ordered iteration. The atoms' literals and defining lines live in
    // the per-variable atom tables.
    unordered_map<SimpleOrProofOnlyIntegerVariableID, std::set<Integer>, HashSimpleOrProofOnlyVariable> gevar_values;
    // Range ("in") literals [lo, hi], keyed by (lo, hi): the forward and reverse
    // lines of the reification against the variable's two order cuts. The literal
    // itself lives in the per-variable atom tables, keyed by the InRange / NotInRange
    // conditions, just like the eq and order atoms. A width-1 interval is its eq
    // atom and is never entered here.
    unordered_map<SimpleOrProofOnlyIntegerVariableID, map<pair<Integer, Integer>, pair<ProofLine, ProofLine>>, HashSimpleOrProofOnlyVariable>
        invars_that_exist;

    // Every range and eq literal on each variable, as intervals, for finding a new
    // literal's immediate neighbours in the containment order.
    map<SimpleOrProofOnlyIntegerVariableID, IntervalTree> containment_trees;

    // The always-covered partition for each variable with interval literals: the
    // sorted cell start points, always containing the definition lower bound and
    // ub+1 as a sentinel, so the cells are the intervals between consecutive
    // boundaries. Every cell has a literal, every eq atom on a partitioned
    // variable is a singleton cell, and every requested interval is a union of
    // adjacent cells. Absent until the first interval request.
    map<SimpleOrProofOnlyIntegerVariableID, std::set<Integer>> interval_partitions;

    unordered_map<ViewOfIntegerVariableID, ProofOnlySimpleIntegerVariableID, HashView> view_proof_only_vars;
    map<ProofOnlySimpleIntegerVariableID, ViewOfIntegerVariableID> view_proof_only_to_view;
    // For each registered view, the (LE-half, GE-half) ProofLine IDs of the
    // bit-vector link constraint emitted in need_view. The LE half is
    // `BinEnc(V) - s*BinEnc(X) <= c`, the GE half is `>= c`. Used by need_gevar
    // to pol-derive atom-level links from each V-atom to the corresponding
    // X-atom.
    map<ProofOnlySimpleIntegerVariableID, pair<ProofLine, ProofLine>> view_link_ids;

    // Reverse index: for each underlying variable, the proof-only IDs of
    // all views currently registered over it. Lets need_gevar /
    // need_direct_encoding_for on the X side back-emit the V-side atoms
    // (and thereby the V<->X link) when an X atom is introduced after a
    // view has been registered. When views are registered AFTER an X atom
    // already exists, need_view itself backfills via this map's setup.
    std::map<SimpleIntegerVariableID, std::vector<ProofOnlySimpleIntegerVariableID>> views_of_variable;

    // Which view-side interval literals have had their [V in a..b] <=> [X in a'..b']
    // link pair emitted. Mirroring runs from whichever side is asked first and then
    // recurses to the other, so without this the pair would be written twice.
    std::set<std::pair<ProofOnlySimpleIntegerVariableID, std::pair<Integer, Integer>>> invar_links_emitted;

    // For each V-form proof line that has a derived deview-form, the
    // corresponding deview-form line. Lookup via deviewed_line_for.
    map<ProofLine, ProofLine> deviewed_line_by_v_form;

    unordered_map<ProofFlag, XLiteral, HashProofFlag> flags;

    map<SimpleOrProofOnlyIntegerVariableID, string> id_names;
    // PB name bases given by track_variable_pb_base; see pb_base_of.
    map<SimpleOrProofOnlyIntegerVariableID, string> pb_bases;
    // The PB-file rendering of every allocated XLiteral, indexed 2 * id +
    // negated (ids are allocated sequentially from 1), so rendering a
    // literal is an index, not a lookup.
    vector<string> xlit_names;
    map<ProofFlag, string> flag_names;

    list<function<auto(ProofLogger * const)->void>> delayed_proof_steps;

    bool use_friendly_names = true;
    unsigned model_variables = 0;
    long long next_xliteral_nr = 0;

    optional<fstream> variables_map_file;
    string variables_map_file_name;
    bool first_varmap_entry = true;
    bool finalised = false;
    bool use_compact_boolean_encoding = false;
    AssertionLevel assertion_level = AssertionLevel::Off;

    // --- Constraint-group RUP hints (ProofOptions::emit_rup_group_hints) ---
    //
    // A checker-side group that grows as the proof does. Members are noted as
    // their lines are written, and handed to the checker by a `grpa` line just
    // before the first step that needs them.
    struct HintGroup
    {
        string name;
        vector<ProofLine> unannounced;
        // Lines that are expected to be deleted soon, and so are cited by
        // their IDs instead of being added, unless there are many.
        vector<ProofLine> scaffolding;
        std::size_t prune_at = 1024;
        bool declared = false;

        // Drop deleted lines, which the checker would reject.
        auto prune(const ProofLogger & logger) -> void
        {
            auto was_deleted = [&](const ProofLine & line) { return logger.line_was_deleted(line); };
            std::erase_if(unannounced, was_deleted);
            std::erase_if(scaffolding, was_deleted);
        }
    };

    bool emit_rup_group_hints = false;
    // &v[...]: every proof line that forms part of a variable's encoding (atom
    // definitions, order chain links, boundary pins, bits bound rows, AL1/AM1,
    // view links, containment and partition rows). It has to be all of them:
    // unit propagation is only guaranteed to simulate reasoning about bounds
    // and domains over the complete encoding.
    map<SimpleOrProofOnlyIntegerVariableID, HintGroup> variable_hint_groups;
    // &c[...]: the OPB rows of a constraint, and the lines its initialisers and
    // propagators have written since, for as long as those are not deleted.
    map<ConstraintID, HintGroup> constraint_hint_groups;
    // &ci[...]: inferences that a constraint has made below the root, for
    // RUPNeeds::ReasoningConstraintAndItsInferences.
    map<ConstraintID, HintGroup> constraint_inferences_hint_groups;
    // The constraint whose propagator or initialiser is running, which is not
    // the one that is reasoning if it is defining something on behalf of
    // another. And what has been inferred since it started, as long as no step
    // has needed it.
    const ConstraintID * running_constraint = nullptr;
    vector<ProofLine> inferences_this_run;
    // &cv[...]: &c[...], and the &v[...] of every variable that a row or step
    // of the constraint has mentioned so far, which are these.
    struct ConstraintAndVariablesGroup
    {
        string name;
        set<SimpleOrProofOnlyIntegerVariableID> variables;
        vector<SimpleOrProofOnlyIntegerVariableID> not_yet_included;
        // Other constraints whose flags have been mentioned.
        set<ConstraintID> constraints, constraints_included;
        bool being_announced = false;
    };
    map<ConstraintID, ConstraintAndVariablesGroup> constraint_and_variables_hint_groups;
    // The constraint that each flag, by its index, belongs to.
    std::unordered_map<unsigned long long, ConstraintID> flag_owners;
    // Variables whose groups might not be up to date in the checker.
    vector<SimpleOrProofOnlyIntegerVariableID> variables_to_announce;
    // The constraint whose OPB block is being written.
    optional<ConstraintID> current_constraint_block;
    // The constraint that is reasoning, once the proof has started.
    const ConstraintID * reasoning_for_constraint = nullptr;
};

NamesAndIDsTracker::NamesAndIDsTracker(const ProofOptions & proof_options) : _imp(make_unique<Imp>())
{
    _imp->use_compact_boolean_encoding = proof_options.use_compact_boolean_encoding;
    _imp->assertion_level = proof_options.assertion_level;
    _imp->emit_rup_group_hints = proof_options.emit_rup_group_hints;

    if (proof_options.proof_file_names.variables_map_file) {
        _imp->variables_map_file_name = *proof_options.proof_file_names.variables_map_file;
        _imp->variables_map_file.emplace();
        try {
            _imp->variables_map_file->exceptions(ios::failbit | ios::badbit);
            _imp->variables_map_file->open(_imp->variables_map_file_name, ios::out);
            *_imp->variables_map_file << "{\n";
        }
        catch (const ios_base::failure &) {
            throw ProofError{"Error writing proof variables mapping file to '" + _imp->variables_map_file_name + "'"};
        }
    }
}

NamesAndIDsTracker::~NamesAndIDsTracker()
{
    if (_imp->variables_map_file && ! _imp->finalised && std::uncaught_exceptions() == 0) {
        print(stderr, "NamesAndIDsTracker destroyed without calling finalise()\n");
        std::abort();
    }
}

auto NamesAndIDsTracker::finalise() -> void
{
    _imp->finalised = true;
    if (_imp->variables_map_file) {
        try {
            *_imp->variables_map_file << "\n}\n";
        }
        catch (const ios_base::failure &) {
            throw ProofError{"Error writing proof variables mapping file to '" + _imp->variables_map_file_name + "'"};
        }
    }
}

auto NamesAndIDsTracker::emit_proof_line_now_or_at_start(const function<auto(ProofLogger * const)->void> & func) -> void
{
    if (_imp->logger)
        func(_imp->logger);
    else if (_imp->current_constraint_block)
        // Only ever set for constraint-group RUP hints: what a constraint asks
        // for while its rows are being written is part of its group too.
        _imp->delayed_proof_steps.push_back([func, id = *_imp->current_constraint_block](ProofLogger * const logger) {
            ProofLogger::ReasoningForConstraint reasoning{logger, &id};
            func(logger);
        });
    else
        _imp->delayed_proof_steps.push_back(func);
}

auto NamesAndIDsTracker::switch_from_model_to_proof(ProofLogger * const logger) -> void
{
    _imp->current_constraint_block.reset();
    _imp->model = nullptr;
    _imp->logger = logger;
}

auto NamesAndIDsTracker::emit_delayed_proof_steps() -> void
{
    for (const auto & step : _imp->delayed_proof_steps)
        step(_imp->logger);
    _imp->delayed_proof_steps.clear();
}

auto NamesAndIDsTracker::start_writing_model(ProofModel * const model) -> void
{
    _imp->model = model;
}

auto NamesAndIDsTracker::associate_condition_with_xliteral(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond, const XLiteral & x)
    -> void
{
    _imp->store_condition(cond, x);
}

auto NamesAndIDsTracker::track_variable_takes_at_least_one_value(const SimpleOrProofOnlyIntegerVariableID & id, ProofLine line) -> void
{
    _imp->variable_at_least_one_constraints.emplace(id, line);
    note_rup_hint_line_for(id, line);
}

// ----- Constraint-group RUP hints -----------------------------------------
//
// Each variable's encoding is a checker-side group &v[...], each constraint's
// rows and cached lemmas are a group &c[...], and each constraint has a group
// &cv[...] that includes its &c[...] and the &v[...] of every variable it has
// reasoned about. Groups are included by reference, so adding to a &v[...] also
// adds to every &cv[...] that includes it. A RUP step that a constraint takes is
// hinted with the constraint's live scaffolding, its &c[...], the &v[...] of the
// variables in the step, and then its &cv[...].

auto NamesAndIDsTracker::note_rup_hint_line_for(const SimpleOrProofOnlyIntegerVariableID & id, const ProofLine & line) -> void
{
    if (! _imp->emit_rup_group_hints)
        return;
    // At the higher assertion levels some definitions are not written, and
    // have a zero in place of their line.
    if (auto n = std::get_if<ProofLineNumber>(&line); n && n->number == 0)
        return;
    auto & group = _imp->variable_hint_groups[id];
    if (group.unannounced.empty())
        _imp->variables_to_announce.push_back(id);
    group.unannounced.push_back(line);
}

auto NamesAndIDsTracker::note_rup_hint_line_for(const ConstraintID & id, const ProofLine & line) -> void
{
    if (! _imp->emit_rup_group_hints)
        return;
    auto & group = _imp->constraint_hint_groups[id];
    group.unannounced.push_back(line);
    // A constraint that writes a lot of scaffolding might rarely use its group.
    if (_imp->logger && group.unannounced.size() >= group.prune_at) {
        group.prune(*_imp->logger);
        group.prune_at = std::max<std::size_t>(1024, 2 * group.unannounced.size());
    }
}

auto NamesAndIDsTracker::note_rup_hint_scaffolding_for(const ConstraintID & id, const ProofLine & line) -> void
{
    auto & group = _imp->constraint_hint_groups[id];
    group.scaffolding.push_back(line);
    if (group.scaffolding.size() >= group.prune_at) {
        group.prune(*_imp->logger);
        group.prune_at = std::max<std::size_t>(1024, 2 * group.scaffolding.size());
    }
}

auto NamesAndIDsTracker::note_rup_hint_inference(const ProofLine & line) -> void
{
    _imp->inferences_this_run.push_back(line);
}

auto NamesAndIDsTracker::begin_constraint_block(const ConstraintID & id) -> void
{
    if (_imp->emit_rup_group_hints)
        _imp->current_constraint_block = id;
}

auto NamesAndIDsTracker::note_model_row(const ProofLine & line) -> void
{
    if (_imp->current_constraint_block)
        note_rup_hint_line_for(*_imp->current_constraint_block, line);
}

auto NamesAndIDsTracker::announce_hint_group_for(const SimpleOrProofOnlyIntegerVariableID & id) -> const string &
{
    auto & group = _imp->variable_hint_groups[id];
    if (! group.declared)
        group.name = "v[" + definitional_label_base(id) + "]";

    // The atoms of a view reach the encoding of the variable it is a view of
    // through the link rows, so a step about the view can need both.
    vector<string> included;
    if (auto pid_ptr = std::get_if<ProofOnlySimpleIntegerVariableID>(&id))
        if (auto view_it = _imp->view_proof_only_to_view.find(*pid_ptr); view_it != _imp->view_proof_only_to_view.end()) {
            const auto & underlying = announce_hint_group_for(view_it->second.actual_variable);
            if (! group.declared)
                included.push_back(underlying);
        }

    group.prune(*_imp->logger);
    if (! group.declared || ! group.unannounced.empty())
        _imp->logger->emit_rup_hint_group_add(group.name, included, group.unannounced);
    group.unannounced.clear();
    group.declared = true;
    return group.name;
}

auto NamesAndIDsTracker::set_reasoning_for_constraint(const ConstraintID * const id) -> const ConstraintID *
{
    if (! _imp->reasoning_for_constraint) {
        _imp->running_constraint = id;
        _imp->inferences_this_run.clear();
    }
    return std::exchange(_imp->reasoning_for_constraint, id);
}

auto NamesAndIDsTracker::reasoning_for_constraint() const -> const ConstraintID *
{
    return _imp->reasoning_for_constraint;
}

auto NamesAndIDsTracker::note_variables_mentioned_in(const WPBSum & sum, const HalfReifyOnConjunctionOf & reason) -> void
{
    if (! _imp->emit_rup_group_hints)
        return;
    if (_imp->reasoning_for_constraint)
        note_mentioned(*_imp->reasoning_for_constraint, mentioned_in(sum, reason));
    else if (_imp->current_constraint_block)
        note_mentioned(*_imp->current_constraint_block, mentioned_in(sum, reason));
}

auto NamesAndIDsTracker::note_root_inference(const ProofLine & line, const WPBSum & sum, const HalfReifyOnConjunctionOf & reason) -> void
{
    note_rup_hint_line_for(root_inferences_id, line);
    note_mentioned(root_inferences_id, mentioned_in(sum, reason));
}

auto NamesAndIDsTracker::note_mentioned(const ConstraintID & id, const Mentioned & mentioned) -> void
{
    auto & cv_group = _imp->constraint_and_variables_hint_groups[id];
    for (const auto & var : mentioned.variables)
        if (cv_group.variables.insert(var).second)
            cv_group.not_yet_included.push_back(var);
    for (const auto & owner : mentioned.flag_owners)
        if (owner != id)
            cv_group.constraints.insert(owner);
}

auto NamesAndIDsTracker::note_flag_owner(const ProofFlag & flag, const ConstraintID & id) -> void
{
    if (_imp->emit_rup_group_hints)
        _imp->flag_owners.try_emplace(flag.index, id);
}

auto NamesAndIDsTracker::flag_owner(const ProofFlag & flag) const -> const ConstraintID *
{
    auto found = _imp->flag_owners.find(flag.index);
    return found == _imp->flag_owners.end() ? nullptr : &found->second;
}

auto NamesAndIDsTracker::mentioned_in(const WPBSum & sum, const HalfReifyOnConjunctionOf & reason) const -> Mentioned
{
    Mentioned result;
    auto & vars = result.variables;
    auto add_literal = [&](const ProofLiteral & lit) {
        overloaded{                       //
            [&](const TrueLiteral &) {},  //
            [&](const FalseLiteral &) {}, //
            [&]<typename T_>(const VariableConditionFrom<T_> & cond) { vars.push_back(cond.var); }}
            .visit(simplify_literal(*this, lit));
    };
    auto add_flag = [&](const ProofFlag & flag) {
        if (const auto * owner = flag_owner(flag); owner && std::ranges::find(result.flag_owners, *owner) == result.flag_owners.end())
            result.flag_owners.push_back(*owner);
    };
    for (const auto & term : reason)
        overloaded{                                              //
            [&](const ProofLiteral & lit) { add_literal(lit); }, //
            [&](const ProofFlag & flag) { add_flag(flag); },     //
            [&](const ProofBitVariable & bit) { vars.push_back(bit.for_var); }}
            .visit(term);
    for (const auto & term : sum.terms)
        overloaded{                                                                     //
            [&](const ProofLiteral & lit) { add_literal(lit); },                        //
            [&](const ProofFlag & flag) { add_flag(flag); },                            //
            [&](const ProofBitVariable & bit) { vars.push_back(bit.for_var); },         //
            [&](const ProofOnlySimpleIntegerVariableID & var) { vars.push_back(var); }, //
            [&](const IntegerVariableID & var) {
                overloaded{                                                            //
                    [&](const SimpleIntegerVariableID & var) { vars.push_back(var); }, //
                    [&](const ConstantIntegerVariableID &) {},                         //
                    [&](const ViewOfIntegerVariableID & view) {
                        // The group of a view includes that of its variable.
                        if (auto id = find_view(view))
                            vars.push_back(*id);
                        else
                            vars.push_back(view.actual_variable);
                    }}
                    .visit(var);
            }}
            .visit(term.variable);

    sort(vars);
    auto [dups_from, dups_to] = std::ranges::unique(vars);
    vars.erase(dups_from, dups_to);
    return result;
}

auto NamesAndIDsTracker::rup_hints_for(const WPBSum & sum, const HalfReifyOnConjunctionOf & reason, RUPNeeds needs) -> RUPHints
{
    RUPHints result;
    auto mentioned = mentioned_in(sum, reason);

    // The checker only looks at a group once those before it have nothing left
    // to propagate. So first what is most likely to be enough, and then
    // everything the constraint has ever reasoned about.
    auto needs_constraint = [&](const ConstraintID & id) {
        result.groups.push_back(announce_hint_group_for(id));
        result.lines = _imp->constraint_hint_groups[id].scaffolding;
        for (const auto & var : mentioned.variables)
            result.groups.push_back(announce_hint_group_for(var));

        // Only of use if it has something that is not listed already.
        auto & cv_group = _imp->constraint_and_variables_hint_groups[id];
        if (cv_group.variables.size() > mentioned.variables.size() || ! cv_group.constraints.empty()) {
            for (const auto & var : std::exchange(_imp->variables_to_announce, {}))
                announce_hint_group_for(var);
            result.groups.push_back(announce_constraint_and_variables_hint_group_for(id));
        }
    };

    switch (needs) {
        using enum RUPNeeds;
    case ReasoningConstraint: needs_constraint(*_imp->reasoning_for_constraint); break;
    case ReasoningConstraintAndItsInferences: {
        needs_constraint(*_imp->reasoning_for_constraint);
        const auto & id = *_imp->running_constraint;
        auto & group = _imp->constraint_inferences_hint_groups[id];
        if (! _imp->inferences_this_run.empty()) {
            group.unannounced = std::exchange(_imp->inferences_this_run, {});
            group.prune(*_imp->logger);
            if (! group.declared)
                group.name = "ci[" + as_string(id) + "]";
            group.declared = true;
            _imp->logger->emit_rup_hint_group_add(group.name, {}, group.unannounced);
            group.unannounced.clear();
        }
        if (group.declared)
            result.groups.push_back(group.name);
    } break;
    case RootInferences: needs_constraint(root_inferences_id); break;
    case EncodingsOnly: {
        bool needs_rows = false;
        for (const auto & var : mentioned.variables) {
            result.groups.push_back(announce_hint_group_for(var));
            // A constraint can use its own rows to say what the bits of a
            // variable are.
            if (const auto * pid = std::get_if<ProofOnlySimpleIntegerVariableID>(&var); pid && ! _imp->view_proof_only_to_view.contains(*pid))
                needs_rows = true;
        }
        if (needs_rows && _imp->reasoning_for_constraint)
            result.groups.push_back(announce_hint_group_for(*_imp->reasoning_for_constraint));
    } break;
    case SearchState: throw UnexpectedException{"no hints for a step that needs the state of the search"};
    }
    return result;
}

auto NamesAndIDsTracker::announce_constraint_and_variables_hint_group_for(const ConstraintID & id) -> const string &
{
    auto & group = _imp->constraint_and_variables_hint_groups[id];
    // Two constraints can use each other's flags.
    if (group.being_announced)
        return group.name;
    group.being_announced = true;

    const auto & c_name = announce_hint_group_for(id);
    vector<string> included;
    if (group.name.empty()) {
        group.name = "cv[" + as_string(id) + "]";
        included.push_back(c_name);
    }
    for (const auto & var : std::exchange(group.not_yet_included, {}))
        included.push_back(announce_hint_group_for(var));
    if (! included.empty())
        _imp->logger->emit_rup_hint_group_add(group.name, included, {});

    // These can have new members even if they have been included before.
    included.clear();
    for (const auto & other : group.constraints) {
        const auto & other_name = announce_constraint_and_variables_hint_group_for(other);
        if (group.constraints_included.insert(other).second)
            included.push_back(other_name);
    }
    if (! included.empty())
        _imp->logger->emit_rup_hint_group_add(group.name, included, {});

    group.being_announced = false;
    return group.name;
}

auto NamesAndIDsTracker::announce_hint_group_for(const ConstraintID & id) -> const string &
{
    auto & group = _imp->constraint_hint_groups[id];
    if (! group.declared)
        group.name = "c[" + as_string(id) + "]";
    group.prune(*_imp->logger);
    if (group.scaffolding.size() > max_scaffolding_cited_by_id) {
        group.unannounced.insert(group.unannounced.end(), group.scaffolding.begin(), group.scaffolding.end());
        group.scaffolding.clear();
    }
    if (! group.declared || ! group.unannounced.empty())
        _imp->logger->emit_rup_hint_group_add(group.name, {}, group.unannounced);
    group.unannounced.clear();
    group.declared = true;
    return group.name;
}

auto NamesAndIDsTracker::need_constraint_saying_variable_takes_at_least_one_value(IntegerVariableID var) -> ProofLine
{
    return overloaded{
        [&](const ConstantIntegerVariableID &) -> ProofLine { throw UnimplementedException{}; }, //
        [&](const SimpleIntegerVariableID & var) -> ProofLine {
            auto result = _imp->variable_at_least_one_constraints.find(var);
            if (result == _imp->variable_at_least_one_constraints.end()) {
                WPBSum al1s;
                auto [lower, upper] = _imp->integer_variable_definition_bounds.at(var);
                for (Integer v = lower; v <= upper; ++v)
                    al1s += 1_i * (var == v);

                auto line = _imp->logger->emit(RUPProofRule{.needs = RUPNeeds::EncodingsOnly}, al1s >= 1_i, ProofLevel::TopAndCore);
                note_rup_hint_line_for(var, line);
                result = _imp->variable_at_least_one_constraints.emplace(var, line).first;
            }
            return result->second;
        }, //
        [&](const ViewOfIntegerVariableID & var) -> ProofLine {
            // For a registered view, emit AL1 in V-form so it cancels
            // cleanly against AM1s that already reference V-form atoms
            // (those go through need_pol_item_defining_literal, which
            // returns the V's eqvar when the view is registered). Falling
            // back to the X-form AL1 here used to leave Hall-set proofs in
            // gac_all_different unable to RUP their conclusion: the AL1
            // contributed `+x[eq w]` terms while AM1s contributed
            // `-p_view[eq W]` terms, with no shared atoms to cancel.
            if (auto v_id = find_view(var)) {
                auto result = _imp->variable_at_least_one_constraints.find(*v_id);
                if (result == _imp->variable_at_least_one_constraints.end()) {
                    WPBSum al1s;
                    auto [lower, upper] = _imp->integer_variable_definition_bounds.at(*v_id);
                    for (Integer v = lower; v <= upper; ++v)
                        al1s += 1_i * (*v_id == v);

                    auto line = _imp->logger->emit(RUPProofRule{.needs = RUPNeeds::EncodingsOnly}, al1s >= 1_i, ProofLevel::TopAndCore);
                    note_rup_hint_line_for(*v_id, line);
                    result = _imp->variable_at_least_one_constraints.emplace(*v_id, line).first;
                }
                return result->second;
            }
            return need_constraint_saying_variable_takes_at_least_one_value(var.actual_variable);
        } //
    }
        .visit(var);
}

auto NamesAndIDsTracker::need_constraint_saying_variable_takes_at_least_one_value_over_cover(
    IntegerVariableID var, const vector<Integer> & singled_out) -> ProofLine
{
    // The cover is the singled-out values inside the definition range, each as its
    // own cell, plus the maximal runs between and around them. need_invar returns
    // the eq atom for a width-1 request, so both kinds of piece are asked for the
    // same way and every piece is a literal the partition knows about --- which is
    // what makes the line RUP: falsifying all of them falsifies the root covering.
    auto over_cover = [&](const SimpleOrProofOnlyIntegerVariableID & id) -> ProofLine {
        auto [lower, upper] = _imp->integer_variable_definition_bounds.at(id);

        // Normalised before it is used as a cache key, so that callers asking for
        // the same cover spelled differently --- unsorted, with repeats, or naming
        // values outside the definition range, none of which change the line ---
        // share one line rather than emitting a duplicate each.
        vector<Integer> cuts;
        for (const auto & v : singled_out)
            if (v >= lower && v <= upper)
                cuts.push_back(v);
        sort(cuts);
        auto [dups_from, dups_to] = std::ranges::unique(cuts);
        cuts.erase(dups_from, dups_to);

        // Cached and emitted at Top like the per-value form, and for the same
        // reason: the line is a tautology of the encoding, so re-emitting it per
        // firing would be pure proof growth. The per-value form needs only the
        // variable as its key, since it names every value; this one is keyed by
        // the cover too, and a caller whose cover changes from firing to firing
        // (a Hall set, say) pays a line per distinct cover it asks for.
        auto & for_this_var = _imp->variable_at_least_one_over_cover_constraints[id];
        if (auto found = for_this_var.find(cuts); found != for_this_var.end())
            return found->second;

        WPBSum al1s;
        auto run_from = lower;
        auto add_piece = [&](Integer lo, Integer hi) {
            if (lo <= hi)
                al1s += 1_i * need_invar(id, lo, hi);
        };

        for (const auto & v : cuts) {
            add_piece(run_from, v - 1_i);
            add_piece(v, v);
            run_from = v + 1_i;
        }
        add_piece(run_from, upper);

        auto line = _imp->logger->emit(RUPProofRule{.needs = RUPNeeds::EncodingsOnly}, al1s >= 1_i, ProofLevel::Top);
        note_rup_hint_line_for(id, line);
        for_this_var.emplace(move(cuts), line);
        return line;
    };

    // Is a cover worth stating for this variable at all? The per-value form is
    // emitted once and then serves every cover anyone asks for, because it names
    // every value; a cover is specialised, so a caller whose cover changes --- a
    // Hall set --- pays a line per distinct one. Over a narrow definition range
    // those lines are each about as big as the single per-value line they replace,
    // and there are many of them: measured on the examples, going to covers
    // unconditionally cost sudoku 16% more proof lines and ortho_latin 3%, for
    // variables declared over nine values, where naming every value was never the
    // problem #833 is about.
    //
    // So the cover is for the case it was written for: a definition range too wide
    // to name. Below the threshold nothing changes, which is why those examples are
    // byte-identical; above it the per-value line grows without bound and the cover
    // does not. This is a policy quantity, not a guard --- it wants to sit where
    // naming every value stops being free, well below where it becomes ruinous ---
    // so it is deliberately not large_domain_guard_limit().
    auto worth_a_cover = [&](const SimpleOrProofOnlyIntegerVariableID & id) {
        auto [lower, upper] = _imp->integer_variable_definition_bounds.at(id);
        return upper - lower + 1_i > at_least_one_cover_threshold;
    };

    return overloaded{
        [&](const ConstantIntegerVariableID &) -> ProofLine { throw UnimplementedException{}; }, //
        [&](const SimpleIntegerVariableID & var) -> ProofLine {
            // No bits means no range literals, so there is no cover to state. A
            // zero-one variable is the case that reaches this, and its definition
            // range is two values, so the per-value form is already the cover.
            if (! has_bit_representation(var) || ! worth_a_cover(var))
                return need_constraint_saying_variable_takes_at_least_one_value(var);
            return over_cover(var);
        }, //
        [&](const ViewOfIntegerVariableID & var) -> ProofLine {
            // As in the per-value form, a registered view states its at-least-one in
            // V-form over its own encoded variable, so that it cancels against
            // at-most-ones naming V-form atoms. The singled-out values are in the
            // view's value space, which is that variable's space too.
            //
            // An unregistered view would need them mapped back through the view to
            // be named at all, so it keeps the per-value form over the actual
            // variable, where naming every value sidesteps the mapping.
            if (auto v_id = find_view(var); v_id && has_bit_representation(*v_id) && worth_a_cover(*v_id))
                return over_cover(*v_id);
            return need_constraint_saying_variable_takes_at_least_one_value(var);
        } //
    }
        .visit(var);
}

auto NamesAndIDsTracker::ensure_boundary_pin(const SimpleOrProofOnlyIntegerVariableID & id, Integer v, bool negated) -> void
{
    // Asked for once per out-of-range cut need_gevar creates on this side, which
    // is the whole point: all but the first are already covered.
    if (! _imp->atoms_for(id).ge_pins_arranged.insert(v.raw_value).second)
        return;

    // Pin a trivial boundary order literal -- ge(lower) (always true) or
    // ge(ub+1) (always false) -- in the PROOF, never as an OPB axiom. The fact
    // is a consequence of the variable's bound constraints, not a definition,
    // so it does not belong in the OPB; cake_pb_cp likewise derives it rather
    // than pinning it, so an OPB axiom would make our OPB diverge from cake's,
    // and -- worse -- a pin re-derived per use does not survive VeriPB's
    // post-solx enumeration restriction. Emitting it once as a persistent
    // top-of-proof line (RUP-derivable from the bound constraints, or asserted
    // at AssertionLevel::Links) keeps the OPB byte-clean and the pin available
    // throughout both enumeration and refutation. emit_proof_line_now_or_at_start
    // queues it to proof start when the logger is not yet attached (model
    // building) and emits it immediately otherwise.
    emit_proof_line_now_or_at_start([this, id, v, negated](ProofLogger * const logger) {
        if (logger->get_assertion_level() > AssertionLevel::Links)
            return;

        // The cut being pinned is the one at the declared bound, which the model
        // need never have asked for --- the tsp cost variable has it, a [2, 5]
        // multiply operand does not. Create it here rather than where the pin was
        // requested, because that request can come while the OPB is still being
        // written, and a cut created there costs two OPB rows that cake_pb_cp,
        // working from the same .scp, has no reason to create: the solver's proof
        // is then checked against an OPB whose i[X][ge2] does not exist. In the
        // proof it is a conservative extension, introduced by red exactly as a
        // cut first needed during search is. A no-op when it already exists, and
        // it cannot recurse back to here, ge_pins_arranged being set above.
        need_gevar(id, v);

        ProofRule assert_or_rup = logger->get_assertion_level() == AssertionLevel::Links ? ProofRule(AssertProofRule{})
                                                                                         : ProofRule(RUPProofRule{.needs = RUPNeeds::EncodingsOnly});
        auto annotation = AssertionAnnotation{.hint_name = hints::InitialBound::hint_name};
        auto line = visit(
            [&](auto vid) {
                return logger->emit(assert_or_rup, WPBSum{} + 1_i * (negated ? ! (vid >= v) : (vid >= v)) >= 1_i, ProofLevel::TopAndCore, annotation);
            },
            id);
        // Remembered so that a step wanting this fact can cite it instead of
        // emitting the same unit again --- which is what the pin being a
        // persistent top-of-proof line is for.
        _imp->atoms_for(id).ge_pins.insert_or_assign(v.raw_value, line);
        note_rup_hint_line_for(id, line);
    });
}

auto NamesAndIDsTracker::boundary_pin_line(const SimpleOrProofOnlyIntegerVariableID & id, Integer v) const -> optional<ProofLine>
{
    auto atoms = _imp->find_atoms(id);
    if (! atoms)
        return nullopt;
    auto pin = atoms->ge_pins.find(v.raw_value);
    if (pin == atoms->ge_pins.end())
        return nullopt;
    return pin->second;
}

auto NamesAndIDsTracker::existing_defining_line(const IntegerVariableCondition & cond) const -> optional<ProofLine>
{
    // Above Definitions the atoms have placeholder lines (need_gevar), and
    // nothing is checked that could cite them.
    if (_imp->assertion_level > AssertionLevel::Definitions)
        return nullopt;
    const auto * var = get_if<SimpleIntegerVariableID>(&cond.var);
    if (! var)
        return nullopt;
    auto atoms = _imp->find_atoms(*var);
    if (! atoms)
        return nullopt;

    auto line_of = [](const variant<ProofLine, XLiteral> & def) -> optional<ProofLine> {
        if (const auto * line = get_if<ProofLine>(&def))
            return *line;
        return nullopt;
    };

    switch (cond.op) {
        using enum VariableConditionOperator;
    case GreaterEqual:
    case Less: {
        auto defs = atoms->ge_defs.find(cond.value.raw_value);
        if (defs == atoms->ge_defs.end())
            return nullopt;
        return line_of(GreaterEqual == cond.op ? defs->second.first : defs->second.second);
    }
    case Equal: {
        // need_eqvar's compact form, at a declared bound, says only the one
        // order atom that is not trivial there.
        if (_imp->use_compact_boolean_encoding) {
            auto bounds = _imp->integer_variable_definition_bounds.find(*var);
            if (bounds != _imp->integer_variable_definition_bounds.end() &&
                (bounds->second.first == cond.value || bounds->second.second == cond.value))
                return nullopt;
        }
        auto defs = atoms->eq_defs.find(cond.value.raw_value);
        if (defs == atoms->eq_defs.end())
            return nullopt;
        return line_of(defs->second.first);
    }
    default: return nullopt;
    }
}

auto NamesAndIDsTracker::bit_sum_implies(const SimpleOrProofOnlyIntegerVariableID & id, VariableConditionOperator op, Integer v) const -> bool
{
    auto atoms = _imp->find_atoms(id);
    if (! atoms || ! atoms->bits_span)
        return false;
    switch (op) {
        using enum VariableConditionOperator;
    case GreaterEqual: return v <= atoms->bits_span->first;
    case Less: return v > atoms->bits_span->second;
    default: return false;
    }
}

auto NamesAndIDsTracker::bit_sum_implies(const IntegerVariableCondition & cond) const -> bool
{
    if (const auto * var = std::get_if<SimpleIntegerVariableID>(&cond.var))
        return bit_sum_implies(*var, cond.op, cond.value);
    return false;
}

auto NamesAndIDsTracker::order_literal_holds_at_top(const SimpleOrProofOnlyIntegerVariableID & id, VariableConditionOperator op, Integer v) const
    -> bool
{
    auto atoms = _imp->find_atoms(id);
    if (! atoms || ! atoms->declared_bounds)
        return false;

    // Only the literal at the declared bound itself: that is the one a reason
    // built from a variable's current bounds can name, and the one a pin covers.
    // (A literal strictly outside the bounds is true too, but only via the order
    // chain from the pin, which is not a unit.)
    auto [lower, upper] = *atoms->declared_bounds;
    switch (op) {
        using enum VariableConditionOperator;
    case GreaterEqual:
        if (v != lower)
            return false;
        break;
    case Less:
        if (v != upper + 1_i)
            return false;
        break;
    default: return false;
    }

    // Holds whatever the bits are, so nothing need know it at all.
    if (atoms->bits_span && (VariableConditionOperator::GreaterEqual == op ? v <= atoms->bits_span->first : v > atoms->bits_span->second))
        return true;

    // Otherwise the atom must already be pinned. The pin is emitted when the atom
    // is created, so an atom without one either does not exist yet --- and then
    // nothing in the proof mentions it, and leaving the literal out would lose
    // the only statement of the bound a RUP step might need --- or belongs to a
    // variable whose bounds are not trivially derivable. Above
    // AssertionLevel::Links no pin is ever emitted, but nor is anything checked
    // that could want one.
    if (atoms->ge_pins.contains(v.raw_value))
        return true;
    return _imp->assertion_level > AssertionLevel::Links && ! _imp->bounds_not_trivially_derivable.contains(id);
}

auto NamesAndIDsTracker::declared_bounds_if_tracked(const SimpleIntegerVariableID & id) const -> optional<pair<Integer, Integer>>
{
    auto atoms = _imp->find_atoms(id);
    if (! atoms)
        return nullopt;
    return atoms->declared_bounds;
}

auto NamesAndIDsTracker::need_pol_item_defining_literal(const IntegerVariableCondition & cond) -> variant<ProofLine, XLiteral>
{
    return overloaded{
        [&](const ConstantIntegerVariableID &) -> variant<ProofLine,                              //
                                                   XLiteral> { throw UnimplementedException{}; }, //
        [&](const SimpleIntegerVariableID & var) -> variant<ProofLine, XLiteral> {
            switch (cond.op) {
                using enum VariableConditionOperator;
            case GreaterEqual: need_gevar(var, cond.value); return _imp->atoms_for(var).ge_defs.at(cond.value.raw_value).first;
            case Less: need_gevar(var, cond.value); return _imp->atoms_for(var).ge_defs.at(cond.value.raw_value).second;
            case Equal: need_direct_encoding_for(var, cond.value); return _imp->atoms_for(var).eq_defs.at(cond.value.raw_value).first;
            case NotEqual: need_direct_encoding_for(var, cond.value); return _imp->atoms_for(var).eq_defs.at(cond.value.raw_value).second;
            case InRange:
            case NotInRange:
                // A width-1 range IS the eq atom, so route it there rather than looking
                // for an interval literal that need_invar deliberately did not make.
                // in_range() / not_in_range() canonicalise this away at construction, so
                // only a hand-built VariableConditionFrom gets here -- but the failure
                // if it did would be an out_of_range from the lookup below, which says
                // nothing about what went wrong.
                if (cond.value == cond.upper_value)
                    return need_pol_item_defining_literal(
                        VariableConditionFrom<IntegerVariableID>{var, InRange == cond.op ? Equal : NotEqual, cond.value});
                static_cast<void>(need_invar(var, cond.value, cond.upper_value));
                return InRange == cond.op ? _imp->invars_that_exist.at(var).at(pair{cond.value, cond.upper_value}).first
                                          : _imp->invars_that_exist.at(var).at(pair{cond.value, cond.upper_value}).second;
            }
            throw NonExhaustiveSwitch{};
        }, //
        [&](const ViewOfIntegerVariableID & var) -> variant<ProofLine, XLiteral> {
            // If the view's been registered, V's atoms have proper Defs over
            // BinEnc(V) and the pol-item path looks just like a simple
            // variable's. The Equal/NotEqual throws below only fire on the
            // deview fallback for views first seen during proof logging.
            if (auto v_id = find_view(var)) {
                switch (cond.op) {
                    using enum VariableConditionOperator;
                case GreaterEqual: need_gevar(*v_id, cond.value); return _imp->atoms_for(*v_id).ge_defs.at(cond.value.raw_value).first;
                case Less: need_gevar(*v_id, cond.value); return _imp->atoms_for(*v_id).ge_defs.at(cond.value.raw_value).second;
                case Equal: need_direct_encoding_for(*v_id, cond.value); return _imp->atoms_for(*v_id).eq_defs.at(cond.value.raw_value).first;
                case NotEqual: need_direct_encoding_for(*v_id, cond.value); return _imp->atoms_for(*v_id).eq_defs.at(cond.value.raw_value).second;
                case InRange:
                case NotInRange:
                    // Width 1 is the eq atom on the view too; see the simple-variable arm.
                    if (cond.value == cond.upper_value)
                        return need_pol_item_defining_literal(
                            VariableConditionFrom<IntegerVariableID>{var, InRange == cond.op ? Equal : NotEqual, cond.value});
                    static_cast<void>(need_invar(*v_id, cond.value, cond.upper_value));
                    return InRange == cond.op ? _imp->invars_that_exist.at(*v_id).at(pair{cond.value, cond.upper_value}).first
                                              : _imp->invars_that_exist.at(*v_id).at(pair{cond.value, cond.upper_value}).second;
                }
                throw NonExhaustiveSwitch{};
            }
            switch (cond.op) {
                using enum VariableConditionOperator;
            case GreaterEqual:
                if (var.negate_first)
                    return need_pol_item_defining_literal(var.actual_variable < -(cond.value - var.then_add) + 1_i);
                else
                    return need_pol_item_defining_literal(var.actual_variable >= cond.value - var.then_add);
            case Less:
                if (var.negate_first)
                    return need_pol_item_defining_literal(var.actual_variable >= -(cond.value - var.then_add) + 1_i);
                else
                    return need_pol_item_defining_literal(var.actual_variable < cond.value - var.then_add);
            case Equal: throw UnimplementedException{};
            case NotEqual: throw UnimplementedException{};
            case InRange:
            case NotInRange:
                // Deview the interval onto the underlying variable, endpoints swapped
                // for a negated view, and take its Def line: on this path there is no
                // V-form line to be consistent with, because the view has no encoded
                // variable of its own.
                return need_pol_item_defining_literal(VariableConditionFrom<IntegerVariableID>{var.actual_variable, cond.op,
                    var.negate_first ? var.then_add - cond.upper_value : cond.value - var.then_add,
                    var.negate_first ? var.then_add - cond.value : cond.upper_value - var.then_add});
            }
            throw NonExhaustiveSwitch{};
        } //
    }
        .visit(cond.var);
}

auto NamesAndIDsTracker::create_literals_for_introduced_variable_value(SimpleIntegerVariableID id, Integer val, const string & name) -> void
{
    // These literals bypass the eq-atom defs table and the containment structures, which
    // is safe because an introduced variable has no bits encoding, so no range
    // literal can ever be defined over it.
    track_variable_name(id, to_string(id.index) + "intr_" + name); // hack!
    auto x = allocate_xliteral_meaning(id, EqualsOrGreaterEqual::Equals, val);
    _imp->store_condition(id == val, x);
}

auto NamesAndIDsTracker::need_proof_name(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond) -> void
{
    switch (cond.op) {
        using enum VariableConditionOperator;
    case Equal:
    case NotEqual: need_direct_encoding_for(cond.var, cond.value); break;
    case Less:
    case GreaterEqual: need_gevar(cond.var, cond.value); break;
    case InRange:
    case NotInRange:
        // Unconditional, unlike the other operators: need_invar is not only where a
        // range literal gets defined, it is also where it gets linked to its views'
        // (or its underlying variable's) matching literal. A condition that already
        // has a proof name may still be an unlinked partition cell, so short-circuiting
        // on find_condition here silently drops the link. See need_invar.
        static_cast<void>(need_invar(cond.var, cond.value, cond.upper_value));
        break;
    }
}

auto NamesAndIDsTracker::need_view_named_by(const ProofLiteral & lit) -> void
{
    if (! _imp->model)
        return;
    if (const auto * inner = std::get_if<Literal>(&lit))
        if (const auto * cond = std::get_if<IntegerVariableCondition>(inner))
            if (const auto * view = std::get_if<ViewOfIntegerVariableID>(&cond->var)) {
                // A view too wide for a bit vector of its own could not be
                // registered by anything, so its literals would keep the
                // deviewed spelling. The range rule (dev_docs/integer-ranges.md)
                // refuses the offset that would make one, so this is a guard.
                auto [lo, hi] = view_bounds(*view);
                if (bits_encoding_fits(lo, hi))
                    static_cast<void>(need_view(*view));
            }
}

auto NamesAndIDsTracker::need_all_proof_names_in(const SumOf<Weighted<PseudoBooleanTerm>> & sum) -> void
{
    for (auto & [_, v] : sum.terms)
        overloaded{
            [&](const ProofLiteral & lit) {
                need_view_named_by(lit);
                overloaded{
                    [&](const TrueLiteral &) {},                                                        //
                    [&](const FalseLiteral &) {},                                                       //
                    [&]<typename T_>(const VariableConditionFrom<T_> & cond) { need_proof_name(cond); } //
                }
                    .visit(simplify_literal(*this, lit));
            },                         //
            [&](const ProofFlag &) {}, //
            [&](const IntegerVariableID & var) {
                // A view gets its own bit vector the first time a model row
                // uses it, as an integer term here or through one of its
                // literals (need_view_named_by). need_view can only introduce
                // a view while the model is being written (it throws during
                // the proof-logging phase), so this is gated on _imp->model.
                if (_imp->model)
                    if (auto view = std::get_if<ViewOfIntegerVariableID>(&var))
                        static_cast<void>(need_view(*view));
            },                                                //
            [&](const ProofOnlySimpleIntegerVariableID &) {}, //
            [&](const ProofBitVariable &) {}                  //
        }
            .visit(v);
}

auto NamesAndIDsTracker::need_all_proof_names_in(const Literals & lits) -> void
{
    for (auto & lit : lits) {
        need_view_named_by(lit);
        overloaded{
            [&](const TrueLiteral &) {},                                                        //
            [&](const FalseLiteral &) {},                                                       //
            [&]<typename T_>(const VariableConditionFrom<T_> & cond) { need_proof_name(cond); } //
        }
            .visit(simplify_literal(*this, lit));
    }
}

auto NamesAndIDsTracker::need_all_proof_names_in(const HalfReifyOnConjunctionOf & h) -> void
{
    for (auto & term : h)
        overloaded{
            [&](const ProofLiteral & lit) {
                need_view_named_by(lit);
                overloaded{
                    [&](const TrueLiteral &) {},                                                        //
                    [&](const FalseLiteral &) {},                                                       //
                    [&]<typename T_>(const VariableConditionFrom<T_> & cond) { need_proof_name(cond); } //
                }
                    .visit(simplify_literal(*this, lit));
            },                               //
            [&](const ProofFlag &) {},       //
            [&](const ProofBitVariable &) {} //
        }
            .visit(term);
}

auto NamesAndIDsTracker::negative_bit_coefficient(const SimpleOrProofOnlyIntegerVariableID & id) -> Integer
{
    auto it = _imp->integer_variable_bits_to_size_and_proof_vars.find(id);
    if (it == _imp->integer_variable_bits_to_size_and_proof_vars.end())
        throw ProofError("missing bits");
    return it->second.first;
}

auto NamesAndIDsTracker::each_bit(const SimpleOrProofOnlyIntegerVariableID & id) -> generator<pair<Integer, XLiteral>>
{
    auto it = _imp->integer_variable_bits_to_size_and_proof_vars.find(id);
    if (it == _imp->integer_variable_bits_to_size_and_proof_vars.end())
        throw ProofError("missing bits");
    for (auto & [c, n] : it->second.second)
        co_yield pair{c, n};
}

auto NamesAndIDsTracker::get_bit(const gcs::innards::SimpleOrProofOnlyIntegerVariableID & var, Integer position) -> pair<Integer, XLiteral>
{
    auto it = _imp->integer_variable_bits_to_size_and_proof_vars.find(var);
    if (it == _imp->integer_variable_bits_to_size_and_proof_vars.end())
        throw ProofError("missing bits");

    return it->second.second.at(position.as_index());
}

auto NamesAndIDsTracker::get_bit(const ProofBitVariable & bit) -> pair<Integer, XLiteral>
{
    auto it = _imp->integer_variable_bits_to_size_and_proof_vars.find(bit.for_var);
    if (it == _imp->integer_variable_bits_to_size_and_proof_vars.end())
        throw ProofError("missing bits");

    auto bit_data = it->second.second.at(bit.position.as_index());

    if (! bit.positive)
        bit_data.second.negated = ! bit_data.second.negated;

    return bit_data;
}

auto NamesAndIDsTracker::num_bits(const gcs::innards::SimpleOrProofOnlyIntegerVariableID & var) -> Integer
{
    auto it = _imp->integer_variable_bits_to_size_and_proof_vars.find(var);
    if (it == _imp->integer_variable_bits_to_size_and_proof_vars.end())
        throw ProofError("missing bits");

    return Integer(it->second.second.size());
}

auto NamesAndIDsTracker::track_bits(
    const SimpleOrProofOnlyIntegerVariableID & id, Integer negative_coeff, const vector<pair<Integer, XLiteral>> & bit_vars) -> void
{
    auto [_, inserted] = _imp->integer_variable_bits_to_size_and_proof_vars.emplace(id, pair{negative_coeff, bit_vars});
    if (inserted) {
        // bit_vars carries the sign bit too, at its negative coefficient.
        Integer lowest = 0_i, highest = 0_i;
        for (const auto & [c, _] : bit_vars)
            (c < 0_i ? lowest : highest) += c;
        _imp->atoms_for(id).bits_span = pair{lowest, highest};
    }
}

auto NamesAndIDsTracker::allocate_flag_index() -> unsigned long long
{
    return _imp->flags.size() / 2;
}

auto NamesAndIDsTracker::track_eqvar(
    SimpleIntegerVariableID id, Integer val, const pair<variant<ProofLine, XLiteral>, variant<ProofLine, XLiteral>> & names) -> void
{
    _imp->atoms_for(id).eq_defs.try_emplace(val.raw_value, names);
}

auto NamesAndIDsTracker::need_direct_encoding_for(SimpleOrProofOnlyIntegerVariableID id, Integer v) -> void
{
    if (_imp->find_condition(id == v))
        return;

    auto eqvar = allocate_xliteral_meaning(id, EqualsOrGreaterEqual::Equals, v);
    _imp->store_condition(id == v, eqvar);

    auto bounds = _imp->integer_variable_definition_bounds.find(id);
    ProofLine forwards_line, reverse_line;

    // Model-path eq-atom definitions are labelled @<base>[eq<v>][r]/[f] (see
    // definitional_label_base): @i[name] for a real variable, @po[index] for a
    // proof-only one, so they are referenced (e.g. in a view's deview-form) by
    // name rather than line number. A bracket-nesting real-variable name has no
    // valid label and falls back to the unlabelled definitional form.
    auto eq_base = definitional_label_base(id);
    auto add_eq = [&](const char * role, const WPBSumLE & ineq, const HalfReifyOnConjunctionOf & reif) -> ProofLine {
        return _imp->model->add_labelled_constraint(eq_base + "[eq" + to_string(v.raw_value) + "][" + role + "]", ineq, reif);
    };

    // The compact boolean encoding defines an eq atom at a bound using only the
    // one non-trivial order literal (eq(lower) <=> ~ge(lower+1), since ge(lower)
    // is always true; eq(upper) <=> ge(upper), since ge(upper+1) is always
    // false). With it off (the default), every eq atom defined here -- including
    // those at the bounds -- is the full eq(v) <=> ge(v) & ~ge(v+1), so the trivial
    // ge(lower) and ge(upper+1) literals are materialised (need_gevar emits and
    // fixes them), matching cake_pb_cp's eager encoding. An eq atom that is a
    // primitive literal is not defined here at all, so the option does not reach
    // it: every value literal of a direct-only variable, including the single bit
    // of a default {0,1} variable, has its condition stored when the variable is
    // set up, and returned at the top of this function.
    if (_imp->use_compact_boolean_encoding && bounds != _imp->integer_variable_definition_bounds.end() && bounds->second.first == v) {
        // it's a lower bound
        if (_imp->logger && _imp->assertion_level <= AssertionLevel::Links) {
            visit(
                [&](const auto & id) {
                    auto [_f_line, _r_line] =
                        _imp->logger->emit_red_proof_lines_reifying(WPBSum{} + 1_i * ! (id >= (v + 1_i)) >= 1_i, id == v, ProofLevel::TopAndCore);
                    forwards_line = _f_line;
                    reverse_line = _r_line;
                },
                id);
        }
        else if (! _imp->logger) {
            visit(
                [&](const auto & id) {
                    forwards_line = add_eq("r", WPBSum{} + 1_i * ! (id >= (v + 1_i)) >= 1_i, {{id == v}});
                    reverse_line = add_eq("f", WPBSum{} + 1_i * (id >= (v + 1_i)) >= 1_i, {{id != v}});
                },
                id);
            ++_imp->model_variables;
        }
    }
    else if (_imp->use_compact_boolean_encoding && bounds != _imp->integer_variable_definition_bounds.end() && bounds->second.second == v) {
        // it's an upper bound
        if (_imp->logger && _imp->assertion_level <= AssertionLevel::Links) {
            visit(
                [&](const auto & id) {
                    auto [_f_line, _r_line] =
                        _imp->logger->emit_red_proof_lines_reifying(WPBSum{} + 1_i * (id >= v) >= 1_i, id == v, ProofLevel::TopAndCore);
                    forwards_line = _f_line;
                    reverse_line = _r_line;
                },
                id);
        }
        else if (! _imp->logger) {
            visit(
                [&](const auto & id) {
                    forwards_line = add_eq("r", WPBSum{} + 1_i * (id >= v) >= 1_i, {{id == v}});
                    reverse_line = add_eq("f", WPBSum{} + 1_i * ! (id >= v) >= 1_i, {{id != v}});
                },
                id);
            ++_imp->model_variables;
        }
    }
    else {
        // neither a lower nor an upper bound
        if (_imp->logger && _imp->assertion_level <= AssertionLevel::Links)
            visit(
                [&](const auto & id) {
                    auto [_f_line, _r_line] = _imp->logger->emit_red_proof_lines_reifying(
                        WPBSum{} + (1_i * (id >= v)) + (1_i * ! (id > v)) >= 2_i, id == v, ProofLevel::TopAndCore);
                    forwards_line = _f_line;
                    reverse_line = _r_line;
                },
                id);
        else if (! _imp->logger) {
            visit(
                [&](const auto & id) {
                    forwards_line = add_eq("r", WPBSum{} + 1_i * (id >= v) + 1_i * ! (id > v) >= 2_i, {{id == v}});
                    reverse_line = add_eq("f", WPBSum{} + 1_i * ! (id >= v) + 1_i * (id > v) >= 1_i, {{id != v}});
                },
                id);
            ++_imp->model_variables;
        }
    }

    _imp->atoms_for(id).eq_defs.try_emplace(v.raw_value, pair{forwards_line, reverse_line});
    note_rup_hint_line_for(id, forwards_line);
    note_rup_hint_line_for(id, reverse_line);

    // If `id` is a view's proof-only var, eagerly emit the
    // eq-atom-level link `V=v <=> X=k_x` as two RUP lines. The GE-atom
    // links + the V- and X-side eq Defs are already in F at this point
    // (need_gevar(V,v), need_gevar(V,v+1), and need_direct_encoding_for(X,k_x)
    // are all called by this point), so each direction is UP-closable:
    //
    //   ~V=v OR X=k_x:  V=v UP-derives V>=v and ~V>=v+1 (eq fwd),
    //     then x_cond and ~x_cond+1 via GE links, then X=k_x by Def(X=k_x)
    //     reverse fed with both sides forced -- conflict with assumed ~X=k_x.
    //   ~X=k_x OR V=v:  symmetric.
    //
    // Without these eq-atom links, propagator-derived V<->Y lemmas combined
    // with X-atom guesses from search couldn't UP-chain V=v <-> X=k_x, and
    // backtrack-from-guess Bt verifications stalled with several remaining
    // values for Y.
    if (auto pid_ptr = std::get_if<ProofOnlySimpleIntegerVariableID>(&id)) {
        auto view_it = _imp->view_proof_only_to_view.find(*pid_ptr);
        if (view_it != _imp->view_proof_only_to_view.end()) {
            const auto & view = view_it->second;
            // V := s*X + c, V=v <=> X = (v-c)/s.
            //   s=+1: X = v - c.
            //   s=-1: X = c - v.
            Integer x_threshold = view.negate_first ? view.then_add - v : v - view.then_add;
            need_direct_encoding_for(view.actual_variable, x_threshold);

            ProofVariableCondition v_cond{*pid_ptr, VariableConditionOperator::Equal, v};
            IntegerVariableID x_var{view.actual_variable};
            auto x_cond = (x_var == x_threshold);
            // Always queue this (it delays to proof start when the logger
            // isn't attached yet during model building); decide whether to
            // emit based on using_assertions() *inside* the lambda, when the
            // logger definitely exists. Guarding on _imp->logger out here
            // drops the step entirely during model building, losing the
            // channelling between the proof-only encoding and the actual
            // variable. See the matching pattern in need_gevar's bound links.
            emit_proof_line_now_or_at_start([this, id, v_cond, x_cond](ProofLogger * const logger) {
                if (logger->get_assertion_level() > AssertionLevel::Links)
                    return;

                auto assert_or_rup = logger->get_assertion_level() == AssertionLevel::Links
                    ? ProofRule(AssertProofRule{})
                    : ProofRule(RUPProofRule{.needs = RUPNeeds::EncodingsOnly});
                note_rup_hint_line_for(id, logger->emit(assert_or_rup, WPBSum{} + 1_i * ! v_cond + 1_i * x_cond >= 1_i, ProofLevel::TopAndCore));
                note_rup_hint_line_for(id, logger->emit(assert_or_rup, WPBSum{} + 1_i * ! x_cond + 1_i * v_cond >= 1_i, ProofLevel::TopAndCore));
            });
        }
    }

    // Nothing beyond this point needs to be emmitted at AssertionLevel::Links
    if (_imp->assertion_level > AssertionLevel::Links)
        return;

    // Reverse direction: see the matching block in need_gevar above.
    if (auto sid_ptr = std::get_if<SimpleIntegerVariableID>(&id)) {
        if (auto it = _imp->views_of_variable.find(*sid_ptr); it != _imp->views_of_variable.end()) {
            auto views_copy = it->second;
            for (const auto & view_pid : views_copy) {
                const auto & view = _imp->view_proof_only_to_view.at(view_pid);
                Integer v_value = view.negate_first ? view.then_add - v : v + view.then_add;
                need_direct_encoding_for(view_pid, v_value);
            }
        }
    }

    // Link this new eq atom (a singleton [v, v]) to its immediate range containers,
    // so a rejected container propagates ~(id == v). Most variables never have any
    // range literals, so the containment tree is only maintained once one exists.
    link_immediate_containment(id, v, v);
    if (auto tree = _imp->containment_trees.find(id); tree != _imp->containment_trees.end())
        tree->second.insert(v, v);

    // On a partitioned variable, every eq atom is a singleton cell: split the
    // containing cell, so that interval coverings reach the atoms that per-value
    // conclusions are logged over.
    if (_imp->interval_partitions.contains(id)) {
        auto [lb, ub] = _imp->integer_variable_definition_bounds.at(id);
        if (lb <= v && v <= ub) {
            ensure_partition_cut(id, v);
            ensure_partition_cut(id, v + 1_i);
        }
    }
}

auto NamesAndIDsTracker::definitional_label_base(const SimpleOrProofOnlyIntegerVariableID & id) const -> string
{
    if (auto it = _imp->pb_bases.find(id); it != _imp->pb_bases.end())
        return it->second;
    return visit(overloaded{                                                                              //
                     [&](const SimpleIntegerVariableID &) -> string { return "i[" + name_of(id) + "]"; }, //
                     [&](const ProofOnlySimpleIntegerVariableID & pid) -> string { return "po[" + to_string(pid.index) + "]"; }},
        id);
}

auto NamesAndIDsTracker::pb_base_of(const SimpleOrProofOnlyIntegerVariableID & id) const -> string
{
    if (auto it = _imp->pb_bases.find(id); it != _imp->pb_bases.end())
        return it->second;
    return visit(overloaded{                                                                                  //
                     [&](const SimpleIntegerVariableID &) -> string { return format("i[{}]", name_of(id)); }, //
                     [&](const ProofOnlySimpleIntegerVariableID & pid) -> string { return format("p[{}_{}]", pid.index, name_of(id)); }},
        id);
}

auto NamesAndIDsTracker::need_gevar(SimpleOrProofOnlyIntegerVariableID id, Integer v) -> void
{
    if (_imp->find_condition(id >= v))
        return;

    auto gevar = allocate_xliteral_meaning(id, EqualsOrGreaterEqual::GreaterEqual, v);
    _imp->store_condition(id >= v, gevar);

    // gevar -> bits
    if (_imp->logger && _imp->assertion_level > AssertionLevel::Definitions) {
        _imp->atoms_for(id).ge_defs.try_emplace(
            v.raw_value, make_pair(ProofLine{}, ProofLine{})); // Don't output geqvar definitions if using assertions
    }
    else if (_imp->logger) {
        auto def_lines = visit(
            [&](const auto & id) { return _imp->logger->emit_red_proof_lines_reifying(WPBSum{} + (1_i * id) >= v, id >= v, ProofLevel::TopAndCore); },
            id);
        _imp->atoms_for(id).ge_defs.try_emplace(v.raw_value, def_lines);
        note_rup_hint_line_for(id, def_lines.first);
        note_rup_hint_line_for(id, def_lines.second);
    }
    else {
        // Label the two halves @<base>[ge<v>][r]/[f]: the base is @i[name] for a
        // real variable (matching cake_pb_cp) or @po[index] for a proof-only one
        // (cake never sees it). The first emitted half (the id>=v reif, carrying
        // ~ge..) is cake's [r]; the second is [f]. v may be negative -- veripb
        // 3.0.2 allows `-` in @labels.
        string ge_label = definitional_label_base(id) + "[ge" + to_string(v.raw_value) + "]";
        auto def_lines = visit(
            [&](const auto & vid) -> pair<ProofLine, ProofLine> {
                return pair{_imp->model->add_labelled_constraint(ge_label + "[r]", WPBSum{} + (1_i * vid) >= v, {{vid >= v}}),
                    _imp->model->add_labelled_constraint(ge_label + "[f]", WPBSum{} + (-1_i * vid) >= -v + 1_i, {{vid < v}})};
            },
            id);
        _imp->atoms_for(id).ge_defs.try_emplace(v.raw_value, def_lines);
        note_rup_hint_line_for(id, def_lines.first);
        note_rup_hint_line_for(id, def_lines.second);
        ++_imp->model_variables;
    }

    // is it a bound?
    auto bounds = _imp->integer_variable_definition_bounds.find(id);

    // A variable whose bounds are not a trivial OPB consequence (see
    // bounds_not_trivially_derivable) gets no boundary pin -- pinning it would emit a
    // top-of-proof RUP line that is not actually reverse-unit-propagatable; its owner
    // derives the bounds explicitly instead.
    bool trivial_boundary = ! _imp->bounds_not_trivially_derivable.contains(id);

    // Inv-Bound (dev_docs/literal-encodings.tex) asks for one pin a side: the unit
    // for the largest defined order cut at or below the declared lower bound, and
    // for the smallest above the declared upper. The cut at the declared bound
    // itself is the extreme one on its side, so pinning that --- and nothing else
    // --- discharges the invariant, every other out-of-range cut following from it
    // down the order chain (Inv-Chain, via Lemma 3.3). Pinning each out-of-range
    // cut as it appeared, which is what this used to do, is stronger than the
    // invariant asks and costs a persistent unit apiece: 2,258 of them across 68
    // variable-and-side pairs on the tsp example, one cost variable carrying 255.
    //
    // Pinning the extreme cut of whatever is defined so far would not do, because
    // cuts are created in no useful order: on the lower side the invariant wants
    // the largest one, and a stream of cuts arriving in increasing order would
    // need a fresh pin each time. The declared bound is the maximum possible such
    // value, which is what makes pinning there a one-off.
    if (trivial_boundary && bounds != _imp->integer_variable_definition_bounds.end()) {
        auto [declared_lower, declared_upper] = bounds->second;
        if (declared_lower >= v)
            ensure_boundary_pin(id, declared_lower, false);
        if (declared_upper < v)
            ensure_boundary_pin(id, declared_upper + 1_i, true);
    }

    auto & other_gevars = _imp->gevar_values[id];
    auto this_gevar = other_gevars.insert(v).first;
    auto higher_gevar = next(this_gevar);

    // Returns a shared PolBuilder (rather than a rendered string) so the line
    // references resolve to *relative* indices at emit time -- a workflow-2
    // requirement: under cake_pb_cp the OPB has a different constraint count, so
    // an absolute `pol 50 ...` would point at the wrong (or deleted) constraint.
    // emit_proof_line_now_or_at_start may defer the lambda to proof start, hence
    // the shared_ptr capture (the std::function it stores must stay copyable).
    auto make_pol_chain_line = [&](IntegerVariableCondition cond1, IntegerVariableCondition cond2) -> shared_ptr<PolBuilder> {
        auto b = make_shared<PolBuilder>();
        b->add_for_literal(*this, ! cond1).add_for_literal(*this, ! cond2).saturate();
        return b;
    };

    // implied by the next highest gevar, if there is one?
    auto link_hint = AssertionAnnotation{.hint_name = hints::BoundLink::hint_name};
    if (higher_gevar != other_gevars.end()) {
        overloaded{
            [&](const ProofOnlySimpleIntegerVariableID & id) {
                auto chain_con = WPBSum{} + (1_i * (id >= v)) + (1_i * ! (id >= *higher_gevar)) >= 1_i;
                emit_proof_line_now_or_at_start([this, id, c = chain_con, link_hint](ProofLogger * const logger) {
                    if (logger->get_assertion_level() > AssertionLevel::Links)
                        return;
                    ProofRule assert_or_rup = logger->get_assertion_level() == AssertionLevel::Links
                        ? ProofRule(AssertProofRule{})
                        : ProofRule(RUPProofRule{.needs = RUPNeeds::EncodingsOnly});
                    note_rup_hint_line_for(id, logger->emit(assert_or_rup, c, ProofLevel::TopAndCore, link_hint));
                });
            }, //
            [&](const SimpleIntegerVariableID & id) {
                if (_imp->assertion_level > AssertionLevel::Links) {
                    return;
                }
                else if (_imp->assertion_level == AssertionLevel::Links) {
                    auto chain_con = WPBSum{} + (1_i * (id >= v)) + (1_i * ! (id >= *higher_gevar)) >= 1_i;
                    emit_proof_line_now_or_at_start([this, id, c = chain_con, link_hint](ProofLogger * const logger) {
                        note_rup_hint_line_for(id, logger->emit(AssertProofRule{}, c, ProofLevel::TopAndCore, link_hint));
                    });
                }
                else {
                    auto pol = make_pol_chain_line(id >= v, ! (id >= *higher_gevar));
                    emit_proof_line_now_or_at_start(
                        [this, id, pol](ProofLogger * const logger) { note_rup_hint_line_for(id, pol->emit(*logger, ProofLevel::TopAndCore)); });
                }
            } //
        }
            .visit(id);
    }

    // implies the next lowest gevar, if there is one?
    if (this_gevar != other_gevars.begin()) {
        overloaded{
            [&](const ProofOnlySimpleIntegerVariableID & id) {
                auto chain_con = WPBSum{} + (1_i * (id >= *prev(this_gevar))) + (1_i * ! (id >= v)) >= 1_i;
                emit_proof_line_now_or_at_start([this, id, c = chain_con, link_hint = link_hint](ProofLogger * const logger) {
                    if (logger->get_assertion_level() > AssertionLevel::Links)
                        return;
                    ProofRule assert_or_rup = logger->get_assertion_level() == AssertionLevel::Links
                        ? ProofRule(AssertProofRule{})
                        : ProofRule(RUPProofRule{.needs = RUPNeeds::EncodingsOnly});
                    note_rup_hint_line_for(id, logger->emit(assert_or_rup, c, ProofLevel::TopAndCore, link_hint));
                });
            }, //
            [&](const SimpleIntegerVariableID & id) {
                if (_imp->assertion_level > AssertionLevel::Links) {
                    return;
                }
                else if (_imp->assertion_level == AssertionLevel::Links) {
                    auto chain_con = WPBSum{} + (1_i * (id >= *prev(this_gevar))) + (1_i * ! (id >= v)) >= 1_i;
                    emit_proof_line_now_or_at_start([this, id, c = chain_con, link_hint = link_hint](ProofLogger * const logger) {
                        note_rup_hint_line_for(id, logger->emit(AssertProofRule{}, c, ProofLevel::TopAndCore, link_hint));
                    });
                }
                else {
                    auto pol = make_pol_chain_line(id >= *prev(this_gevar), ! (id >= v));
                    emit_proof_line_now_or_at_start(
                        [this, id, pol](ProofLogger * const logger) { note_rup_hint_line_for(id, pol->emit(*logger, ProofLevel::TopAndCore)); });
                }
            } //
        }
            .visit(id);
    }

    // If `id` is a view's proof-only var, eagerly pol-derive the
    // atom-level link to the corresponding X-atom so propagator inferences
    // that mix V-atoms (from view literals via simplify_literal) and X-atoms
    // (from search guesses or other propagator inferences) can UP across
    // them without needing to case-split through the bit-vector link
    // alone. Two pol lines per V-atom — one for each direction of the iff:
    //
    //   D1: ~v>=k OR x_cond >= 1   = (v>=k -> x_cond)
    //   D2: ~x_cond OR v>=k >= 1   = (x_cond -> v>=k)
    //
    // where x_cond = (X >= v-c) for s=+1 and x_cond = ~(X >= c-v+1) for s=-1.
    //
    // Both directions sum three constraints whose BinEnc terms cancel
    // exactly, leaving an at-least-one over the two atom literals after
    // saturation. The choice of fwd vs rev for the X-atom Def flips with s:
    //   s=+1: D1 uses Def(v) fwd + LE + Def(x) rev; D2 uses rev + GE + fwd.
    //   s=-1: D1 uses Def(v) fwd + LE + Def(x) fwd; D2 uses rev + GE + rev.
    //
    // Both lines queued via emit_proof_line_now_or_at_start so they land at
    // the top of the proof, alongside the standard order-encoding chain
    // links, rather than as extra OPB axioms.
    if (_imp->assertion_level > AssertionLevel::Links)
        return;

    if (auto pid_ptr = std::get_if<ProofOnlySimpleIntegerVariableID>(&id)) {
        auto view_it = _imp->view_proof_only_to_view.find(*pid_ptr);
        if (view_it != _imp->view_proof_only_to_view.end()) {
            const auto & view = view_it->second;
            Integer x_threshold = view.negate_first ? view.then_add - v + 1_i : v - view.then_add;
            need_gevar(view.actual_variable, x_threshold);
            if (_imp->assertion_level == AssertionLevel::Links) {
                // Definitions are omitted at this level, instead assert the view links that the
                // pol lines below would derive.
                auto v_atom = (*pid_ptr >= v);
                auto x_atom = (view.actual_variable >= x_threshold);
                auto x_cond = view.negate_first ? ! x_atom : x_atom;
                auto d1 = WPBSum{} + 1_i * ! v_atom + 1_i * x_cond >= 1_i;
                auto d2 = WPBSum{} + 1_i * ! x_cond + 1_i * v_atom >= 1_i;
                emit_proof_line_now_or_at_start([this, id, d1, d2, link_hint](ProofLogger * const logger) {
                    note_rup_hint_line_for(id, logger->emit(AssertProofRule{}, d1, ProofLevel::TopAndCore, link_hint));
                    note_rup_hint_line_for(id, logger->emit(AssertProofRule{}, d2, ProofLevel::TopAndCore, link_hint));
                });
                return;
            }

            auto v_defs = _imp->atoms_for(id).ge_defs.at(v.raw_value);
            auto x_defs = _imp->atoms_for(SimpleOrProofOnlyIntegerVariableID{view.actual_variable}).ge_defs.at(x_threshold.raw_value);
            auto link = _imp->view_link_ids.at(*pid_ptr);
            auto * v_fwd_line = std::get_if<ProofLine>(&v_defs.first);
            auto * v_rev_line = std::get_if<ProofLine>(&v_defs.second);
            auto * x_fwd_line = std::get_if<ProofLine>(&x_defs.first);
            auto * x_rev_line = std::get_if<ProofLine>(&x_defs.second);
            if (v_fwd_line && v_rev_line && x_fwd_line && x_rev_line) {
                bool neg = view.negate_first;
                ProofLine d1_x = neg ? *x_fwd_line : *x_rev_line;
                ProofLine d2_x = neg ? *x_rev_line : *x_fwd_line;
                // Shared PolBuilders (not rendered strings) so the line refs emit
                // as relative indices -- see make_pol_chain_line above for why.
                auto b1 = make_shared<PolBuilder>();
                b1->add(*v_fwd_line).add(link.first).add(d1_x).saturate();
                auto b2 = make_shared<PolBuilder>();
                b2->add(*v_rev_line).add(link.second).add(d2_x).saturate();
                emit_proof_line_now_or_at_start([this, id, b1, b2](ProofLogger * const logger) {
                    note_rup_hint_line_for(id, b1->emit(*logger, ProofLevel::TopAndCore));
                    note_rup_hint_line_for(id, b2->emit(*logger, ProofLevel::TopAndCore));
                });
            }
        }
    }

    // Reverse direction: if `id` is a bare underlying variable that has
    // views registered over it, recursively trigger the matching V_ge
    // atom for each view. The V-side need_gevar then runs the link
    // emission above. Without this, an X atom introduced before any V
    // atom of the same value would never get a link in F.
    if (auto sid_ptr = std::get_if<SimpleIntegerVariableID>(&id)) {
        if (auto it = _imp->views_of_variable.find(*sid_ptr); it != _imp->views_of_variable.end()) {
            auto views_copy = it->second;
            for (const auto & view_pid : views_copy) {
                const auto & view = _imp->view_proof_only_to_view.at(view_pid);
                Integer v_value = view.negate_first ? view.then_add - v + 1_i : v + view.then_add;
                need_gevar(view_pid, v_value);
            }
        }
    }
}

auto NamesAndIDsTracker::link_immediate_containment(SimpleOrProofOnlyIntegerVariableID id, Integer lo, Integer hi) -> void
{
    if (! _imp->logger || _imp->logger->get_assertion_level() > AssertionLevel::Links) // Should be unreachable at AssertionLevel::Links anyway
        return;

    auto tree_it = _imp->containment_trees.find(id);
    if (tree_it == _imp->containment_trees.end())
        return;
    const auto & tree = tree_it->second;

    // A child -> parent containment edge (~child OR parent) as a rup line. A width-1
    // literal is its eq atom; nothing fits strictly inside a width-1 literal, so a
    // parent is always a range.
    auto emit_edge = [&](Integer clo, Integer chi, Integer plo, Integer phi) {
        visit(
            [&](const auto & id) {
                WPBSum edge;
                if (clo == chi)
                    edge += 1_i * (id != clo);
                else
                    edge += 1_i * not_in_range(id, clo, chi);
                edge += 1_i * in_range(id, plo, phi);
                note_rup_hint_line_for(
                    id, _imp->logger->emit(RUPProofRule{.needs = RUPNeeds::EncodingsOnly}, move(edge) >= 1_i, ProofLevel::TopAndCore));
            },
            id);
    };

    // self -> minimal containers: walking candidates by decreasing lo (ties:
    // increasing hi), a candidate is minimal exactly when its hi is strictly below
    // every hi seen so far, since everything seen so far has a lo at least as big.
    vector<pair<Integer, Integer>> found;
    tree.for_each_containing(lo, hi, [&](Integer c, Integer d) {
        if (c != lo || d != hi)
            found.emplace_back(c, d);
    });
    sort(found, [](const pair<Integer, Integer> & x, const pair<Integer, Integer> & y) {
        return x.first == y.first ? x.second < y.second : x.first > y.first;
    });
    optional<Integer> least_hi;
    for (const auto & [c, d] : found)
        if (! least_hi || d < *least_hi) {
            emit_edge(lo, hi, c, d);
            least_hi = d;
        }

    // maximal contained literals -> self, by the mirrored argument.
    if (lo != hi) {
        found.clear();
        tree.for_each_contained_in(lo, hi, [&](Integer c, Integer d) {
            if (c != lo || d != hi)
                found.emplace_back(c, d);
        });
        sort(found, [](const pair<Integer, Integer> & x, const pair<Integer, Integer> & y) {
            return x.first == y.first ? x.second > y.second : x.first < y.first;
        });
        optional<Integer> greatest_hi;
        for (const auto & [c, d] : found)
            if (! greatest_hi || d > *greatest_hi) {
                emit_edge(c, d, lo, hi);
                greatest_hi = d;
            }
    }
}

auto NamesAndIDsTracker::define_plain_invar(SimpleOrProofOnlyIntegerVariableID id, Integer lo, Integer hi) -> void
{
    // Idempotent: defining a literal twice would allocate it a second xliteral, emit a
    // second reification pair and give it a duplicate containment-tree entry. The
    // partition machinery can now be re-entered part way through (see the single-cell
    // case in define_invar_with_covering), so this is reachable rather than defensive.
    if (_imp->invars_that_exist[id].contains(pair{lo, hi}))
        return;

    // Both order-encoding cuts; need_gevar threads them into the order chain, and
    // emits the bound-axiom units for any cut outside the definition bounds.
    need_gevar(id, lo);
    need_gevar(id, hi + 1_i);

    auto x = allocate_xliteral_meaning(id, lo, hi);
    _imp->store_condition(in_range(id, lo, hi), x);

    // Between here and the invars_that_exist entry below, the literal is *findable but
    // not defined*. Nothing may render it into a proof line in that window: doing so
    // would reach xliteral_for_ensuring's range branch, re-enter need_invar, take the
    // single-cell path, and define the literal a second time -- the idempotence guard
    // above tests invars_that_exist, which is not yet populated. Nothing does, because
    // the only emission in between is the reification, which goes through the ostream
    // overload of emit_inequality_to with EnsureNames::No. Keep it that way.

    auto will_define = _imp->logger->get_assertion_level() <= AssertionLevel::Links;
    // Struggling to get clang-format to behave here...
    auto lines = will_define //
        ? visit(
              [&](const auto & id) {
                  return _imp->logger->emit_red_proof_lines_reifying(
                      WPBSum{} + (1_i * (id >= lo)) + (1_i * ! (id > hi)) >= 2_i, in_range(id, lo, hi), ProofLevel::TopAndCore);
              },
              id)
        : make_pair(ProofLine{}, ProofLine{});

    _imp->invars_that_exist[id].emplace(pair{lo, hi}, lines);
    note_rup_hint_line_for(id, lines.first);
    note_rup_hint_line_for(id, lines.second);

    // No containment tree apparatus needed at higher assertion levels.
    if (_imp->logger->get_assertion_level() > AssertionLevel::Links)
        return;

    // Containment edges let a rejected literal propagate down to the literals a
    // conflict is written over; the order chain alone does not give this. The
    // variable's first range literal creates its containment tree, seeded with
    // the eq atoms that already exist.
    if (! _imp->containment_trees.contains(id)) {
        auto & tree = _imp->containment_trees[id];
        if (const auto * atoms = _imp->find_atoms(id))
            for (const auto & [v, _] : atoms->eq_defs)
                tree.insert(Integer{v}, Integer{v});
    }
    link_immediate_containment(id, lo, hi);
    _imp->containment_trees[id].insert(lo, hi);
}

auto NamesAndIDsTracker::append_cell_literal_to(WPBSum & sum, SimpleOrProofOnlyIntegerVariableID id, Integer lo, Integer hi) -> void
{
    visit(
        [&](const auto & id) {
            if (lo == hi)
                sum += 1_i * (id == lo);
            else
                sum += 1_i * in_range(id, lo, hi);
        },
        id);
}

auto NamesAndIDsTracker::ensure_partition_cut(SimpleOrProofOnlyIntegerVariableID id, Integer p) -> void
{
    if (_imp->logger->get_assertion_level() > AssertionLevel::Links)
        return;

    auto & boundaries = _imp->interval_partitions.at(id);
    if (boundaries.contains(p))
        return;

    // p falls strictly inside the cell [a, b].
    auto above = boundaries.upper_bound(p);
    auto a = *prev(above), b = *above - 1_i;

    // Insert the boundary before defining the halves: a width-1 half goes through
    // need_direct_encoding_for, whose partition maintenance re-enters here and must
    // see both of its cuts already present (making the re-entry a no-op).
    boundaries.insert(p);

    auto define_cell = [&](Integer cell_lo, Integer cell_hi) {
        if (cell_lo == cell_hi)
            need_direct_encoding_for(id, cell_lo);
        else
            define_plain_invar(id, cell_lo, cell_hi);
    };
    define_cell(a, p - 1_i);
    define_cell(p, b);

    // The split covering: the split cell is no longer a leaf, so unit propagation
    // falsifies it through its two halves. Coverings compose across refinements, so
    // the split cell's appearances in earlier coverings are never revisited.
    WPBSum covering;
    visit([&](const auto & id) { covering += 1_i * not_in_range(id, a, b); }, id);
    append_cell_literal_to(covering, id, a, p - 1_i);
    append_cell_literal_to(covering, id, p, b);
    note_rup_hint_line_for(id, _imp->logger->emit(RUPProofRule{.needs = RUPNeeds::EncodingsOnly}, move(covering) >= 1_i, ProofLevel::TopAndCore));
}

auto NamesAndIDsTracker::init_interval_partition(SimpleOrProofOnlyIntegerVariableID id, Integer request_lo, Integer request_hi) -> void
{
    if (_imp->logger->get_assertion_level() > AssertionLevel::Links)
        return;

    auto [lb, ub] = _imp->integer_variable_definition_bounds.at(id);
    auto & boundaries = _imp->interval_partitions[id];
    boundaries.insert(lb);
    boundaries.insert(ub + 1_i);

    // Every pre-existing eq atom becomes a singleton cell, so that coverings can
    // reach conclusions already logged over those atoms.
    if (const auto * atoms = _imp->find_atoms(id))
        for (const auto & [raw_v, _] : atoms->eq_defs)
            if (Integer v{raw_v}; lb <= v && v <= ub) {
                boundaries.insert(v);
                boundaries.insert(v + 1_i);
            }

    boundaries.insert(request_lo);
    boundaries.insert(request_hi + 1_i);

    // Define a literal for every cell, then emit the at-least-one clause over the
    // top-level partition, which gives wipeout detection at the literal level. It is
    // RUP from the bound axioms via the cells' reverse reifications and the order
    // chain.
    //
    // Defining a cell can re-enter here and insert further boundaries (mirroring a
    // cell across a view link requests it on the far side, which requests it back).
    // std::set iterators survive insertion, so the walk simply also visits the finer
    // cells, and the covering can end up naming a since-split literal alongside its
    // halves. That is still an at-least-one over a set that covers the range, so it is
    // still RUP and still does its job -- but it is not always the leaf partition the
    // name suggests.
    WPBSum root_covering;
    for (auto it = boundaries.begin(); next(it) != boundaries.end(); ++it) {
        auto cell_lo = *it, cell_hi = *next(it) - 1_i;
        if (cell_lo == cell_hi)
            need_direct_encoding_for(id, cell_lo);
        else
            define_plain_invar(id, cell_lo, cell_hi);
        append_cell_literal_to(root_covering, id, cell_lo, cell_hi);
    }
    note_rup_hint_line_for(
        id, _imp->logger->emit(RUPProofRule{.needs = RUPNeeds::EncodingsOnly}, move(root_covering) >= 1_i, ProofLevel::TopAndCore));
}

auto NamesAndIDsTracker::define_invar_with_covering(SimpleOrProofOnlyIntegerVariableID id, Integer lo, Integer hi) -> void
{
    // The literal is defined over its own two cuts even when they lie outside the
    // definition bounds; the bound-axiom units falsify the out-of-bounds part by
    // unit propagation. The partition only spans the definition range, so the
    // covering is over the cells of the in-bounds intersection.
    auto [lb, ub] = _imp->integer_variable_definition_bounds.at(id);
    auto span_lo = max(lo, lb), span_hi = min(hi, ub);

    if (span_lo > span_hi || _imp->assertion_level > AssertionLevel::Links) {
        // Entirely outside: the reification plus the bound axioms already falsify
        // it, so there is nothing to cover;
        // ...OR we are at a higher assertion level that doesn't need covering apparatus in the first place.
        define_plain_invar(id, lo, hi);
        return;
    }

    if (! _imp->interval_partitions.contains(id)) {
        init_interval_partition(id, span_lo, span_hi);
    }
    else {
        ensure_partition_cut(id, span_lo);
        ensure_partition_cut(id, span_hi + 1_i);
    }

    // If the request is exactly one cell, the partition maintenance above defined it --
    // unless we re-entered from inside that maintenance, which publishes a boundary
    // before defining the two halves that boundary creates, so for that window the
    // partition claims a cell that does not exist yet. Define it here in that case;
    // ensure_partition_cut's own define_cell is idempotent and will not redo it.
    const auto & boundaries = _imp->interval_partitions.at(id);
    if (lo == span_lo && hi == span_hi && *next(boundaries.find(span_lo)) == span_hi + 1_i) {
        define_plain_invar(id, lo, hi);
        return;
    }

    // Otherwise define it, with a covering over the in-bounds cells it spans, so
    // that falsifying those pieces falsifies it by unit propagation.
    define_plain_invar(id, lo, hi);
    WPBSum covering;
    visit([&](const auto & id) { covering += 1_i * not_in_range(id, lo, hi); }, id);
    for (auto it = boundaries.find(span_lo); *it != span_hi + 1_i; ++it)
        append_cell_literal_to(covering, id, *it, *next(it) - 1_i);
    note_rup_hint_line_for(id, _imp->logger->emit(RUPProofRule{.needs = RUPNeeds::EncodingsOnly}, move(covering) >= 1_i, ProofLevel::TopAndCore));
}

auto NamesAndIDsTracker::mirror_invar_across_view_link(SimpleOrProofOnlyIntegerVariableID id, Integer lo, Integer hi) -> void
{
    if (_imp->assertion_level > AssertionLevel::Links)
        return;

    // The interval-level analogue of the eq- and ge-atom links: `[V in a..b]` and
    // `[X in a'..b']` are separate literals over separate bit-vectors, joined by two
    // rup lines. Emitted once per view-side interval, from whichever side asked
    // first; the other side's mirroring finds the pair already recorded.
    //
    // Both directions are load-bearing and neither is free.
    //
    //   ~[V in a..b] OR [X in a'..b']. UP: the forward reification of the V literal
    //   gives V's two cuts, the ge-links carry each cut to X (for a negated view the
    //   two cuts swap roles, which is exactly what the endpoint swap in
    //   interval_on_underlying accounts for), and the reverse reification of the X
    //   literal then fires.
    //
    //   ~[X in a'..b'] OR [V in a..b], symmetrically. This is the direction that is
    //   *not* derivable from the existing families, contrary to the analysis in
    //   issue #882: a negated range literal is a unit on neither of its cuts (the
    //   reverse reification leaves only a binary clause), so all it can do is descend
    //   its own variable's containment edges, bottoming out at cells that are
    //   themselves unlinked range literals unless they are width 1. Descending to
    //   width 1 is the per-value shattering the interval vocabulary exists to avoid.
    //   The shape that needs it is routine rather than exotic: search branches on
    //   real variables only (reject_random_interval requires a SimpleIntegerVariableID),
    //   while generic_reason states hole runs over the *operand*, which under a wrap
    //   is the view -- so a range decision on X has to reach a reason literal on V.
    auto link = [&](const ProofOnlySimpleIntegerVariableID & v_id, Integer a, Integer b, const SimpleIntegerVariableID & x, Integer p, Integer q) {
        // Recording the pair up front is what stops the recursion: the two need_invar
        // calls below come straight back here, and stop on this test.
        if (! _imp->invar_links_emitted.emplace(v_id, pair{a, b}).second)
            return;
        static_cast<void>(need_invar(v_id, a, b));
        static_cast<void>(need_invar(x, p, q));

        auto assert_or_rup = _imp->logger->get_assertion_level() == AssertionLevel::Links ? ProofRule(AssertProofRule{})
                                                                                          : ProofRule(RUPProofRule{.needs = RUPNeeds::EncodingsOnly});
        auto v_cond = in_range(v_id, a, b);
        auto x_cond = in_range(x, p, q);
        note_rup_hint_line_for(v_id, _imp->logger->emit(assert_or_rup, WPBSum{} + 1_i * ! v_cond + 1_i * x_cond >= 1_i, ProofLevel::TopAndCore));
        note_rup_hint_line_for(v_id, _imp->logger->emit(assert_or_rup, WPBSum{} + 1_i * ! x_cond + 1_i * v_cond >= 1_i, ProofLevel::TopAndCore));
    };

    // Called for every range literal at the point it is *named*: from need_invar,
    // outside its "already defined" guard, and again from xliteral_for_ensuring
    // whenever a range condition that already has a proof name reaches a proof line.
    // Naming is the right trigger and requesting is not, because the partition
    // machinery defines cells directly through define_plain_invar, so a cell is never
    // "requested" and both need_proof_name and xliteral_for_ensuring short-circuit on
    // it. A decision, reason or conclusion that happens to name one of those cells
    // would then get no link at all -- a silent unit-propagation dead end, and what a
    // mixed view wrap on equals hit with `[view in 11..12]` and `[x in 1..2]` both
    // defined and nothing joining them.
    //
    // Literals that are never named cost nothing here and need nothing: a fact only
    // ever enters a variable's literal family through a named literal or a bound, and
    // both of those cross.
    //
    // The two phases do not interleave: need_view can only register a view while the
    // model is being written, and need_invar only works once the logger has taken
    // over, so every view of a variable exists before any of its range literals do.
    if (auto pid_ptr = std::get_if<ProofOnlySimpleIntegerVariableID>(&id)) {
        auto view_it = _imp->view_proof_only_to_view.find(*pid_ptr);
        if (view_it != _imp->view_proof_only_to_view.end()) {
            const auto & view = view_it->second;
            auto [x_lo, x_hi] = interval_on_underlying(view, lo, hi);
            link(*pid_ptr, lo, hi, view.actual_variable, x_lo, x_hi);
        }
    }
    else if (auto sid_ptr = std::get_if<SimpleIntegerVariableID>(&id)) {
        if (auto it = _imp->views_of_variable.find(*sid_ptr); it != _imp->views_of_variable.end()) {
            auto views_copy = it->second;
            for (const auto & view_pid : views_copy) {
                const auto & view = _imp->view_proof_only_to_view.at(view_pid);
                auto [v_lo, v_hi] = interval_on_view(view, lo, hi);
                link(view_pid, v_lo, v_hi, *sid_ptr, lo, hi);
            }
        }
    }
}

auto NamesAndIDsTracker::need_invar(SimpleOrProofOnlyIntegerVariableID id, Integer lo, Integer hi) -> ProofLiteral
{
    if (lo > hi)
        return FalseLiteral{};

    if (lo == hi) {
        need_direct_encoding_for(id, lo);
        return visit([&](const auto & id) -> ProofLiteral { return id == lo; }, id);
    }

    auto as_literal = [&]() { return visit([&](const auto & id) -> ProofLiteral { return in_range(id, lo, hi); }, id); };

    if (! _imp->invars_that_exist[id].contains(pair{lo, hi})) {
        if (! _imp->logger)
            throw UnimplementedException{"range literals during model writing are not yet supported"};
        if (! has_bit_representation(id))
            throw ProofError{"range literal requested for a variable without a bits encoding"};

        define_invar_with_covering(id, lo, hi);
    }

    // Deliberately outside the definition guard: a literal can already exist without
    // being linked. The partition machinery defines cells nobody asked for, straight
    // through define_plain_invar, so the first time anything *names* one of those
    // cells is the first opportunity to link it -- and that name may arrive on either
    // side. Returning early here is what made an equals backtrack clause fail under a
    // mixed view wrap with `[view in 11..12]` and `[x in 1..2]` both present and
    // nothing joining them.
    mirror_invar_across_view_link(id, lo, hi);
    return as_literal();
}

auto NamesAndIDsTracker::has_bit_representation(const SimpleOrProofOnlyIntegerVariableID & id) const -> bool
{
    return _imp->integer_variable_bits_to_size_and_proof_vars.contains(id);
}

auto NamesAndIDsTracker::can_represent_range_literal_for(const IntegerVariableID & var) const -> bool
{
    return overloaded{
        [&](const SimpleIntegerVariableID & v) { return has_bit_representation(v); },                 //
        [&](const ViewOfIntegerVariableID & v) { return has_bit_representation(v.actual_variable); }, //
        [&](const ConstantIntegerVariableID &) { return true; }                                       //
    }
        .visit(var);
}

auto NamesAndIDsTracker::view_bounds(const ViewOfIntegerVariableID & view) const -> pair<Integer, Integer>
{
    auto bounds_it = _imp->integer_variable_definition_bounds.find(view.actual_variable);
    if (bounds_it == _imp->integer_variable_definition_bounds.end())
        throw ProofError{"view_bounds: underlying variable's bounds are not registered"};
    auto [x_lo, x_hi] = bounds_it->second;
    return view.negate_first ? pair{-x_hi + view.then_add, -x_lo + view.then_add} : pair{x_lo + view.then_add, x_hi + view.then_add};
}

auto NamesAndIDsTracker::derive_view_bound_lines(
    const ViewOfIntegerVariableID & view, const ProofOnlySimpleIntegerVariableID & v_id, ProofLine link_le, ProofLine link_ge) -> void
{
    // Bnd(W) for a proper view variable W = s.X + c, from the view link and the
    // underlying's own bound rows. With s = +1 the link's halves are
    //
    //     viewge :  BinEnc(W) - BinEnc(X) >=  c,
    //     viewle : -BinEnc(W) + BinEnc(X) >= -c,
    //
    // so viewge + Bnd(X).lower is BinEnc(W) >= l_X + c = l_W, and viewle +
    // Bnd(X).upper is -BinEnc(W) >= -(u_X + c) = -u_W. Every BinEnc(X) term
    // cancels exactly, both rows carrying X's own bit coefficients with opposite
    // signs, so no saturation is wanted and the results are Bnd(W) on the nose.
    // With s = -1 the view's bounds come from the underlying's the other way
    // round (l_W = c - u_X), and so do the rows the two pols want.
    //
    // No bound rows means the underlying is itself a free bit-sum, registered
    // rather than set up --- by register_state_variable_bits_in_proof, or
    // cake-named. It cannot mean the underlying has not been encoded yet, because
    // need_view's view_bounds call above has already thrown for a variable with no
    // tracked bounds, and every path that tracks bounds encodes as it goes. Such a
    // variable's own bounds are not a model consequence, so the view's are not
    // either, and it comes under the same rule the underlying is already under: no
    // bound lines and no boundary pins. (A DirectOnly underlying cannot reach here
    // at all --- need_view's link constraint is written over BinEnc(X), and
    // each_bit has thrown by now for a variable without one.) Nothing in the tree
    // takes a view of such a variable today.
    auto x_rows = bound_rows(view.actual_variable);
    if (! x_rows) {
        note_bounds_not_trivially_derivable(v_id);
        return;
    }
    auto [x_lower_row, x_upper_row] = *x_rows;

    auto lower = make_shared<PolBuilder>();
    lower->add(link_ge).add(view.negate_first ? x_upper_row : x_lower_row);
    auto upper = make_shared<PolBuilder>();
    upper->add(link_le).add(view.negate_first ? x_lower_row : x_upper_row);

    // Queued before anything creates an atom of W --- need_view's backfill is the
    // first thing that can, and it runs after this returns --- because a boundary
    // pin on W is a RUP line that propagates from exactly these two lines. That is
    // the whole reason W is not simply note_bounds_not_trivially_derivable.
    emit_proof_line_now_or_at_start([this, v_id, lower, upper](ProofLogger * const logger) {
        auto lower_line = lower->emit(*logger, ProofLevel::TopAndCore);
        auto upper_line = upper->emit(*logger, ProofLevel::TopAndCore);
        // As for a proof-only variable's OPB rows, tracked by line number: a view
        // variable is never in a cake chain, so there is no label to match.
        track_bound_rows(v_id, lower_line, upper_line);
    });
}

auto NamesAndIDsTracker::need_view(const ViewOfIntegerVariableID & view) -> ProofOnlySimpleIntegerVariableID
{
    if (auto it = _imp->view_proof_only_vars.find(view); it != _imp->view_proof_only_vars.end())
        return it->second;

    if (! _imp->model)
        throw UnimplementedException{"need_view: view introduction during proof-logging phase is not yet supported"};

    auto [v_lo, v_hi] = view_bounds(view);

    string name = "view_of_" + name_of(view.actual_variable);
    if (view.negate_first)
        name = "neg_" + name;
    if (view.then_add != 0_i)
        name += "_plus_" + to_string(view.then_add.raw_value);

    // In the PB files a view is named after the term it stands for, `w[X][c]` for
    // X + c and `w[-X][c]` for -X + c, whatever the offset: never after the order
    // in which proof-only variables happened to be created, which cake_pb_cp
    // cannot know. Views are registered once each, so this is unique. ('+' is
    // not legal in a VeriPB name, hence the sign on X.)
    string pb_base = format("w[{}{}][{}]", view.negate_first ? "-" : "", name_of(view.actual_variable), view.then_add.to_string());

    // Bnd(W) is not written to the OPB: it is a consequence of two rows that are
    // (the view link below and the underlying's own bound rows), so as a model
    // axiom it would be an OPB row cake_pb_cp has no reason to reproduce --- the
    // objection create_proof_only_integer_variable_in_proof's comment already
    // makes for a bit-sum introduced inside the proof. Derived by pol at the top
    // of the proof instead, below.
    auto v_id = _imp->model->create_proof_only_integer_variable_in_proof(v_lo, v_hi, name, ProofModel::InProofBounds::BeforeTheFirstAtom, pb_base);

    Integer s_coeff = view.negate_first ? -1_i : 1_i;

    // Views must be defined properly in the model, by a link pair labelled after
    // the view, @w[X][c][le] and @w[X][c][ge], and referenced by label rather
    // than line number.
    auto [link_le, link_ge] = _imp->model->add_labelled_constraint(
        pb_base + "[le]", pb_base + "[ge]", WPBSum{} + 1_i * v_id + (-s_coeff) * view.actual_variable == view.then_add);

    _imp->view_proof_only_vars.emplace(view, v_id);
    _imp->view_proof_only_to_view.emplace(v_id, view);
    _imp->view_link_ids.emplace(v_id, pair{link_le, link_ge});
    note_rup_hint_line_for(v_id, link_le);
    note_rup_hint_line_for(v_id, link_ge);
    _imp->views_of_variable[view.actual_variable].push_back(v_id);

    derive_view_bound_lines(view, v_id, link_le, link_ge);

    if (_imp->assertion_level > AssertionLevel::Links) // No further linking needed at higher assertion levels.
        return v_id;

    // Backfill: if X atoms already exist when this view is registered,
    // trigger the matching V atoms now so the V<->X link is emitted for
    // them. (Atoms introduced later go via the X-side hook in need_gevar /
    // need_direct_encoding_for.) Copy the X-side maps before iterating
    // because the V-side need_* calls add entries to other maps and may
    // recurse back through need_gevar(X, ...), which is a no-op for
    // already-existing atoms but would invalidate iterators if it weren't.
    SimpleOrProofOnlyIntegerVariableID x_key{view.actual_variable};
    if (auto it = _imp->gevar_values.find(x_key); it != _imp->gevar_values.end()) {
        auto x_atoms = it->second;
        for (const auto & k : x_atoms) {
            Integer v_value = view.negate_first ? view.then_add - k + 1_i : k + view.then_add;
            need_gevar(v_id, v_value);
        }
    }
    if (const auto * atoms = _imp->find_atoms(x_key); atoms && ! atoms->eq_defs.empty()) {
        // Ascending, so the backfilled V atoms are emitted in the same
        // order the ordered map this replaces produced.
        vector<long long> x_atom_values;
        x_atom_values.reserve(atoms->eq_defs.size());
        for (const auto & [k, _] : atoms->eq_defs)
            x_atom_values.push_back(k);
        sort(x_atom_values);
        for (const auto & k : x_atom_values) {
            Integer v_value = view.negate_first ? view.then_add - Integer{k} : Integer{k} + view.then_add;
            need_direct_encoding_for(v_id, v_value);
        }
    }

    return v_id;
}

auto NamesAndIDsTracker::find_view(const ViewOfIntegerVariableID & view) const -> optional<ProofOnlySimpleIntegerVariableID>
{
    if (auto it = _imp->view_proof_only_vars.find(view); it != _imp->view_proof_only_vars.end())
        return it->second;
    return std::nullopt;
}

auto NamesAndIDsTracker::register_deviewed_line(const ProofLine & v_form_line, const ProofLine & deviewed_line) -> void
{
    _imp->deviewed_line_by_v_form.emplace(v_form_line, deviewed_line);
}

auto NamesAndIDsTracker::deviewed_line_for(const ProofLine & line) const -> ProofLine
{
    if (auto it = _imp->deviewed_line_by_v_form.find(line); it != _imp->deviewed_line_by_v_form.end())
        return it->second;
    return line;
}

auto NamesAndIDsTracker::view_link_lines_for(const ProofOnlySimpleIntegerVariableID & view_proof_id) const -> pair<ProofLine, ProofLine>
{
    auto it = _imp->view_link_ids.find(view_proof_id);
    if (it == _imp->view_link_ids.end())
        throw ProofError{"view_link_lines_for: no link recorded for this proof-only var"};
    return it->second;
}

auto NamesAndIDsTracker::derive_deviewed_form_for(const ProofLine & v_form_line, const SumOf<Weighted<PseudoBooleanTerm>> & lhs, bool le_half) -> void
{
    // Walk the lhs terms and collect, for each view appearance, the
    // (opb_form_coefficient, view_proof_id) pair. opb_form_coefficient is
    // the WPBSum coefficient with sign flipped if le_half is true (since
    // emit_inequality_to negates the LE half on emission to land in
    // PB >= normal form).
    struct ViewContribution
    {
        ProofOnlySimpleIntegerVariableID view_proof_id;
        Integer opb_form_coefficient;
    };
    vector<ViewContribution> view_contributions;

    for (const auto & [w, v] : lhs.terms) {
        if (0_i == w)
            continue;
        if (auto var = std::get_if<IntegerVariableID>(&v)) {
            // Path 1: propagator-passed `IntegerVariableID` holding a view.
            if (auto view = std::get_if<ViewOfIntegerVariableID>(var)) {
                if (auto v_proof_id = find_view(*view)) {
                    Integer opb_coeff = le_half ? -w : w;
                    view_contributions.push_back({*v_proof_id, opb_coeff});
                }
            }
        }
        else if (auto proof_only = std::get_if<ProofOnlySimpleIntegerVariableID>(&v)) {
            // Path 2: framework-emitted constraint over a view's proof-only
            // var (e.g. Def(v>=k) in `need_gevar`). Treat the proof-only var
            // term the same way as a view-bearing term so propagators that
            // reference Def lines via `need_pol_item_defining_literal` get a
            // deview-form that puts the Def in X-form.
            if (_imp->view_proof_only_to_view.contains(*proof_only)) {
                Integer opb_coeff = le_half ? -w : w;
                view_contributions.push_back({*proof_only, opb_coeff});
            }
        }
    }

    if (view_contributions.empty())
        return;

    if (_imp->assertion_level > AssertionLevel::Links)
        return;
    // Build the pol expression. For each view contribution:
    //   opb_form_coefficient > 0 (positive V in OPB):  add `|coeff| * link_le`.
    //   opb_form_coefficient < 0 (negative V in OPB):  add `|coeff| * link_ge`.
    // Reasoning: link_le contributes `-BinEnc(V) + ...` so it cancels
    // positive V; link_ge contributes `+BinEnc(V) + ...` so it cancels
    // negative V.
    //
    // This is a plain PolBuilder, NOT a deview-mode one: it pushes the raw
    // V-form `v_form_line` and link lines. A deview-mode builder would call
    // back into `deviewed_line_for(v_form_line)` while we are mid-way through
    // deriving that very line, so plain mode is both correct and avoids that
    // self-reference.
    //
    // We deliberately do NOT saturate. Downstream consumers (PolBuilder in
    // deview mode) use this line as the starting constraint in their own
    // pol + divide chains. Saturating here would clip bit-level coefficients
    // on wide-range variables (those encoded with a sign bit + magnitude bits),
    // which then leaks an uncancelled residual into the consumer's pol when
    // it adds a reif on the same variable. The unsaturated form has the full
    // bit-level coefficient mass needed for clean cancellation.
    // Shared PolBuilder (not a rendered string) so the line refs emit as
    // relative indices -- see make_pol_chain_line above for why.
    auto pol = make_shared<PolBuilder>();
    pol->add(v_form_line);
    for (const auto & vc : view_contributions) {
        auto [link_le, link_ge] = view_link_lines_for(vc.view_proof_id);
        Integer mult = vc.opb_form_coefficient > 0_i ? vc.opb_form_coefficient : -vc.opb_form_coefficient;
        const ProofLine & link_to_use = vc.opb_form_coefficient > 0_i ? link_le : link_ge;
        pol->add(link_to_use, mult);
    }

    emit_proof_line_now_or_at_start([this, v_form_line, pol](ProofLogger * const logger) {
        auto deview_line = pol->emit(*logger, ProofLevel::TopAndCore);
        register_deviewed_line(v_form_line, deview_line);
        // This is as much a part of the constraint as the row it is from.
        if (_imp->reasoning_for_constraint)
            note_rup_hint_line_for(*_imp->reasoning_for_constraint, deview_line);
    });
}

auto NamesAndIDsTracker::track_bounds(const SimpleOrProofOnlyIntegerVariableID & id, Integer lower, Integer upper) -> void
{
    if (_imp->integer_variable_definition_bounds.emplace(id, pair{lower, upper}).second)
        _imp->atoms_for(id).declared_bounds = pair{lower, upper};
}

auto NamesAndIDsTracker::tracked_bounds(const SimpleOrProofOnlyIntegerVariableID & id) const -> pair<Integer, Integer>
{
    return _imp->integer_variable_definition_bounds.at(id);
}

auto NamesAndIDsTracker::declared_bounds(const IntegerVariableID & id) const -> pair<Integer, Integer>
{
    return overloaded{//
        [&](const SimpleIntegerVariableID & v) -> pair<Integer, Integer> { return tracked_bounds(v); },
        [&](const ViewOfIntegerVariableID & v) -> pair<Integer, Integer> {
            auto [lower, upper] = tracked_bounds(v.actual_variable);
            if (v.negate_first)
                return pair{-upper + v.then_add, -lower + v.then_add};
            return pair{lower + v.then_add, upper + v.then_add};
        },
        [&](const ConstantIntegerVariableID & v) -> pair<Integer, Integer> { return pair{v.const_value, v.const_value}; }}
        .visit(id);
}

auto NamesAndIDsTracker::track_bound_rows(const SimpleOrProofOnlyIntegerVariableID & id, ProofLine lower_row, ProofLine upper_row) -> void
{
    _imp->integer_variable_bound_rows.emplace(id, pair{lower_row, upper_row});
    note_rup_hint_line_for(id, lower_row);
    note_rup_hint_line_for(id, upper_row);
}

auto NamesAndIDsTracker::bound_rows(const SimpleOrProofOnlyIntegerVariableID & id) const -> optional<pair<ProofLine, ProofLine>>
{
    auto it = _imp->integer_variable_bound_rows.find(id);
    if (it == _imp->integer_variable_bound_rows.end())
        return nullopt;
    return it->second;
}

auto NamesAndIDsTracker::note_bounds_not_trivially_derivable(const SimpleOrProofOnlyIntegerVariableID & id) -> void
{
    _imp->bounds_not_trivially_derivable.insert(id);
}

auto NamesAndIDsTracker::claim_constraint_row_labels(const vector<string> & labels) -> void
{
    // A label exists so that a proof step can cite this row, so no two rows in
    // the c[id][role] namespace may carry the same one: with both spelled
    // @c[id][role], a reference to either is ambiguous, and opbdiff
    // --match-labels pairs the two encoders' rows by label. A duplicate is
    // always a bug in the emitting define_proof_model -- a role that does not
    // name everything the surrounding loops vary over (#604: ValuePrecede keyed
    // its ub/ex roles by position but not by chain value, inside a loop over
    // values) -- so it is a hard error rather than a first-wins or last-wins
    // pick.
    //
    // Only the ConstraintID-taking overloads claim, which is what confines this
    // to c[id][role]. The variable-encoding namespaces -- @i[name][...] for a
    // real variable, @po[index] for a proof-only one -- are deliberately left
    // out: a variable's encoding rows can be deleted and re-emitted to keep the
    // proof database small, so a repeat there is by design rather than a naming
    // bug. Their uniqueness is the namer's business, not this check's.
    //
    // The whole pack is claimed before any of it is emitted, so that the
    // equality overload's two halves are all-or-nothing: a rejected pair must
    // not leave its LE row behind in the OPB. Claiming them together is also
    // what catches a caller passing the same role for both halves.
    for (const auto & label : labels)
        if (! _imp->emitted_constraint_row_labels.insert(label).second)
            throw ProofError{"two OPB rows emitted under the same label '@" + label +
                "': a role must name everything that varies, so that each row can be cited unambiguously"};
}

auto NamesAndIDsTracker::constraint_row_label(const ConstraintID & id, const string & role) const -> optional<ProofLineLabel>
{
    // Built the same way ProofModel::emit_constraint_label builds it, because it
    // has to be the same string: that is what makes this a pure function of
    // (id, role) rather than a lookup into per-solve state.
    auto label = "c[" + as_string(id) + "]" + (role.empty() ? "" : "[" + role + "]");
    if (! _imp->emitted_constraint_row_labels.contains(label))
        return nullopt;
    return ProofLineLabel{label};
}

auto NamesAndIDsTracker::find_proof_flag(const ConstraintID & id, const ProofFlagKey & key) const -> optional<ProofFlag>
{
    // Built by the same helper the matching create_proof_flag overload builds
    // with, because it has to be the same string: that is what makes this a pure
    // function of (id, numbers, annotation, family) rather than a lookup into
    // per-solve state. The family is what says which of the two that overload
    // was --- the numbers alone do not, since v[id][1] and x[id][1] are
    // different flags.
    auto name = flag_name_for_key(id, key);
    auto found = _imp->constraint_keyed_flags.find(name);
    if (found != _imp->constraint_keyed_flags.end())
        return found->second;

    // Not named yet: name it now, if the constraint said the key is one of
    // its family's. The name is the one it would have been given up front, so
    // a citer cannot tell the difference, and nothing but the flag's index
    // --- and so the numbering of anonymous flags created after it --- depends
    // on when it was asked for. That is why this stays const: it fills a
    // cache whose contents are fixed by the key, and the tracker is never
    // itself a const object.
    if (_imp->flag_families.empty())
        return nullopt;
    auto family = _imp->flag_families.find(as_string(id));
    if (family == _imp->flag_families.end() || ! family->second(key))
        return nullopt;
    return const_cast<NamesAndIDsTracker &>(*this).make_proof_flag_named(name, id);
}

auto NamesAndIDsTracker::publish_flag_family(const ConstraintID & id, function<auto(const ProofFlagKey &)->bool> in_family) -> void
{
    if (! _imp->flag_families.emplace(as_string(id), std::move(in_family)).second)
        throw ProofError{"constraint published a flag family twice"};
}

namespace
{
    [[nodiscard]] auto derived_line_key(const ConstraintID & id, const string & role) -> string
    {
        return as_string(id) + "[" + role + "]";
    }
}

auto NamesAndIDsTracker::publish_derived_line_family(
    const ConstraintID & id, const string & family, function<auto(ProofLogger &, Integer)->optional<ProofLine>> deriver) -> void
{
    if (! _imp->derived_line_families.emplace(derived_line_key(id, family), std::move(deriver)).second)
        throw ProofError{"two derivers published for the line family '" + derived_line_key(id, family) +
            "': a family name must say which family it is, so that a member can be derived unambiguously"};
}

auto NamesAndIDsTracker::find_or_derive_line_in_family(const ConstraintID & id, const string & family, Integer index, ProofLogger & logger)
    -> optional<ProofLine>
{
    auto member = derived_line_key(id, family) + "[" + to_string(index.raw_value) + "]";
    if (auto already = _imp->derived_family_lines.find(member); already != _imp->derived_family_lines.end())
        return already->second;

    auto deriver = _imp->derived_line_families.find(derived_line_key(id, family));
    if (deriver == _imp->derived_line_families.end())
        return nullopt;

    ProofLogger::ReasoningForConstraint reasoning{&logger, &id};
    auto derived = deriver->second(logger, index);
    if (! derived)
        return nullopt;

    // Memoised only on success: a deriver that declined once may well be asked
    // again for a different reason, and caching the decline would turn "not
    // this time" into "never".
    _imp->derived_family_lines.emplace(member, *derived);
    return derived;
}

auto NamesAndIDsTracker::publish_flag_definer(const ConstraintID & id, function<auto(ProofLogger &, const ProofFlagKey &)->void> definer) -> void
{
    if (! _imp->flag_definers.emplace(as_string(id), std::move(definer)).second)
        throw ProofError{"constraint published a flag definer twice"};
    _imp->any_flag_definers = true;
}

auto NamesAndIDsTracker::ensure_flag_defined(const ConstraintID & id, const ProofFlagKey & key, ProofLogger & logger) -> void
{
    if (! _imp->any_flag_definers)
        return;
    auto definer = _imp->flag_definers.find(as_string(id));
    if (definer == _imp->flag_definers.end())
        return;

    // Keyed on the same string the flag's own name is built from, so a second
    // ask --- from this constraint or from anyone citing it --- is free, and so
    // that asking about x[id][k] does not count as having asked about v[id][k].
    auto memo = flag_name_for_key(id, key);
    if (! _imp->defined_flag_keys.emplace(memo).second)
        return;
    ProofLogger::ReasoningForConstraint reasoning{&logger, &id};
    definer->second(logger, key);
}

auto NamesAndIDsTracker::constraint_row(const ConstraintID & id, const string & role) const -> optional<ProofLine>
{
    if (auto label = constraint_row_label(id, role))
        return ProofLine{*label};
    return find_derived_line(id, role);
}

auto NamesAndIDsTracker::register_in_proof_reification(const ProofFlag & flag, ProofLine implies, ProofLine implied_by) -> void
{
    // Keyed on the flag's PB rendering, which is what a citer has in hand and
    // what the model-side labels are built from, so the two ways of defining a
    // flag are asked about identically.
    auto [_, inserted] = _imp->in_proof_reifications.emplace(pb_file_string_for(flag), pair{implies, implied_by});
    if (! inserted)
        throw ProofError{"flag " + pb_file_string_for(flag) + " had its reification emitted in the proof twice"};
    _imp->any_in_proof_reifications = true;
}

auto NamesAndIDsTracker::in_proof_reification(const ProofFlag & flag) const -> optional<pair<ProofLine, ProofLine>>
{
    if (! _imp->any_in_proof_reifications)
        return nullopt;
    auto found = _imp->in_proof_reifications.find(pb_file_string_for(flag));
    if (found == _imp->in_proof_reifications.end())
        return nullopt;
    return found->second;
}

auto NamesAndIDsTracker::publish_derived_line(const ConstraintID & id, const string & role, ProofLine line) -> void
{
    // Two lines under one role is the row-label defect (#613) in the namespace
    // next door: a citer asking for the role gets one of them and has no way of
    // knowing which, so the role does not name everything the emitting loop
    // varies over. A hard error, for the same reason it is one there.
    if (! _imp->published_derived_lines.emplace(derived_line_key(id, role), line).second)
        throw ProofError{"two proof lines published under the role '" + derived_line_key(id, role) +
            "': a role must name everything that varies, so that each line can be cited unambiguously"};
}

auto NamesAndIDsTracker::find_derived_line(const ConstraintID & id, const string & role) const -> optional<ProofLine>
{
    auto found = _imp->published_derived_lines.find(derived_line_key(id, role));
    if (found == _imp->published_derived_lines.end())
        return nullopt;
    return found->second;
}

auto NamesAndIDsTracker::create_proof_flag(const string & name) -> ProofFlag
{
    ProofFlag result{allocate_flag_index(), true};
    track_variable_name(result, name);
    auto flagvar = allocate_xliteral_meaning(result);
    _imp->flags.emplace(result, flagvar);
    _imp->flags.emplace(! result, ! flagvar);
    if (_imp->reasoning_for_constraint)
        note_flag_owner(result, *_imp->reasoning_for_constraint);
    return result;
}

auto NamesAndIDsTracker::create_proof_flag(const ConstraintID & id, const vector<long long> & indices, const optional<string> & annotation)
    -> ProofFlag
{
    // cake_pb_cp's Indices flag rendering: x[id][i1_i2..][annotation?]. The
    // numbers are array positions, in contrast to the domain values of the
    // v[...] overload.
    return make_proof_flag_named(bracketed_flag_name('x', id, indices, annotation), id);
}

auto NamesAndIDsTracker::create_proof_flag(const ConstraintID & id, const string & annotation) -> ProofFlag
{
    // Mirror cake_pb_cp's Flag rendering (cp_to_ilpScript.sml format_flag):
    // b[id][annotation] -- a scalar flag carrying only an annotation, no index
    // list. Used where the auxiliary is per-constraint rather than per-position,
    // e.g. not_equals' single `ne` selector b[id][ne]. See #354.
    return make_proof_flag_named("b[" + as_string(id) + "][" + annotation + "]", id);
}

auto NamesAndIDsTracker::create_proof_flag_values(const ConstraintID & id, const vector<long long> & values, const optional<string> & annotation)
    -> ProofFlag
{
    // cake_pb_cp's Values flag rendering: v[id][v1_v2..][annotation?]. The
    // numbers are domain values, in contrast to the array positions of the
    // x[...] overload; nvalue's per-value occurrence flag is
    // create_proof_flag_values(id, {v}) -> v[id][v]. See #354.
    return make_proof_flag_named(bracketed_flag_name('v', id, values, annotation), id);
}

auto NamesAndIDsTracker::create_proof_flag_for_constant(Integer k, const string & atom) -> ProofFlag
{
    // Mirror cake_pb_cp's constant-atom rendering (cp_encScript.sml format_var,
    // Ge/Eq over a constant): n[<k>][<atom>], the constant rendered with a
    // leading '-' when negative, exactly like the eq/ge literal values.
    return make_proof_flag_named("n[" + to_string(k.raw_value) + "][" + atom + "]");
}

auto NamesAndIDsTracker::make_proof_flag_named(const string & full_name, const optional<ConstraintID> & owner) -> ProofFlag
{
    // The supplied name is used verbatim as the PB-file variable name (rather
    // than wrapped in `f[index][...]`), so the same string is both the tracked
    // name and the PB-file rendering. See the header for why.
    ProofFlag result{allocate_flag_index(), true};
    track_variable_name(result, full_name);
    auto flagvar = allocate_flag_xliteral(result, full_name);
    _imp->flags.emplace(result, flagvar);
    _imp->flags.emplace(! result, ! flagvar);
    if (owner)
        note_flag_owner(result, *owner);
    // Indexed so that find_proof_flag can answer for it. A repeat is a
    // name collision in the PB file --- two flags rendering as one variable ---
    // so it is a bug in whichever namer produced it rather than something to
    // resolve here, but this is not the place to be strict about it: the
    // ambiguity that matters is a *lookup* that could name either, so record
    // the first and let a repeat poison the entry.
    auto [where, inserted] = _imp->constraint_keyed_flags.emplace(full_name, result);
    if (! inserted)
        where->second = nullopt; // poisoned: a lookup could name either, so it names neither
    return result;
}

auto NamesAndIDsTracker::store_xlit_names(const XLiteral & lit, string name) -> void
{
    // `name` renders the positive polarity; the negation is always `~name`.
    auto idx = static_cast<vector<string>::size_type>(lit.id) * 2;
    if (_imp->xlit_names.size() < idx + 2)
        _imp->xlit_names.resize(idx + 2);
    _imp->xlit_names[idx + 1] = "~" + name;
    _imp->xlit_names[idx] = move(name);
}

auto NamesAndIDsTracker::pb_file_string_for(const XLiteral & lit) const -> const string &
{
    auto idx = static_cast<vector<string>::size_type>(lit.id) * 2 + (lit.negated ? 1 : 0);
    if (idx >= _imp->xlit_names.size() || _imp->xlit_names[idx].empty())
        throw ProofError("missing name for xliteral " + to_string(lit.id) + " " + to_string(lit.negated));
    return _imp->xlit_names[idx];
}

auto NamesAndIDsTracker::pb_file_string_for(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond) const -> const string &
{
    return pb_file_string_for(xliteral_for(cond));
}

auto NamesAndIDsTracker::pb_file_string_for_ensuring(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond) -> const string &
{
    return pb_file_string_for(xliteral_for_ensuring(cond));
}

auto NamesAndIDsTracker::xliteral_for_ensuring(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond) -> XLiteral
{
    auto f = _imp->find_condition(cond);
    if (! f) {
        need_proof_name(cond);
        f = _imp->find_condition(cond);
        if (! f) {
            auto which = visit(overloaded{//
                                   [&](const SimpleIntegerVariableID & v) { return "i" + to_string(v.index); },
                                   [&](const ProofOnlySimpleIntegerVariableID & v) { return "p" + to_string(v.index); }},
                cond.var);
            throw ProofError{"still can't find literals for cond after introducing it: " + which + " op=" + to_string(static_cast<int>(cond.op)) +
                " [" + to_string(cond.value.raw_value) + "," + to_string(cond.upper_value.raw_value) + "]"};
        }
    }
    else if (VariableConditionOperator::InRange == cond.op || VariableConditionOperator::NotInRange == cond.op) {
        // Every range literal that reaches a proof line must be linked across its
        // variable's view boundary, and this is the one place they all pass through:
        // the partition machinery defines cells without going anywhere near
        // need_proof_name, so a line naming an existing cell is otherwise the first
        // and last chance to notice. Idempotent, and a set probe after the first time.
        mirror_invar_across_view_link(cond.var, cond.value, cond.upper_value);
    }
    return *f;
}

auto NamesAndIDsTracker::bit_assignment_string_for(const SimpleOrProofOnlyIntegerVariableID & var, const Integer & value) const -> string
{
    auto it = _imp->integer_variable_bits_to_size_and_proof_vars.find(var);
    if (it == _imp->integer_variable_bits_to_size_and_proof_vars.end())
        throw ProofError("missing bits");

    const auto & [negative_coeff, bits] = it->second;

    bool sign_bit_set = (negative_coeff != 0_i) && (value < 0_i);
    Integer remainder = sign_bit_set ? value - negative_coeff : value;

    string result;
    for (const auto & [coeff, lit] : bits) {
        bool bit_is_one = (coeff < 0_i) ? sign_bit_set : ((remainder / coeff) % 2_i == 1_i);
        if (! result.empty())
            result += " ";
        result += pb_file_string_for(bit_is_one ? lit : ! lit);
    }

    return result;
}

auto NamesAndIDsTracker::xliteral_for(const ProofFlag & flag) const -> const XLiteral
{
    auto f = _imp->flags.find(flag);
    if (f == _imp->flags.end())
        throw ProofError{"can't find literals for flag"};
    return f->second;
}

auto NamesAndIDsTracker::find_xliteral_for(const ProofFlag & flag) const -> optional<XLiteral>
{
    auto f = _imp->flags.find(flag);
    if (f == _imp->flags.end())
        return nullopt;
    return f->second;
}

auto NamesAndIDsTracker::xliteral_for(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond) const -> const XLiteral
{
    auto f = _imp->find_condition(cond);
    if (! f)
        throw ProofError{"can't find literals for cond"};
    return *f;
}

auto NamesAndIDsTracker::find_xliteral_for(const VariableConditionFrom<SimpleOrProofOnlyIntegerVariableID> & cond) const -> optional<XLiteral>
{
    // Same lookup as xliteral_for, which is the point: this is its non-throwing
    // twin, so it must see exactly the same atoms (recover_am1 uses it to spot a
    // complementary {~b0, b0} pair over a bit-aliased {0,1} variable, issue #557).
    return _imp->find_condition(cond);
}

auto NamesAndIDsTracker::pb_file_string_for(const ProofFlag & flag) const -> const string &
{
    return pb_file_string_for(xliteral_for(flag));
}

namespace
{
    auto write_vardata(fstream & stream, bool & first, const string & name, const nlohmann::json & json) -> void
    {
        if (! first)
            stream << ",\n";
        else
            first = false;

        nlohmann::json name_json = name;
        stream << name_json << ": " << json;
    }
}

auto NamesAndIDsTracker::allocate_xliteral_meaning(SimpleOrProofOnlyIntegerVariableID id, const EqualsOrGreaterEqual & op, Integer value) -> XLiteral
{
    auto result = XLiteral{++_imp->next_xliteral_nr, false};

    // Negative values render as `-N` (matching cake); '-' is legal in both
    // VeriPB variable names and @labels (VeriPB-dev #191).
    string value_name = value.to_string();

    store_xlit_names(result, format("{}[{}{}]", pb_base_of(id), (op == EqualsOrGreaterEqual::Equals ? "eq" : "ge"), value_name));

    if (_imp->variables_map_file) {
        try {
            nlohmann::json data;
            data["type"] = "condition";
            overloaded{
                [&](const SimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "intvar";
                    data["cpvarid"] = id.index;
                }, //
                [&](const ProofOnlySimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "proofintvar";
                    data["cpvarid"] = id.index;
                } //
            }
                .visit(id);

            data["name"] = name_of(id);
            data["operator"] = (op == EqualsOrGreaterEqual::Equals ? "=" : ">=");
            data["value"] = value.raw_value;

            write_vardata(*_imp->variables_map_file, _imp->first_varmap_entry, pb_file_string_for(result), data);
        }
        catch (const ios_base::failure &) {
            throw ProofError{"Error writing proof variables mapping file to '" + _imp->variables_map_file_name + "'"};
        }
    }

    return result;
}

auto NamesAndIDsTracker::allocate_xliteral_meaning(SimpleOrProofOnlyIntegerVariableID id, Integer lo, Integer hi) -> XLiteral
{
    auto result = XLiteral{++_imp->next_xliteral_nr, false};

    // Negative values render as `-N` (matching cake); '-' is legal in both
    // VeriPB variable names and @labels (VeriPB-dev #191).
    auto value_name = [](Integer v) { return v.to_string(); };

    store_xlit_names(result, format("{}[in{}_{}]", pb_base_of(id), value_name(lo), value_name(hi)));

    if (_imp->variables_map_file) {
        try {
            nlohmann::json data;
            data["type"] = "condition";
            overloaded{
                [&](const SimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "intvar";
                    data["cpvarid"] = id.index;
                }, //
                [&](const ProofOnlySimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "proofintvar";
                    data["cpvarid"] = id.index;
                } //
            }
                .visit(id);

            data["name"] = name_of(id);
            data["operator"] = "in";
            data["value"] = lo.raw_value;
            data["upper_value"] = hi.raw_value;

            write_vardata(*_imp->variables_map_file, _imp->first_varmap_entry, pb_file_string_for(result), data);
        }
        catch (const ios_base::failure &) {
            throw ProofError{"Error writing proof variables mapping file to '" + _imp->variables_map_file_name + "'"};
        }
    }

    return result;
}

auto NamesAndIDsTracker::allocate_flag_xliteral(ProofFlag flag, const string & name) -> XLiteral
{
    auto result = XLiteral{++_imp->next_xliteral_nr, false};

    store_xlit_names(result, name);

    if (_imp->variables_map_file) {
        try {
            nlohmann::json data;
            data["type"] = "proofflag";
            data["name"] = name_of(flag);

            write_vardata(*_imp->variables_map_file, _imp->first_varmap_entry, pb_file_string_for(result), data);
        }
        catch (const ios_base::failure &) {
            throw ProofError{"Error writing proof variables mapping file to '" + _imp->variables_map_file_name + "'"};
        }
    }

    return result;
}

auto NamesAndIDsTracker::allocate_xliteral_meaning(ProofFlag flag) -> XLiteral
{
    return allocate_flag_xliteral(flag, format("f[{}][{}]", flag.index, name_of(flag)));
}

auto NamesAndIDsTracker::allocate_xliteral_meaning_negative_bit_of(
    SimpleOrProofOnlyIntegerVariableID id, Integer power, const optional<string> & name_override) -> XLiteral
{
    auto result = XLiteral{++_imp->next_xliteral_nr, false};

    string name = name_override ? *name_override : format("{}[sign]", pb_base_of(id));
    store_xlit_names(result, name);

    if (_imp->variables_map_file) {
        try {
            nlohmann::json data;
            data["type"] = "intvarnegbit";
            overloaded{
                [&](const SimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "intvar";
                    data["cpvarid"] = id.index;
                }, //
                [&](const ProofOnlySimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "proofintvar";
                    data["cpvarid"] = id.index;
                } //
            }
                .visit(id);
            data["name"] = name_of(id);
            data["power"] = power.raw_value;

            write_vardata(*_imp->variables_map_file, _imp->first_varmap_entry, pb_file_string_for(result), data);
        }
        catch (const ios_base::failure &) {
            throw ProofError{"Error writing proof variables mapping file to '" + _imp->variables_map_file_name + "'"};
        }
    }

    return result;
}

auto NamesAndIDsTracker::allocate_xliteral_meaning_bit_of(
    SimpleOrProofOnlyIntegerVariableID id, Integer power, const optional<string> & name_override) -> XLiteral
{
    auto result = XLiteral{++_imp->next_xliteral_nr, false};

    // name_override lets a proof-only variable's bits be named in a caller-chosen
    // scheme (cake_pb_cp's value flags) rather than the default p[index_name][b];
    // the literal is still the variable's bit, only named.
    string name = name_override ? *name_override : format("{}[b{}]", pb_base_of(id), power);
    store_xlit_names(result, name);

    if (_imp->variables_map_file) {
        try {
            nlohmann::json data;
            data["type"] = "intvarbit";
            overloaded{
                [&](const SimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "intvar";
                    data["cpvarid"] = id.index;
                }, //
                [&](const ProofOnlySimpleIntegerVariableID & id) -> void {
                    data["cpvartype"] = "proofintvar";
                    data["cpvarid"] = id.index;
                } //
            }
                .visit(id);

            data["name"] = name_of(id);
            data["power"] = power.raw_value;

            write_vardata(*_imp->variables_map_file, _imp->first_varmap_entry, pb_file_string_for(result), data);
        }
        catch (const ios_base::failure &) {
            throw ProofError{"Error writing proof variables mapping file to '" + _imp->variables_map_file_name + "'"};
        }
    }

    return result;
}

auto NamesAndIDsTracker::track_variable_name(SimpleOrProofOnlyIntegerVariableID id, const string & name) -> void
{
    _imp->id_names.emplace(id, name);
}

auto NamesAndIDsTracker::track_variable_pb_base(SimpleOrProofOnlyIntegerVariableID id, const string & base) -> void
{
    _imp->pb_bases.emplace(id, base);
}

auto NamesAndIDsTracker::track_variable_name(ProofFlag id, const string & name) -> void
{
    _imp->flag_names.emplace(id, name);
}

auto NamesAndIDsTracker::name_of(SimpleOrProofOnlyIntegerVariableID id) const -> const string &
{
    return _imp->id_names.at(id);
}

auto NamesAndIDsTracker::name_of(ProofFlag id) const -> const string &
{
    return _imp->flag_names.at(id);
}

auto NamesAndIDsTracker::s_expr_name_of(IntegerVariableID id) const -> string
{
    return overloaded{
        [&](const ConstantIntegerVariableID & c) -> string { return c.const_value.to_string(); }, //
        [&](const SimpleIntegerVariableID & v) -> string { return name_of(v); },                  //
        [&](const ViewOfIntegerVariableID & vv) -> string {
            stringstream name;
            name << "(";
            name << (vv.negate_first ? "-" : "");
            name << name_of(vv.actual_variable) << " + " << vv.then_add << ")";
            return name.str();
        } //
    }
        .visit(id);
}

auto NamesAndIDsTracker::s_expr_name_of(Literal lit) const -> string
{
    return overloaded{
        [](const TrueLiteral &) -> string { return "1"; },                                                                //
        [](const FalseLiteral &) -> string { return "0"; },                                                               //
        [&](const VariableConditionFrom<SimpleIntegerVariableID> & cond) -> string { return s_expr_name_of(cond.var); },  //
        [](const VariableConditionFrom<ProofOnlySimpleIntegerVariableID> &) -> string { throw UnimplementedException{}; } //
    }
        .visit(simplify_literal(*this, lit));
}

auto NamesAndIDsTracker::s_expr_name_of(ReificationCondition cond) const -> string
{
    return overloaded{
        [](const reif::MustHold &) -> string { return ""; },    //
        [](const reif::MustNotHold &) -> string { return ""; }, //
        [&](const auto & reif) -> string {                      // This is safe, right?
            return "(" + s_expr_name_of(reif.cond.var) + " " + s_expr_name_of(reif.cond.op) + " " + reif.cond.value.to_string() + ")";
        } //
    }
        .visit(cond);

    return "COND";
}

auto NamesAndIDsTracker::s_expr_name_of(VariableConditionOperator op) const -> string
{
    switch (op) {
        using enum VariableConditionOperator;
        // cake_pb_cp's reification-condition operators are symbols, not words.
    case Equal: return "=";
    case NotEqual: return "!=";
    case GreaterEqual: return ">=";
    case Less: return "<";
    case InRange:
    case NotInRange:
        // cake_pb_cp has no range-condition spelling yet, and range conditions
        // cannot appear in reified constraints (model-phase need_invar throws)
        throw UnimplementedException{};
    }

    throw NonExhaustiveSwitch{};
}

auto NamesAndIDsTracker::s_expr_render_of(const Objective & objective) const -> string
{
    return "(" + string{objective.direction == ObjectiveDirection::Minimise ? "minimize" : "maximize"} + " " + s_expr_name_of(objective.variable) +
        ")";
}

auto NamesAndIDsTracker::s_expr_term_of(IntegerVariableID id) const -> SExpr
{
    // A variable / literal name is always a single, non-empty s-expression term
    // (a bare atom like `_1`, or a list like a view `(-_1 + 17)`), so parsing it
    // can't fail or be empty.
    return parse_s_expr(s_expr_name_of(id));
}

auto NamesAndIDsTracker::s_expr_term_of(Literal lit) const -> SExpr
{
    // As for the variable overload: s_expr_name_of(Literal) is always a single,
    // non-empty term (a bare atom for a condition/True/False, or a view list).
    return parse_s_expr(s_expr_name_of(lit));
}

auto NamesAndIDsTracker::s_expr_term_of(ReificationCondition cond) const -> optional<SExpr>
{
    // s_expr_name_of(ReificationCondition) returns "" for the unconditional
    // cases (MustHold / MustNotHold); surface that as nullopt so callers don't
    // have to know about the empty-string sentinel.
    auto name = s_expr_name_of(cond);
    if (name.empty())
        return nullopt;
    return parse_s_expr(name);
}

auto NamesAndIDsTracker::reification_shape(const WPBSumLE & ineq, const HalfReifyOnConjunctionOf & half_reif) -> ReificationShape
{
    // so what happens if there's a false literal in the left hand term? conceptually,
    // this means the constraint will always hold, but it's probably useful to have
    // something that syntactically contains all the right variables. So the row
    // keeps every term, and is made trivially true (see the end of this function).
    bool contains_false_literal = any_of(half_reif.begin(), half_reif.end(), [&](const auto & flag) {
        return overloaded{
            [&](const ProofFlag &) { return false; }, //
            [&](const ProofLiteral & pl) {
                return overloaded{
                    [&](Literal lit) { return is_literally_false(lit); },  //
                    [&](const ProofVariableCondition &) { return false; }, //
                }
                    .visit(pl);
            },                                              //
            [&](const ProofBitVariable &) { return false; } //
        }
            .visit(flag);
    });

    // work out how big the reification constant needs to be, by adding together
    // positive terms in the inequality and negating.
    //
    // This is where a domain too wide for the proof model bites: the sum ranges
    // over every term, so a row relating two wide variables needs room for both,
    // and the constant is negated again when the row is rendered. Integer's own
    // arithmetic catches the overflow, but reports it as a bare arithmetic
    // failure from deep inside model writing, with the OPB already half written
    // and nothing naming the variable at fault. Restate it as something a caller
    // can act on. Problem refuses such domains up front
    // (Integer::max_bounded_value()), but an auxiliary variable may reach a
    // quarter of the machine range (Integer::max_auxiliary_value()), so this
    // can be reached by an auxiliary as well as by a wide bound built some
    // other way (issue #852).
    Integer max_contribution_from_positive_terms = 0_i;

    try {
        for (auto & [w, v] : ineq.lhs.terms) {
            overloaded{
                [&, w = w](const ProofLiteral &) { max_contribution_from_positive_terms += max(0_i, w); }, //
                [&, w = w](const ProofFlag &) { max_contribution_from_positive_terms += max(0_i, w); },    //
                [&, w = w](const IntegerVariableID & var) {
                    overloaded{
                        [&](const SimpleIntegerVariableID & var) {
                            for (const auto & [bit_value, bit_lit] : each_bit(var))
                                max_contribution_from_positive_terms += max(0_i, w * bit_value);
                        }, //
                        [&](const ViewOfIntegerVariableID & view) {
                            // A registered view is *emitted* over its own proof-only
                            // bit-vector (BinEnc(V) directly encodes the view value),
                            // so the reification constant must be sized from those
                            // bits too. Sizing it from the underlying variable's bits
                            // + then_add (the X representation) instead gives a span
                            // matching the view's value range but smaller than its
                            // bit-vector's, leaving the reified line valid only modulo
                            // V's domain bound -- which RUP can't fold in.
                            if (auto v_proof_id = find_view(view)) {
                                for (const auto & [bit_value, bit_lit] : each_bit(*v_proof_id))
                                    max_contribution_from_positive_terms += max(0_i, w * bit_value);
                            }
                            // The term is w * view = w * ((negate_first ? -actual : actual) + then_add).
                            // The variable part w * (negate_first ? -actual : actual) has per-bit max
                            // contribution max(0, ±w * bit_value), with the sign flip depending on
                            // negate_first. The constant part w * then_add applies regardless and is
                            // not affected by negate_first.
                            else if (! view.negate_first) {
                                for (const auto & [bit_value, bit_lit] : each_bit(view.actual_variable))
                                    max_contribution_from_positive_terms += max(0_i, w * bit_value);
                                max_contribution_from_positive_terms += max(0_i, w * view.then_add);
                            }
                            else {
                                for (const auto & [bit_value, bit_lit] : each_bit(view.actual_variable))
                                    max_contribution_from_positive_terms += max(0_i, -w * bit_value);
                                max_contribution_from_positive_terms += max(0_i, w * view.then_add);
                            }
                        },                                                                                                                      //
                        [&](const ConstantIntegerVariableID & cvar) { max_contribution_from_positive_terms += max(0_i, w * cvar.const_value); } //
                    }
                        .visit(var);
                }, //
                [&, w = w](const ProofOnlySimpleIntegerVariableID & var) {
                    for (const auto & [bit_value, bit_lit] : each_bit(var))
                        max_contribution_from_positive_terms += max(0_i, w * bit_value);
                },                                                                                             //
                [&, w = w](const ProofBitVariable &) { max_contribution_from_positive_terms += max(0_i, w); }, //
            }
                .visit(v);
        }
    }
    catch (const IntegerOverflow &) {
        throw IntegerOverflow{"cannot size the reification constant for a half-reified row: the sum of its positive contributions does not fit "
                              "in an Integer. The variables involved may have domains near Integer::max_bounded_value(), or be views offsetting "
                              "one outwards, or the coefficients may be too large"};
    }

    // A false literal in the condition makes the row vacuous. Write it as
    //     lhs - (each other reifying literal's negation) <= max contribution,
    // which holds whatever the assignment, since lhs is at most its maximum
    // contribution and each subtracted literal is at most 1. It used to keep
    // the full reification coefficient on every literal and push the degree out
    // by the maximum contribution instead, which is just as true but is as big
    // as the largest rows the model writes: with two views at full reach in the
    // row, its coefficients summed to within a few of 2^63, and pol steps over
    // it (the deviewed form) gave rows whose slack overflowed the 64-bit
    // arithmetic of VeriPB before MR 233, so that it reported a solution as
    // conflicting with them (dev_docs/veripb-facts.md).
    if (contains_false_literal)
        return ReificationShape{.reif_coefficient = -1_i, .effective_rhs = max_contribution_from_positive_terms};

    // Usually it would be fine to say 0_i rather than -1_i here, because if a constraint
    // is trivially true, it doesn't really matter whether the implication is there or
    // not. However, for syntactic wrangling reasons, we probably want the implication
    // to always be there.
    auto clamped_reif_const = min(-max_contribution_from_positive_terms + ineq.rhs, -1_i);

    // The rendered row negates this again (emit_inequality_to.cc), and the most
    // negative Integer has no negation, so catch it here where there is still
    // something useful to say rather than at the negation.
    if (clamped_reif_const == Integer::min_value())
        throw IntegerOverflow{"the reification constant for a half-reified row is the most negative Integer, which the >= rendering cannot "
                              "negate. The variables involved may have domains near Integer::max_bounded_value(), or be views offsetting one "
                              "outwards, or the coefficients may be too large"};

    return ReificationShape{.reif_coefficient = clamped_reif_const, .effective_rhs = ineq.rhs};
}

auto NamesAndIDsTracker::reify(const WPBSumLE & ineq, const HalfReifyOnConjunctionOf & half_reif) -> WPBSumLE
{
    auto shape = reification_shape(ineq, half_reif);

    WPBSum new_lhs;
    new_lhs.terms.reserve(ineq.lhs.terms.size() + half_reif.size());
    new_lhs.terms.insert(new_lhs.terms.end(), ineq.lhs.terms.begin(), ineq.lhs.terms.end());
    for (auto & r : half_reif)
        overloaded{
            [&](const ProofFlag & f) { new_lhs += shape.reif_coefficient * ! f; },           //
            [&](const ProofLiteral & lit) { new_lhs += shape.reif_coefficient * ! lit; },    //
            [&](const ProofBitVariable & bit) { new_lhs += shape.reif_coefficient * ! bit; } //
        }
            .visit(r);

    return move(new_lhs) <= shape.effective_rhs;
}
