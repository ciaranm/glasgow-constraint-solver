#ifndef GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_DISJUNCTIVE_DISJUNCTIVE_HH
#define GLASGOW_CONSTRAINT_SOLVER_GUARD_GCS_CONSTRAINTS_DISJUNCTIVE_DISJUNCTIVE_HH

#include <gcs/constraint.hh>
#include <gcs/constraints/innards/disjunctive_mutations.hh>
#include <gcs/innards/proofs/proof_logger.hh>
#include <gcs/integer.hh>
#include <gcs/variable_id.hh>

#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <utility>
#include <vector>

namespace gcs
{
    /**
     * \brief Which certificate the overload check emits, over the one
     * unchanged pairwise OPB.
     *
     * Both re-encode the window inside the proof and neither touches the model,
     * so this selects a proof *strategy* rather than a formulation: the
     * statement being verified is the same whichever is chosen.
     *
     * \ingroup Constraints
     */
    enum class DisjunctiveOverloadCertificate
    {
        /// Re-encode time: an activity flag per (task, time), a pol per ordered
        /// pair and time bridging the pairwise rows to a per-time at-most-one,
        /// and the energies telescoped against it. Costs O(w^2) per time point,
        /// so it grows with the window's span.
        TimeIndexed,

        /// Sort the window's tasks with a proof-only comparator network over
        /// bit-encoded wires, and telescope the sorted order. Costs O(w^3) and
        /// is flat in the span but for the wires' widths, so it wins once the
        /// window is wide.
        SortingNetwork,

        /// Whichever of the two the window's own geometry says is cheaper.
        Cheaper
    };

    /**
     * \brief Which of Disjunctive's propagation rules are enabled.
     *
     * Time-tabling and pairwise detectable precedences are on by default, and
     * every other rule is off. The direction switches (\ref edge_finding_lb,
     * \ref edge_finding_ub, \ref not_first, \ref not_last) and \ref
     * overload_cache_bridge default to true, but do nothing unless a rule that
     * uses them is on: the bridge serves edge-finding, both not-first /
     * not-last detections, the set form of detectable precedences and the
     * overload check. Turning one off weakens propagation but never
     * changes the solutions found, and never changes the OPB encoding: these
     * select propagation strength only, and exist so that a test can attribute
     * an inference to the rule that made it (and so that a fixture can show a
     * rule is load-bearing by watching the others fail to make its
     * inference).
     *
     * \ingroup Constraints
     */
    struct DisjunctiveRules
    {
        /// Time-table: the bound pushes away from times the mandatory-part
        /// load profile blocks, and the presence falsification built on the
        /// same profile. Not the mandatory-overlap contradiction, which runs
        /// whatever this says: at an all-fixed leaf it is what checks the
        /// assignment, so turning time-tabling off cannot admit an overlap.
        bool time_table = true;

        /// Detectable precedences: a pair whose ordering is forced by bounds
        /// alone pushes the successor's lower bound up to the predecessor's
        /// earliest end, and the predecessor's upper bound down to the
        /// successor's latest start less its own duration.
        bool detectable_precedences = true;

        /// Push a detectable precedence to the *set's* earliest completion
        /// time rather than to the latest single predecessor's earliest end.
        ///
        /// \ref detectable_precedences pushes `lb(s_j)` to
        /// `max_{k} ect_k` over the detected predecessors. Vilim's rule pushes
        /// to `ect(Omega) = max_{Omega' subset Omega} (est(Omega') +
        /// p(Omega'))`, which is larger exactly when the predecessors cannot
        /// all fit before that point --- the set needs `p(Omega')` of room
        /// after `est(Omega')`, and if that runs past every individual `ect_k`
        /// then `j` cannot start until it clears. The mirror lowers `ub(s_j)`
        /// to `lst(Omega) - p_j`, `lst(Omega)` being the set's latest start.
        /// Computed by a left-cut scan rather than by a Theta-tree, this being
        /// a measurement rather than a competitive implementation.
        ///
        /// Measured before being certified, the way
        /// \ref not_first_not_last_published was, and unlike that one **this
        /// pays for itself**: on its own it is 0.386x the median recursions
        /// and closes three more instances, and on top of \ref edge_finding it
        /// is better on 23 of 36 at a median of 0.941x, closing one instance no
        /// other arm closes. Set that against not-first/not-last's 1 of 36.
        ///
        /// **Certified, and by \ref not_first_not_last_published's mechanism
        /// mirrored** (#757). The window is *derived* rather than enumerated:
        /// `[est(Omega'), T - 1)` for the lb push, whose right edge the negated
        /// conclusion supplies, and `[L + 1, lct(Omega'))` for the ub push,
        /// whose left edge it does. Either way the rows cited are the standard
        /// contained-task guarded ones, and what is new is that one of the two
        /// guards is discharged by a *derived two-literal clause* rather than
        /// by the reason --- the clause carrying the conclusion literal along
        /// at that guard's coefficient, so the conclusion accumulates across
        /// the cut and the summed pol derives it. Off by default only because
        /// the derived windows share nothing with the sweep's, which is a cost
        /// nobody has measured yet.
        bool detectable_precedences_set = false;

        /// The overload check: a window whose fully-contained tasks carry more
        /// duration than the window is wide is infeasible. Conflict-only, and
        /// the capacity-one case of what CumulativeRules::overload does.
        ///
        /// Certified by re-encoding time *in the proof*: an activity flag per
        /// (task, time) introduced by redundance over order literals the
        /// encoding already has, a pol per ordered pair and time bridging the
        /// pairwise separation rows to a per-time at-most-one, that folded by
        /// recover_am1_from_pairs, and the tasks' energies telescoped against
        /// it. The OPB is untouched: see #730, and \ref overload_vocabulary_at
        /// for where the re-encoding lives.
        ///
        /// On whatever this says when \ref edge_finding or
        /// \ref not_first_not_last is (#1244).
        bool overload = false;

        /// Edge-finding: for a window [a, b) and the set Theta of tasks it
        /// contains, a task with one end outside that cannot fit alongside
        /// Theta is pushed away from the window --- up to ect(Theta) if it
        /// starts inside, down to lct(Theta) - p(Theta) - p_j if it ends
        /// inside. Both directions. The capacity-one case of what
        /// CumulativeRules::edge_finding does, where `rest` collapses to
        /// p(Theta).
        ///
        /// Certified over the overload check's own vocabulary: the same
        /// activity flags, the same bridge to a per-time at-most-one, and the
        /// same fold, with the energies cited from *guarded* rows rather than
        /// telescoped under the reason. A guarded row states the bounds a
        /// firing would have resolved its order literals against as guard
        /// literals instead, so it is a fact about the model, lives at
        /// \ref overload_vocabulary_at with the rest of the vocabulary, and is
        /// cited by every later firing over the same window. The one whose
        /// guard is the negated conclusion is what the pol lands on.
        ///
        /// Off by default, and for the reason #742 records on the cumulative
        /// side: the sweep is cubic, so it taxes a solve that never fires it.
        ///
        /// Turns \ref overload on too, whatever that says. The sweep skips a
        /// window its contained tasks already overload, which is a conflict
        /// rather than a push, so without the overload check nothing refuted
        /// it (#1244).
        bool edge_finding = false;

        /// The two halves of \ref edge_finding, separately switchable. Both on
        /// by default, so the rule is symmetric unless something asks for
        /// otherwise; a run with one of them off measures what the other is
        /// worth on its own, which is the only way to find out that a symmetric
        /// rule is not symmetric in what it buys. On the cumulative side the
        /// two halves came out at 2.2% and 51%.
        bool edge_finding_lb = true;
        bool edge_finding_ub = true;

        /// Not-first / not-last: for a window `[a, b)` and the set Theta it
        /// contains, a task `j` that cannot start before every task in Theta has
        /// ended is pushed up to `min_{i} ect_i`, and one that cannot end after
        /// every task in Theta has started is pushed down to
        /// `max_{i} lst_i - p_j`. Both directions, and the capacity-one case of
        /// what CumulativeRules::not_first_not_last does.
        ///
        /// The certificate is \ref edge_finding's, unchanged: a different
        /// threshold and a different guard carrying the negated conclusion, both
        /// already parameters of the guarded window-energy lemma. What is new is
        /// the *firing set* --- edge-finding's closed form needs a task with one
        /// end inside the window, and this rule is what a task **spanning** the
        /// window gets instead.
        ///
        /// Shares edge-finding's sweep, so turning this on turns that sweep on
        /// whether or not \ref edge_finding is set, and turns \ref overload on
        /// for the same reason \ref edge_finding does. Off by default for the same
        /// reason, and because, measured before it turned \ref overload on
        /// (#1275), it was not worth running on top of edge-finding: see
        /// `dev_docs/disjunctive-proof-logging.md`.
        ///
        /// The detection is a strict weakening of the rule as published, and
        /// deliberately so --- see \ref not_first_not_last_published. Asked
        /// over the same windows, the published condition was worth 0.6% of
        /// the summed recursions (#757). Asked over every set it can use, it
        /// closed 64 of 69 generated instances against this detection's 27
        /// (#1289), but that was before #1275: re-run since, both close the
        /// same 64.
        bool not_first_not_last = false;

        /// The two halves of \ref not_first_not_last, separately switchable, as
        /// \ref edge_finding_lb and \ref edge_finding_ub are: not-first raises a
        /// lower bound and not-last lowers an upper bound.
        bool not_first = true;
        bool not_last = true;

        /// Detect \ref not_first_not_last by the published unary condition
        /// rather than by the guarded window-energy one.
        ///
        /// #752 inherits `Cumulative`'s detection, which asks whether the
        /// window `[a, b)` the sweep enumerates is overfilled by the contained
        /// set plus whatever of `j` must lie in it under the negated
        /// conclusion. The rule as published (Baptiste, Le Pape and Nuijten;
        /// Vilim's Theta-tree presentation) argues over a *different* window
        /// instead --- for not-first, `[ect_j, lct(Theta))`, whose left edge
        /// the negated conclusion derives:
        ///
        ///     p(Theta) > lct(Theta) - ect_j          not-first
        ///     p(Theta) > ub(s_j) - est(Theta)        not-last, the mirror
        ///
        /// Ours is a strict subset of that --- the window-energy figure at
        /// `s_j = lb(s_j)` is at most `ect_j - a`, so every firing of ours is
        /// one of these --- and over 20,000 random unary instances at each of
        /// four and five tasks the published condition fires 1.7x and 1.6x as
        /// often (#757).
        ///
        /// As published, Theta is any set of tasks other than `j`, and this
        /// asks about every one that could fire (#1247, #1249), not about the
        /// windows \ref edge_finding's sweep enumerates. What a Theta claims
        /// depends only on its duration and two of its bounds, so a firing
        /// Theta lies inside a set of the same bounds that fires with the same
        /// conclusion: for not-first, the tasks with an ect of at least
        /// `min ect(Theta)` and an lct of at most `lct(Theta)`; for not-last,
        /// those with an est of at least `est(Theta)` and an lst of at most
        /// `max lst(Theta)`. Those two families are each O(n^2) sets, swept in
        /// O(n^3), and `j` is left out of a set whose bounds it meets.
        ///
        /// **Certified**, over the window the negated conclusion derives:
        /// `[ect_j, lct(Theta))` for not-first, whose *left* edge the
        /// conclusion supplies, and `[est(Theta), ub(s_j))` for not-last,
        /// whose right edge it does. Either way the rows cited are the
        /// standard contained-task guarded ones, and what is new --- exactly
        /// as in \ref detectable_precedences_set, whose mechanism this is ---
        /// is that one of each row's two guards is discharged by a *derived
        /// two-literal clause* rather than by the reason, the clause carrying
        /// the conclusion literal at that guard's coefficient so the
        /// conclusion accumulates across Theta and the summed pol derives it.
        /// Which guard is which is the whole difference between the halves,
        /// and it is the opposite way round from #754's.
        ///
        /// A contained task too long for the derived window --- which the
        /// narrower window makes common rather than exotic --- takes a
        /// shortcut instead: its two guards are already contradictory, so the
        /// clause plus the reason's row for the bound it contradicts is the
        /// whole derivation, with no energy argument at all.
        ///
        /// What it is worth depends on which sets it asks about. Over the
        /// sweep's windows, as #757 measured it, **1.6-1.7x the detection was
        /// worth 0.6% of the summed recursions and nothing at the median**.
        /// Over every set (#1249), on generated unary RCPSP, it closed 64 of
        /// 69 instances in 60 s against 31 for \ref edge_finding and 27 for
        /// the window-energy detection, as #1289 measured it before #1275
        /// made both of those turn \ref overload on. Re-run since (at
        /// 0a5b4ec6), the window-energy detection closes the same 64,
        /// edge-finding 65 and no rules 27, and over the instances both
        /// detections close the published one takes 0.984x the summed
        /// recursions (median 1.000x). See
        /// `dev_docs/disjunctive-proof-logging.md`. Off by default only
        /// because \ref not_first_not_last is.
        ///
        /// The #757 measurement is what the switch was built for, and it
        /// priced, on the encoding where the gap is cleanest, what #746 asks:
        /// how much certifying a weaker detection than the literature states
        /// costs. Before #1275 the answer seemed to depend less on the
        /// detection than on the sets it was asked about; with the overload
        /// check on, neither moves the search much on those instances.
        bool not_first_not_last_published = false;

        /// Refuse an overload conflict whose smallest window holds more than
        /// this many tasks; zero, the default, takes every conflict. Measured
        /// on generated RCPSP (#730), every cap closes fewer instances *and*
        /// costs more proof lines than no cap, declining a conflict deferring
        /// the work rather than removing it --- so this exists to reproduce
        /// that result, not because some cap is expected to pay.
        std::size_t overload_max_window = 0;

        /// Where the overload certificate's activity flags and their per-time
        /// at-most-ones are introduced.
        ///
        /// `Top` derives each once and lets every later firing cite it, which
        /// costs a standing database; `Temporary` derives them per firing and
        /// lets backtracking delete them, which pays for them again every
        /// time. The received objection to `Top` is that hint-free RUP costs
        /// O(live database), so anything left standing taxes the rest of the
        /// proof --- but measured, that tax is flat to within noise from 4,692
        /// to 38,460 standing rows, and `Top` wins on lines and on checking
        /// time by a margin that grows with the firing count. Hence the
        /// default. The switch stays so the measurement can be repeated
        /// in-solver rather than believed.
        innards::ProofLevel overload_vocabulary_at = innards::ProofLevel::Top;

        /// Keep each per-time at-most-one the time-indexed certificate derives
        /// and cite it again, rather than deriving it per firing.
        ///
        /// The row is about a pair of tasks, a time, and their durations, and
        /// about nothing else --- the same property that lets the activity
        /// flags live at Top. Keeping it turns the certificate's per-firing
        /// cost from a *pair* of tasks per time point into a task per time
        /// point once a window's pairs have been seen, at the price of a
        /// standing database quadratic in the tasks and linear in the horizon.
        ///
        /// The window's fold of those rows, the at-most-one over all of its
        /// tasks at a time point, is kept on the same terms, keyed on the task
        /// set, their durations and the time (#1246). A firing over a window an
        /// earlier one saw then cites one row per time point and derives
        /// nothing.
        ///
        /// Only has an effect where \ref overload_vocabulary_at keeps the
        /// vocabulary too: nothing within one firing asks for the same pair and
        /// time twice, so all the reuse is across firings.
        bool overload_cache_bridge = true;

        /// Which overload certificate to emit. The default picks per firing.
        DisjunctiveOverloadCertificate overload_certificate = DisjunctiveOverloadCertificate::Cheaper;

        /// The crossover \ref DisjunctiveOverloadCertificate::Cheaper uses: the
        /// sorting network is emitted once the window's span exceeds this many
        /// times the number of tasks in it.
        ///
        /// Three hundred, and the size of that number is the point. Measured on
        /// one firing each, the two certificates cross at a span of about seven
        /// tasks' worth --- but \ref overload_cache_bridge amortises the
        /// time-indexed route across firings and there is nothing to amortise
        /// on the network's side, a window's wires being about that window. On
        /// generated RCPSP with the at-most-ones kept, per firing:
        ///
        ///     window span / w      5     20     80    320
        ///     time-indexed is    30.6x  9.7x   2.3x   0.79x cheaper
        ///
        /// so the crossing is out at roughly three hundred. The first two rows
        /// are searches that ran to completion; the second two timed out at
        /// different points and are marginal costs rather than totals, so three
        /// hundred was bracketed rather than pinned.
        ///
        /// The artefact has since been run, and it does not pin it either: on
        /// generated RCPSP the time-indexed certificate wins at every horizon
        /// where both certificates fit a proof budget at all (16.6x at a horizon
        /// of 140, 9.25x at 275, 5.92x at 542), and past that the network does
        /// not produce a complete proof to compare against. So no cell was found
        /// where the network is cheaper, and three hundred stands as a figure
        /// high enough never to pick it wrongly --- it selected the better
        /// certificate on every comparable cell --- rather than as a measured
        /// crossing point. A family with genuinely long horizons and small
        /// windows would be needed to find one, and none is to hand.
        ///
        /// Set this to seven alongside `overload_cache_bridge = false`: without
        /// the amortisation the old number is the right one, and the two
        /// settings belong together.
        std::size_t overload_crossover = 300;
    };

    /**
     * \brief Disjunctive (1D non-overlap) constraint: tasks with variable
     * origins; the durations may each be variables or constants (constants pass
     * through as ConstantIntegerVariableID). No two tasks may occupy the same
     * time point.
     *
     * A task <em>i</em> is active at time <em>t</em> iff
     * <em>starts[i] &le; t &lt; starts[i] + lengths[i]</em>. For every pair of
     * distinct tasks one of them must finish before the other starts: either
     * <em>starts[i] + lengths[i] &le; starts[j]</em> or
     * <em>starts[j] + lengths[j] &le; starts[i]</em>.
     *
     * The <em>strict</em> flag controls how zero-length tasks are handled.
     * In strict mode (the default), zero-length tasks must still respect the
     * pairwise non-overlap clause &mdash; equivalent to MiniZinc's
     * <code>disjunctive_strict</code>, XCSP3's <code>zeroIgnored = false</code>,
     * and CPMpy's <code>NoOverlap</code>. In non-strict mode, zero-length
     * tasks are dropped at install time and place no constraint on the other
     * tasks &mdash; equivalent to MiniZinc's <code>disjunctive</code> and
     * XCSP3's <code>zeroIgnored = true</code>. With constant durations the
     * distinction is fully resolved at construction; with variable durations a
     * task may become zero-length during search, and in non-strict mode each
     * such task's separation clauses carry a zero-length escape so that it then
     * constrains nothing.
     *
     * Tasks may also be <em>optional</em>: the constructor taking a `presences`
     * array makes task <em>i</em> conditional on a {0, 1} variable. A task with
     * <em>presences[i] = 0</em> is absent &mdash; it occupies no time, so it may
     * overlap anything and its start is unconstrained. The presence appears in
     * the encoding as one more disjunct on each separation clause the task takes
     * part in, and nowhere else, so a task posted with
     * <em>presences[i] = 1</em> and one posted without presences at all produce
     * the same OPB.
     *
     * Propagation is time-table consistent at heights = 1, capacity = 1:
     * mandatory parts of distinct tasks may not overlap, and each task's
     * bounds are pushed away from time points already mandatorily occupied
     * by another. On top of that, <em>detectable precedences</em> order the
     * pairs whose ordering the bounds already force &mdash; which needs no
     * mandatory part on either task, so it prunes where time-tabling cannot.
     * An <em>overload check</em>, <em>edge-finding</em> and
     * <em>not-first / not-last</em> reason about the energy of a whole set of
     * tasks in a window; all three are off by default, since each costs a sweep
     * that a solve never firing them still pays. A <em>set-based</em> form of
     * detectable precedences (#754) reasons about a set too, and is off by
     * default for its own reason: its windows are derived from the conclusion
     * rather than swept, so it shares nothing with the sweep the others pay
     * for.
     *
     * A task whose presence is still undecided is left out of the profile and
     * out of every push, in either role: it blocks nothing, and nothing is
     * inferred about its start, since a prune that is only valid when the task
     * is present would be wrong if it turns out absent. If no start at all is
     * left for such a task under the profile, its presence is inferred to be 0.
     *
     * \ingroup Constraints
     */
    class Disjunctive : public Constraint
    {
    private:
        std::vector<IntegerVariableID> _starts;
        std::vector<IntegerVariableID> _lengths;
        bool _strict = true;
        std::vector<std::size_t> _active_tasks;

        // Per-task presence, as posted; empty for the constructors that take no
        // presences, where every task is unconditionally present. Resolved into
        // _presence by prepare(); this copy exists for clone() and s_expr().
        std::vector<IntegerVariableID> _presences;

        // Per-task presence as resolved by innards::task_presence: nullopt for a
        // task that is unconditionally present --- the non-optional
        // constructors, or a presence argument that is the constant 1 --- which
        // then needs no disjunct in its separation clauses and no presence
        // literal in a reason, so it encodes and propagates exactly as it did
        // before optional tasks existed. A task whose presence is the constant 0
        // is dropped from _active_tasks and appears nowhere at all. Only
        // *constant* presences resolve: a checker reads the OPB, not the initial
        // State, so a variable whose domain happens to be a singleton keeps its
        // disjunct.
        std::vector<std::optional<IntegerVariableID>> _presence;

        // Length snapshots resolved in prepare(). _length_vals holds the
        // constant value for a constant duration (0 placeholder for a variable
        // one, where _lengths[i] is read from the state instead).
        std::vector<Integer> _length_vals;

        // The duration the overload check counts a task's energy at, and
        // builds its certificate's constant thresholds from: the constant
        // duration, or for a variable one its *declared* lower bound rather
        // than its current one.
        //
        // Declared, because the certificate needs it reason-free. The pairwise
        // rows carry a duration term with nothing to cancel against, so
        // something has to say how short the task can be --- and a fact about
        // the current state would have to be reason-backed, which puts the
        // reason's literals into the per-time at-most-ones, which the fold,
        // stated without a reason so that it can be kept, cannot discharge. The model's own
        // bound row says it outright, for the price of counting a task that
        // search has since lengthened at less energy than it now has.
        std::vector<Integer> _energy_lens;

        // Encoded pairwise reified before-flags. The OPB stays purely
        // declarative: for each ordered pair (i, j) of active tasks,
        // before_{i,j} <-> s_i + l_i <= s_j, plus one clause per unordered
        // pair. Line numbers are stored so the propagator's justifications
        // can pol against them.
        struct BeforeFlagData
        {
            innards::ProofFlag flag;
            innards::ProofLine forward_line;
            innards::ProofLine reverse_line;

            /// The big-M the forward half carries, which the sorting-network
            /// certificate has to raise to its own. Recorded here because it is
            /// the reifier's choice and differs between the two directions of a
            /// pair whenever their durations or encoding widths do.
            Integer forward_guard_coefficient;
        };
        std::map<std::pair<std::size_t, std::size_t>, BeforeFlagData> _before_flags;
        std::map<std::pair<std::size_t, std::size_t>, innards::ProofLine> _clause_lines;

        // Non-strict mode: whether each task gets a zero-length escape in the
        // separation clause -- every variable-duration task does, matching
        // cake_pb_cp (std::uint8_t rather than the vector<bool> bitset
        // specialisation) -- and, for those tasks, the reified "duration <= 0"
        // escape flag itself (a zero-length task does not constrain in
        // non-strict mode).
        std::vector<std::uint8_t> _zero_escape;
        std::vector<std::optional<innards::ProofFlag>> _zero;

        DisjunctiveRules _rules;
        innards::DisjunctiveProofMutation _proof_mutation = innards::disjunctive_proof_mutation::None{};
        innards::DisjunctivePresenceMutation _presence_mutation = innards::disjunctive_presence_mutation::None{};

        virtual auto prepare(innards::Propagators &, innards::State &, innards::ProofModel * const) -> bool override;
        virtual auto define_proof_model(innards::ProofModel &, const innards::State &) -> void override;
        virtual auto install_propagators(innards::Propagators &) -> void override;

    public:
        /**
         * \brief General form: durations may be variables or constants
         * (constants pass through as ConstantIntegerVariableID).
         */
        explicit Disjunctive(std::vector<IntegerVariableID> starts, std::vector<IntegerVariableID> lengths);

        /**
         * \brief Convenience form for constant durations. Delegates to the
         * general constructor.
         */
        explicit Disjunctive(std::vector<IntegerVariableID> starts, std::vector<Integer> lengths);

        /**
         * \brief Optional-task form: `presences[i]` is a {0, 1} variable saying
         * whether task `i` happens at all. An absent task occupies no time and
         * has an unconstrained start.
         *
         * Each presence must be a variable whose domain is within {0, 1}, or
         * the constant 0 or 1. A constant 1 is the same as leaving the task out
         * of the optional form entirely, and encodes identically.
         *
         * \throws InvalidProblemDefinitionException if a presence's domain is
         * not within {0, 1}, or if the arrays' sizes disagree.
         */
        explicit Disjunctive(std::vector<IntegerVariableID> starts, std::vector<IntegerVariableID> lengths, std::vector<IntegerVariableID> presences);

        /// Whether the tasks are strictly disjunctive (zero-length tasks also may
        /// not overlap); default true. Takes std::optional<bool> so a runtime flag
        /// can be passed straight through.
        auto with_strict(std::optional<bool> strict = true) -> Disjunctive &;

        /// Select which propagation rules are enabled (by default, those
        /// DisjunctiveRules says are on). Propagation strength only: the
        /// solutions found and the OPB encoding are the same whatever is
        /// selected.
        auto with_rules(DisjunctiveRules rules) -> Disjunctive &;

        /// Corrupt one step of the detectable-precedence derivation. For tests
        /// only, which assert that VeriPB rejects the result; see
        /// innards::DisjunctiveProofMutation.
        auto with_proof_mutation(innards::DisjunctiveProofMutation mutation) -> Disjunctive &;

        /// Corrupt one step of the presence-falsification derivation. For tests
        /// only, which assert that VeriPB rejects the result; see
        /// innards::DisjunctivePresenceMutation.
        auto with_presence_mutation(innards::DisjunctivePresenceMutation mutation) -> Disjunctive &;

        /**
         * \brief The presences this constraint was posted with.
         *
         * Empty for the non-optional constructors, which is how a caller asks
         * "is this an optional-task Disjunctive?".
         */
        [[nodiscard]] auto presences() const -> const std::vector<IntegerVariableID> &;

        virtual auto clone() const -> std::unique_ptr<Constraint> override;
        [[nodiscard]] virtual auto s_expr(const innards::ProofModel * const) const -> innards::SExpr override;
        [[nodiscard]] virtual auto constraint_type() const -> std::string override;
    };
}

#endif
