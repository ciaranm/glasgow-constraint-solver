# Developer Documentation

This directory contains in-depth notes for developers (human or AI) working on
the Glasgow Constraint Solver. Each document covers one architectural area in
more detail than the top-level `README.md` does.

These docs are aimed at people changing the solver's code, not at users of the
library. For an introduction to *using* the solver, start with the top-level
`README.md`.

## Contents

- [Building, build options, and toolchains](building.md) — the developer's side
  of the build: why each build type carries the debug information it does, why
  the per-configuration flags must stay plain `set()` calls (issue #597), the
  full option catalogue and what each one changes about what the tests
  *check*, which test wrapper runs which kind of binary, the supported
  compilers and standard libraries and their known gaps, and what each CI lane
  covers. `README.md` has the user-facing version. Read before editing
  `CMakeLists.txt` or relying on a C++23 library feature.
- [Code style](code-style.md) — the conventions clang-format does not enforce:
  the ordering of the `using` block and its `std::ranges::` group, how a
  classic algorithm is replaced with its ranges equivalent, `using enum`
  placement, the load-bearing `//` that pins an `overloaded{...}` visitor, and
  the `#if` guard a file using `format()` must carry. `CONTRIBUTING.md` covers
  clang-format itself.
- [State and variables](state-and-variables.md) — how variables and their
  state are represented inside the solver: the `IntegerVariableID` family,
  the `State` class, the `IntervalSet` domain representation, chronological
  backtracking via epochs, and the inference paths through which propagators
  modify domains. Read first when changing the solver internals.
- [Integer ranges](integer-ranges.md) — the one range every input must lie in
  (domains, constants, view offsets and constraint parameters), the
  `IntegerOverflow` thrown outside it, the one extra bit a view may take, what
  a comparison constraint and an arithmetic constraint each promise for
  in-range inputs, and why the range is an eighth of the machine range. Read
  before adding a constraint that takes an `Integer` parameter.
- [Variable encodings: state, OPB, and proof](variable-encodings.md) — the map of
  the ways to bring a variable into existence, along two axes (does it have solver
  state, and is its encoding asserted in the OPB or introduced inside the proof).
  A table of every mechanism plus the `register_bits_variable_encoding` primitive
  they share, why "not in the OPB" is what makes an auxiliary chain-portable
  against `cake_pb_cp`, and the footguns of a state variable whose bits are
  introduced in-proof. Read when choosing how to create an auxiliary for a
  proof-logged constraint.
- [Implementing a constraint](constraints.md) — the structural pattern every
  constraint follows: class shape, the three install phases, the propagator
  framework, triggers, the inference and justification APIs, OPB encoding
  building blocks, and the testing pattern. Also the *order* to build a new
  constraint in ("Bringing up a new constraint"): encoding first behind a
  check-only propagator, then the consistency level stated in the tests, then
  propagation with every inference cheated, then the cheats discharged one at a
  time — and why none of those cheats may ever be merged. Start here when
  adding any new constraint — and for the umbrella-header directory layout,
  which presolvers under `gcs/presolvers/` share.
- [Optional interior pruning](optional-interior-pruning.md) — which variables'
  holes affect each propagator (derived from its triggers, or
  `Triggers::holes_affect_propagation`), how a constraint offers a pruning of
  interior values as optional (a pair of propagators, and the two promises it
  makes), and the least-fixpoint analysis that works out per model which of
  those prunings anything could observe, with the argument for why switching
  the others off changes no bound anywhere. `Element`'s `consistency::Auto` is
  the first client (issue #902). Read before choosing triggers that
  under-report what a hole would affect.
- [Justification techniques](justification-techniques.md) — why our proof
  steps are RUP, rather than merely that they are. Collects the
  unit-propagation facts the solver leans on (Theorems 2.6–2.9 of McIlree's
  thesis), the completeness invariant `Inv1` behind them, the published
  justification procedures our constraints instantiate, and the preconditions
  that say when each argument stops working. Cite it from a constraint's
  documentation or comments instead of restating the proof; read it before
  claiming a new inference is RUP.
- [Template: a constraint family document](constraints/TEMPLATE.md) — the
  skeleton every per-family document under `dev_docs/constraints/` follows,
  plus the conventions and the closed vocabularies (proof technique,
  consistency level, offline-reconstructibility verdict, frontend cell) those
  documents draw on, and the variant template for presolvers. Read before
  writing or auditing a family document. The family list, authoritative for
  what counts as a family, is in the index below.
- [Constraint family documents](constraints/README.md) — the per-family
  documents (semantics, frontend coverage, OPB encoding, one entry per
  inference rule with its proof technique and assertion hint, robustness
  limits, measured CPU and proof performance, and what wants work). Index plus
  the template that governs them. Read the template before writing or auditing
  one.
- [Reification](reification.md) — additional machinery for *reified* constraints:
  the `ReificationCondition` static and `EvaluatedReificationCondition` runtime
  types, the `install_reified_dispatcher` helper, the OPB encoding pattern,
  and the conventions for writing new reified constraints. Read
  `constraints.md` first.
- [What VeriPB checks, and what it does not](veripb-facts.md) — the checker at
  the other end of everything we emit: the two ways a proof can exit 0 while
  establishing less than you meant, what RUP can and cannot derive without a
  `pol` (and the case where a `pol` is not needed at all), why a `pol` only has
  to get close and what that does to mutation lanes, what a RUP step costs and
  therefore what may live at `Top`, why deletion checking follows where the
  target lives rather than which rule you wrote, and what the proof system can
  express at all. Read when a proof verifies and you are not sure it should, or
  when one is slow to check.
- [MiniZinc bindings](minizinc.md) — how the `minizinc/` directory plugs into
  the MiniZinc / FlatZinc ecosystem: `fzn-glasgow`, the `mznlib/` predicate
  overrides, `.msc` solver-config files, the cross-solver test harness, and
  the recipe for exposing an existing C++ constraint.
- [XCSP3 bindings](xcsp.md) — how the `xcsp/` directory consumes XCSP3
  instances: the `XCSPCallbacks` class, the intension tree walker, the
  cache-based test harness with ACE cross-checking, and the recipe for
  adding a new constraint binding.
- [Running the scheduling experiments elsewhere](cluster-experiments.md) —
  the runbook for producing the certified-scheduling measurements on a
  machine that has only this repository and a network connection: build,
  fetch the three instance families from their upstreams, check the build
  against published optima before spending anything, then the sweeps.
  Start here rather than at the sweep harness.
- [Per-rule firing counters](rule-counters.md) — what
  `GCS_SCHEDULING_RULE_STATS` prints for each `Cumulative`, `Disjunctive`
  and `Disjunctive2D` propagation rule, what the four numbers mean, and the
  one way they are easy to misquote: `already_true` is a candidate count on
  most rows and a detection count on a few, and neither is the same
  quantity a standalone simulation of a rule reports. Use when deciding
  whether a rule earns its sweep.
- [Benchmarking](benchmarking.md) — the curated set of benchmarks for
  measuring the wall-time impact of a performance-sensitive change, the
  rationale for each pick, the harness pattern for comparing two builds,
  and what to capture. Use when quantifying a refactor's perf impact.
- [Cross-solver benchmarking](cross-solver-benchmarking.md) — comparing gcs
  against another solver rather than against another build of gcs: why a time
  ratio only means anything over an identical search tree, how to pin one and
  verify it, how to choose a model a family document can defend, and the
  `equals` family's first measured numbers. The harness lives in the
  `gcs-benchmarks` repo.
- [Large domains](large-domains.md) — the policy for constraints whose work is
  proportional to how *wide* a variable's domain is: the rule that every
  bounds-consistency path must be width-independent, the hazard taxonomy, the
  `GCS_LARGE_DOMAIN_GUARD` development tripwire, and the per-constraint audit
  lane and its current table. Read before writing a loop over a variable's
  values, or when a model with a wide declared domain wedges.
- [Making a propagator faster](propagator-performance.md) — what to change
  once a propagator is correct: the per-constraint-type breakdown
  (`GCS_PROPAGATOR_STATS`) that says which constraint the time went to, then
  the levers cheapest first, and the ground rules that keep a performance
  change from quietly becoming a strength change. The companion to
  `benchmarking.md`, which is about how to measure instead of what to change.
- [Proof benchmarks](proof-benchmarks.md) — the counterpart set for when
  the *proof* is what is being measured: proof-writing cost, proof size
  and VeriPB checking time. Groups instances by whether they stress
  writing or checking, records which candidates are too large to
  proof-log at all, and lists the argument-shape traps. Use when
  changing proof logging, scaffolding, encodings or hinting.
- [Proof logging for `Cumulative`](cumulative-proof-logging.md) — concrete
  walk-through of the three-inference proof for the time-table propagator:
  the `pol`-over-`active=1`-flags idiom, the "extended-reason pinning"
  technique for hypothetical literals, and the chain-of-blocked-times
  structure that proves a bound push. The generic patterns are summarised
  in `constraints.md`; this doc spells them out for one concrete propagator
  and flags the bits that should carry across to `Disjunctive` and
  `BinPacking`.
- [`Regular`: design and proof scaffolding](regular.md) — working-design
  note for the upfront-DAG `Regular` propagator: layered-DAG view, OPB
  encoding, Top-level scaffolding (per-val backward chains + statically-
  dead-state lines), slim per-call propagator, and bench numbers vs
  `RegularLegacy`. Cross-references the broader unification path of
  issue #200.
- [Proof logging for `Disjunctive`](disjunctive-proof-logging.md) — companion
  to the cumulative writeup, focused on justifying directly against
  the declarative OPB encoding (pairwise non-overlap clauses only):
  every `h = 1`, `c = 1` time-table inference is a two-task ordering
  statement, backed by pols over the before-flag reification halves
  and the operands' bound-literal definition rows — no time-indexed
  scaffolding at all. Covers the per-blocker push chains, variable
  durations without in-proof end variables, and the same recipe one
  dimension up for `Disjunctive2D`.
- [Difference logic](difference-logic.md) — design note for
  `DifferenceConstraints`, the global propagator for systems of `x - y <= d`:
  the constraint-graph formulation, the two Bellman-Ford directions, why every
  operand is canonicalised to a bare variable before the OPB row is emitted
  (representation consistency, without which nothing cancels), the two proof
  shapes — a negative cycle refuted by one telescoping `pol`, a bound push
  justified per edge along the predecessor forest — the source paper's
  pseudocode defects, the measured order-independence and proof-size results,
  half-reified edges `b -> x - y <= d` (the one extra `saturate`, why the reason
  must name every conditional edge used, and why the round bound survives an
  edge set that changes between calls), the `DifferenceLogic` presolver that
  lifts an already-posted model into the same propagator (including why
  `DisableUntilBacktrack` could not be imposed from outside, and why a
  half-reified donor is never retired), the RCPSP/max benchmark tables
  (including where the non-incremental propagator loses, and why "detected at
  the root" belongs to the paper's root simplification stage rather than to its
  propagator), and what is deferred (incrementality, `IncImp`, root
  simplification).
- [What a literal is](literals.md) — the index page for the literal layer, and
  the map from each invariant to the function that maintains it. It points at
  **[literal-encodings.tex](literal-encodings.tex)**, which is the single
  authoritative account: a revised and extended version of §3.2 and §3.3 of
  Matthew McIlree's thesis, covering the two things the thesis does not —
  interval literals, and several representations of one variable — with the
  encoding procedure, the nine invariants, the reproved completeness theorems,
  a table of every way a fact can cross from one literal to another, the design
  rationale for the choices that are not forced, and the witness suite,
  coincidence trap and refuted designs that keep it from being simplified back. **Read this before changing anything about atoms, coverings
  or view links.** The three documents below are its implementation companions.
- [Range ("in") literals](range_literals_spec.md) — the implementation record
  for the interval-literal layer: the vocabulary propagator authors see
  (`infer_not_in_range` and interval reason elements), what was built and in
  what order, which witness test guards what and how each was validated, and the
  inventory of edge cases. The theory it used to carry is now in
  `literal-encodings.tex`; this is what the code does. Its section numbers are
  cited from nine tests and `gcs/CMakeLists.txt`, so do not renumber them.
- [View proof logging](view-proof-logging.md) — working with
  `ViewOfIntegerVariableID` as a propagator author: the three invariants
  (representation consistency for `pol` cancellation, big-M sized to the
  bit-vector, RUP cannot compose across constraints) that both historical
  Abs/AllDifferent failures violated, how the machinery is laid out, and the
  `--view-wrap` / `--view-position` test harness. Read before emitting explicit
  `pol` over an operand that might be a view.
- [Range literals on views](view-range-literals.md) — issue #882's record: the
  view detours it deleted, where in the code the *naming* trigger lives and why
  a request-driven one silently fails, the measured divergence between the two
  sides' roles, and the residue. Two corrections are recorded here rather than
  quietly fixed, because both were believed and written down first.
- [arithmetic-proofs.md](arithmetic-proofs.md) — how Multiply/Divide/Modulus/Power propagate and justify against cake's encoding: the slot-keyed emitters, the ConditionalBound justification layer, the sign-case driver, and the hard-won RUP/pol rules.
- [Decision-diagram proof strategies](decision-diagram-proof-strategies.md) — for
  the layered/partial-sum propagators (`Regular`, `MDD`, `Knapsack`,
  `BinPacking`), the choice between "upfront" Top-level scaffolding and "per-call"
  RUP-driven proofs. The `veripb_time = displacement × DB-tax` cost model that
  explains why proof size and verification time diverge, the per-propagator
  measured verdicts and defaults, a predictive rule to apply before implementing,
  and why scaffold deletion is unsafe while hinting the propagator's own RUPs is
  the high-value lever. Read when adding or tuning a diagram-shaped constraint.
- [Proof logging for `Sort` / `ArgSort`](sortedness.md) — the fully-certified
  Mehlhorn–Thiel sortedness propagator proof: the permutation/root argument and
  the Hall-band pigeonhole over ranks. A worked companion to `constraints.md`.
- [Reasons rework (design)](reasons-improvement.md) — the rationale for the
  declarative `Reason` variant and lazy `materialise()` that replaced the eager
  `ReasonFunction` thunks. Read alongside `infer-redesign.md`.
- [Infer rework (implementation notes)](infer-redesign.md) — the as-built
  justification layer: `JustifyExplicitly` / `JustifyUsingRUP` (and
  `JustifyUsingCases`, added later and described in `constraints.md`), the mandatory
  `ThenRUP` enum, the pay-for-use `SimpleInferenceTracker`, and the typed
  per-constraint assertion hints (`gcs::innards::hints`).
- [Leaving root-fixed bounds out of reasons](assumed-root-bounds.md) — the
  `assume_current_bounds` call the search makes at the root, which reason
  literals it lets the logger leave out and the unit lines that back them, and
  `KeepAssumedReasonLiterals`, the opt-out for a justification whose later
  steps cancel reason terms. Read before writing a justification that combines
  its own lines.
- [Abbreviating a reason to one extension variable](abbreviated-reasons.md) —
  `WithAbbreviatedReason` and `ProofLogger::AbbreviateReason`, the opt-in that
  lets a justification's temporary lines name one flag in place of a long
  reason; why the deletions are safe, the rules for opting in, and why it is
  opt-in (a smaller proof can check slower). Read before opting a constraint in.
- [SCP s-expression migration](scp_s_expr_migration.md) — how constraints expose
  themselves to the sub-constraint-proof (SCP) writer via `s_expr`, and the
  status of the per-constraint migration.
- [Workflow-2 / SCP chain testing](workflow2_testing.md) — the
  `glasgow_scp_solver` binary and the SCP chain test harness
  (`run_scp_chain.bash`, `scp_cases/`) for verifying constraint encodings
  against an external checker.
- [`BinPacking`: design and staging](bin-packing.md) — the working-design note
  for the `BinPacking` propagator (#148): the two forms (variable loads,
  constant capacities) that share one propagator, the staging plan, and the
  context for the extraction towards the unified path-DAG framework (#200).
  Also the opt-in Stage 4 cross-bin cardinality pass (#209): why per-bin GAC
  leaves joint infeasibilities behind, the one threshold-parameterised
  cutting-planes derivation that spans both the energy bound (no division)
  and pigeonhole (where the division is what unit propagation cannot do),
  why shaving needs nothing extra in the proof, the measured two-sided
  trade (4 485 search nodes to one and an 8.7–12× smaller proof where it
  bites, 17–24% of solve time where it does not, hence off by default), and the
  mutation that survives because VeriPB's own unit propagation re-derives
  the row.
- [Slack-based waking for linear inequalities](constraints/linear.md#slack-based-waking)
  (in the linear family document, since #1043) — waking
  `ReifiedLinearInequality` only when a *covering* subset of its terms moves,
  via the refined-watch API, instead of on every bound change of every term:
  the per-term potential, the margin that decides how many to watch, and what
  it is measured to be worth. Companion to
  [refined-triggers.md](refined-triggers.md).
- [`Knapsack`](knapsack.md) — `Knapsack`'s default per-call DP strategy
  (chosen for fastest proof verification) and its opt-in upfront-DAG
  strategy, `proof_strategy::Upfront` (#200), the *k*-coordinate generalisation of
  `BinPacking` Stage 3. Covers the `define_proof_model` /
  `install_initialiser` split, the paper-style reified scaffolding, the
  per-call proof chain, and the measured default-vs-opt-in trade-off.
- [Subset-sum strengthening](subset-sum-strengthening.md) — tightening a derived
  `Σ c_i x_i ≤ B` to the largest subset sum at most `B`, by Chvátal–Gomory
  rounding when the coefficients share a factor and by a layered dynamic
  programme otherwise. Covers why the two lines have the same solutions but not
  the same strength, the clause resolution that stands in for the case split
  unit propagation cannot do, and why a satisfiable test model and an `ia`
  content check are both needed to test it.
- [Strengthening a `Cumulative` by integrality](cumulative-strengthening.md) —
  Schulz's pre-solving rules as the `CumulativeStrengthening` presolver, posting
  the strengthened constraint in derived mode. Covers why the largest reachable
  load is the real capacity, why the tasks that fill the resource on their own
  have to be set aside from that sum and given the capacity as their height
  instead (which is both of Schulz's height rules arriving at the same place),
  why raising a coefficient in cutting planes is a loop rather than one
  division, why the rules are *time-table neutral* and how that turns into a
  soundness tripwire comparing solutions and recursion counts, the `ia` step
  that pins every row to the declared capacity (and is the only thing that
  catches a sound derivation of the wrong line), and why the deep-gap fixture
  everyone quotes cannot be a `Cumulative` instance.
- [Inferring `Disjunctive` constraints across resources](inferred-disjunctive.md) —
  the `InferredDisjunctive` presolver: conflict cliques spanning several posted
  Cumulatives, posted in derived mode. Covers why the cross-resource case is an
  inference no single Cumulative can make, the three-piece certificate (pairwise
  at-most-one out of a witnessing row, flag bridge, clique merge), why two-task
  cliques are never worth posting, the camouflage fixture the mutations need, and
  the measured proof size — which is the thing to fix before pointing this at a
  real instance.
- [Inferring `Cumulative` constraints by lifting cover inequalities](inferred-cumulative.md) —
  the `InferredCumulative` presolver: cover inequalities over one posted
  Cumulative's rows, lifted to non-unit coefficients and posted in derived mode.
  Covers why energy is the only thing a valid cut can buy (and why that makes it
  time-table neutral for a one-line reason), why lifting is run *forward* —
  arithmetic first, cut second — rather than by computing the largest valid
  coefficient and hunting for a derivation of it, the three shapes of `pol` the
  certificate takes and why non-unit coefficients need the third, how a cut is
  restricted to the tasks present at one time point when its heights cannot move,
  and the differential fixture that separates this from the capacity-one stage.
- [Certified makespan lower bounds from a `Cumulative`'s energy](certified-makespan-bounds.md) —
  turning the `L` those two presolvers report into a number the proof contains.
  Covers the window-energy argument under the objective's order literal, the two
  places the derived bound is *not* `L`, why the deadline step has to be a `pol`
  and cannot be a RUP (and so why a makespan is a variable with rows around it
  rather than a kind of variable), the three mutations VeriPB refuses and the
  fourth that cannot be caught, and the RCPSP bounds artefact.
- [Restarts, nogoods, and dom/wdeg weighting](restarts-nogoods-weighting.md) —
  the search-side machinery from issue #315: the restart loop and its
  `SearchResult` unwind signal, `RestartSchedule`, the `ConflictObserver`
  weighting seam and the dom/wdeg schemes, the `Nogoods` constraint
  (entailment-based 2WL), reduced-nld extraction, and the proof lifecycle
  (root-keeps-level-1, deep-first-unwind RUP for reduced clauses, `solx`-enabled
  enumeration). Read when touching restarts, nogoods, or branching heuristics.
- [Deleting solution clauses from a proof](solution-clause-deletion.md) — why the
  constraint VeriPB derives from a `solx` or a `soli` lands in its *core* set and
  stays there, what a deletion check needs before one can be taken away again
  (and why the check may only propagate over core, which is what forces every
  variable's encoding across too), how a backtrack clause is made to pay for the
  blocking clause below it, where the core/derived line is drawn and why it is
  drawn structurally rather than by need, and the measured cost against a 4x
  saving on a large enumeration. Read when touching solution logging, proof
  levels, or `ProofLevel::TopAndCore`.
- [Refined triggers](refined-triggers.md) — the per-literal watch mechanism that
  lets a propagator wake only when specific literals (`x = v`, `x >= k`, ...)
  become entailed, instead of on every change to a whole variable: the
  `RefinedWatchContext`, the watch index with fire/consume/restore-on-backtrack,
  the per-literal trigger masks, the backtrackable `watch_state` scratch (and why
  it is not `add_constraint_state`), and the two-watched-literal `Nogoods` client
  that motivated it. Read when touching the propagation-queue/watch internals or
  nogood propagation performance.
- [Connectivity: encoding and proofs](connectivity-proofs.md) — the design note
  for `Reachable` / `DReachable` (#637): why the stdlib's arithmetic distance
  labelling makes every connectivity inference un-RUPable (unit propagation
  cannot do the induction the infinite-descent argument needs), and why a
  breadth-first *unfolding* of the same idea makes all of them plain RUP —
  unit propagation over the levels is the search the propagator ran. Covers the
  encoding, the one-hot root row and why the root is a caller-supplied variable,
  the border-cut reasons, why the propagator is GAC (the removals plus the
  residual graph's cut vertices and bridges, which are exactly the other half,
  one Tarjan pass undirected and a search per candidate root directed) and how
  the tests check that, why a forcing made before search has decided the root
  costs a proof line per candidate root while one made after costs one line
  (measured, not assumed), the `Θ(nodes × (nodes + edges))` size that is the
  price, and the measured hitori comparison — 815 MB / 796 s of decomposition
  proof against 0.25 MB / 0.14 s. Also covers `Subgraph` and the tree-and-path family
  built on top (`Tree`, `DTree`, `Path`, `DPath`, and so `steiner`, `dsteiner`,
  `bounded_path`, `bounded_dpath` and `weighted_spanning_tree`): one reachability
  encoding plus counting rows rather than the stdlib's doubled edges and second
  spanning tree, why the `start = end` corner needs a row of its own, why the
  counting rows cannot be more child constraints (a role must name everything
  that varies, so a second linear child collides on `c[id]`), and why the family
  is deliberately not GAC. Finally covers `Dag` (#791), which is not connectivity
  but is this encoding with the root taken out — `lev[v][k]` is "a selected walk
  of exactly k edges ends here", acyclicity is "no walk of as many edges as there
  are nodes", and the level bound is exactly `|component| - 1` (measured: one
  fewer rejects valid DAGs). Records why only the input graph's strongly connected
  components need levels, why `Dag` is GAC for one reachability question per
  candidate edge where `Reachable` needed cut vertices and a case split (acyclicity
  is downward closed, so nothing is ever forced in), and the divergence between
  what MiniZinc documents `dag` to mean and what `fzn_dag` enforces — the
  decomposition omits `subgraph` on an edge's tail, so it has six solutions on a
  two-node graph where `Dag` has five and Chuffed has four.
- [SubCircuit: encoding and proofs](subcircuit-proof-logging.md) — the design
  note for `SubCircuit` (#788), behind MiniZinc's `subcircuit` and XCSP3-core's
  `<circuit>`: the position labelling, why the tour length can be a sum of
  literals rather than a variable, why off-tour nodes sit at position *zero*
  (which is what lets `pos >= 1` mean "on the tour" and moved the
  mutation-catching property into the plain enumeration test), and the anchored
  and unanchored shapes the encoding comes in — measured at half the position
  rows and around 30% fewer `.opb` bytes when an anchor is found, plus where one
  comes from and why the shift the mznlib redefinition used to do lost tpp's.
  Covers all three of Francis and Stuckey's algorithms and their certificates:
  `check`'s counting `pol` and the `|cycle|+1`-way split it needs unanchored, the
  evidence node `prevent` cannot do without, and the `scc` arm's two reachability
  walks — which are [connectivity-proofs.md](connectivity-proofs.md)'s un-RUPable
  infinite descent performed by hand, one layer of RUP lemmas at a time, because
  this constraint needs the arithmetic labelling for its counting and so cannot
  swap it for an unfolding the way `Reachable` did. Records what was measured to
  be load-bearing and what only looked it (both `pol`s in the forward walk were
  dead weight — unit propagation pins a position through the two halves of a step
  row), what the rules are honestly worth (certification is the win; reachability
  is two search nodes in 558; `scc` cuts nodes up to 35× and loses anyway, 14/27
  optimal-in-cap against 11/27, because the walk and not the rule is what costs —
  except on tpp, where it is free and buys nothing, which is unexplained and worth
  settling first), and F&S's four pruning rules that are
  not implemented. Read "Where the pruning was going" whatever else you skip: the
  redefinition's comprehension shift was throwing away every hole this propagator
  punched, because it crossed a bounds-consistent `int_lin_eq`, and fixing that
  took mario from 4/15 optimal to 9/15 — the same bug is in four more
  redefinitions (#803).
- [`ParitySystem`: GF(2) reasoning over a conjunction of XORs](parity-system.md) —
  the design and as-built note for issue #647: why a single `ParityOdd` is
  already GAC and all the remaining inference lives in the conjunction, the
  Gocht-Nordstrom slack form under which a Gaussian elimination step is one
  `pol`, and why it has to be *derived in-proof* from cake's accumulator chain
  rather than written into the `.opb` (a presolver has no `ProofModel`, and a
  row cake did not emit is not chain-portable). Records the per-step `red` pair
  and the five-line subproof that bridges the two encodings — linear, where the
  paper's CNF recovery is exponential, because our chain already *is* its
  partial-parity split — the §4.3 fold that makes every inference one `pol` plus
  one RUP whatever the size of the combination, and the two mutations that
  survive because they only remove slack the wrapping RUP replaces. Also covers
  `ParitySystemGathering`, the presolver that collects posted `ParityOdd` and
  Boolean `Equals` / `NotEquals` constraints into per-component systems, why a
  two-literal donor needs two RUP lines where a chain needs a `red` per step,
  the measured solution-and-recursion-count tripwire and the strength
  differentials that say the gathering buys anything at all, and the two API
  extensions it forced — a published naming *object* for a family of rows, and
  a `family` on `ProofFlagKey`, without which `v[id][1]` and `x[id][1]` had the
  same key. Read before touching `ParityOdd`'s encoding, whose rows the
  derivation cites.
- [`MinDistance`: encoding and proofs](min-distance-proofs.md) — the definitional
  OPB encoding for `min_distance(D, x, z)` (site-selection flags, per-site counts,
  pair clauses, and the min-attained ladder), the justification for each of the
  five propagation strengths, and the guarded counting derivation that certifies
  the conflict-matching upper bound — a worked example of riding a guard literal
  through an `all_different`-style at-most-one recurrence with an exact
  coefficient. Also records what was deliberately left out, and why.

- [Releasing gcspy](releasing-gcspy.md) — the procedure for cutting a `gcspy`
  (Python bindings) release to PyPI: where the version lives, what the CI
  workflow produces (portable sdist + best-effort macOS/manylinux wheels), why
  the C++23 compiler floor forces gcc-toolset inside the manylinux image and
  static-linked libstdc++, the step-by-step (bump → TestPyPI dry-run → tag), and
  the one-time PyPI Trusted Publishing setup that keeps the release
  maintainer-independent. Read when releasing the bindings or touching
  `.github/workflows/release-gcspy.yml`.

More documents will be added here as we build up coverage of other parts of
the codebase.

## Further reading

- Matthew McIlree, *Pseudo-Boolean Proof Logging for Constraint Propagation
  Algorithms*, PhD thesis, University of Glasgow, 2026.
  <https://theses.gla.ac.uk/86049/> — that is the exact title, and not "Proof
  Logging for Constraint Programming", which is the title of its chapter 3. The
  foundations most of the proof-logging documents here build on: the PB proof
  system and its rules (chapter 2, including Theorems 2.7–2.9 on binary sums,
  which several documents cite by number), the encoding procedure and proof
  logging framework (chapter 3), and justification procedures for individual
  propagators (§3.4 and chapters 4 onwards). Where a document here says
  "the thesis", this is it. §3.2 and §3.3 have been revised and extended in
  [literal-encodings.tex](literal-encodings.tex) to cover interval literals and
  views; the rest stands as written.
