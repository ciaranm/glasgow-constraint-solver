# Constraint family documents

One document per constraint family, and one per presolver under
[`../presolvers/`](../presolvers/), written to [`TEMPLATE.md`](TEMPLATE.md),
which is also where the conventions and the closed vocabularies live. Read it
before writing or auditing one of these. This file is the index: [the family
list](#the-family-list), which says what counts as a family, then a summary of
each [family document](#families) and each [presolver document](#presolvers).

`dev_docs/constraints.md`, one directory up, stays the generic "how to
implement a constraint" guide. These documents are about particular
constraints and do not restate it.

Every family in the list has its document, and so has every presolver. #871
is the tracker for the arc, including the method that produced the pilot and
the decisions it settled.

The point of the arc is not a complete set of documents. It is that by the time
the audit is done, the solver is in a good state to write the
proof-logging-for-CP paper: each family gets read carefully, its problems get
filed and fixed, and the document is the record of that pass. Expect the fixing
to outweigh the writing, and expect the document to need rewriting afterwards:
the pilot filed seven issues, six of the fixes landed, and bringing the
document back into line with them touched the rule catalogue, the robustness
section, both performance tables and every measured figure. A family document
is the record of a pass, so a pass that changes the code changes the document.

## The family list

The definition of "family", and so of which document covers which code. It
is authoritative: do not derive it from `ls`. Every candidate merge it once
listed has been settled, and each document's Relation to other families says
how. It moved here from [`TEMPLATE.md`](TEMPLATE.md) once every family was
written.

| Document | Covers | Notes |
|---|---|---|
| [`all_different.md`](all_different.md) | `all_different/` | GAC, BC and VC arms, `AllDifferentExcept`, `ExceptZero`, and `SymmetricAllDifferent`, which lives here and shares the encoding and the GAC propagator |
| [`all_equal.md`](all_equal.md) | `all_equal/` | One class, `AllEqual`; not merged with `equals`, which is the binary case and shares only the range-removal helper |
| [`arithmetic.md`](arithmetic.md) | `multiply/`, `divide_modulus/`, `plus_minus/`, `power/`, and the `plus.hh` / `minus.hh` / `divide.hh` / `modulus.hh` headers | One family over several directories; `arithmetic-proofs.md` stays, as its design note |
| [`abs.md`](abs.md) | `abs/` | The candidate merge into `arithmetic`, settled: separate. The view-proof gap that first kept it apart has closed; it shares no code or encoding with the product family |
| [`at_most_one.md`](at_most_one.md) | `at_most_one/` | `AtMostOne`, and `AtMostOneSmartTable`, whose engine is `smart_table`'s. Not merged with `counting`: the meaning of `Count` with a counter in `0..1`, but no shared code |
| [`bin_packing.md`](bin_packing.md) | `bin_packing/` | One class, `BinPacking`, in its two forms (variable loads, constant capacities), with its three stages: Stage 2 bounds, Stage 3 under `consistency::GAC` with the `PerCall` and `Upfront` proof strategies, and the opt-in Stage 4 (`bin_packing::Shaw`). The `Upfront` Stage 3 is a `k = 1` copy of `Knapsack`'s upfront diagram, documented here as a copy and cited to `knapsack.md` for what is identical; `PerCall` shares nothing with `Knapsack`'s. Not merged with `knapsack`: items are bin indices, one diagram per bin, no shared code. `bin-packing.md` and `decision-diagram-proof-strategies.md` stay as long notes; filed #1345 (XCSP3 condition-form wrong answers), #1347 (front-end refusals: MiniZinc out-of-range item domains, `var opt` over 1-based bins, negative loads, fixed by #1006; XCSP3 aborts), #1346 (Stage 3's missing commitment), #1349 (the constant-capacity Stage 3 waste, no change to the fixpoint) and #1348 (no load coherence); commented on #1340 and #1210 |
| [`circuit.md`](circuit.md) | `circuit/` | `Circuit` and `SubCircuit`, one document: they share the directory, the hint header and `all_different`'s value consistent pass and clique, and no propagator or position encoding. `subcircuit-proof-logging.md` stays as the long note. No shared code or encoding with `path`, `tree`, `dag`, `reachable` or `subgraph`, whose reachability proofs use `connectivity-proofs.md`'s unfolding instead of a labelling |
| [`counting.md`](counting.md) | `count/`, `among/`, `global_cardinality/`, `n_value/` | The candidate merge, settled: four classes (`Count`, `Among`, `NValue`, `GlobalCardinality` at `BC` and `GAC`), no shared propagation code and four encodings, so one document and no code merge |
| [`comparison.md`](comparison.md) | `comparison/` | Twelve classes over `ReifiedCompareLessThanOrMaybeEqual`; **not** merged with `equals` — same reified-dispatcher pattern, no shared code, separate encodings |
| [`equals.md`](equals.md) | `equals/` | The pilot. `Equals`, `NotEquals` and the four reified forms |
| [`cumulative.md`](cumulative.md) | `cumulative/` | `Cumulative` and its optional-task form, plus the runtime machinery the three scheduling presolvers install (`derived_cumulative`, `donor_view`, `propagate.hh`, the checkpoint recovery); `Disjunctive2D` runs the same propagator over its projections and is documented in `disjunctive_2d.md`; notes `cumulative-proof-logging.md`, `certified-makespan-bounds.md`, `rule-counters.md` stay |
| [`difference.md`](difference.md) | `difference/` | One class, `DifferenceConstraints`, and the runtime machinery `install_difference_propagator` installs for it and for the `difference_logic` presolver (root initialiser, incremental and from-scratch routes, root simplification), documented here whoever installs it; the presolver's detection and rewrite are `presolvers/difference_logic.md`'s. `difference-logic.md` stays as the long note, cross-referenced from both. Not merged with `comparison` or `linear`, whose rows are the per-edge spellings the presolver cites: no shared code. Filed #1371 (the shortest-path arithmetic of the incremental route and root simplification) and #1372 (`difference_graph.cc`'s Bellman-Ford bounds and cycle sums) |
| [`dag.md`](dag.md) | `dag/` | One class, `Dag`; shares `connectivity-proofs.md` with `reachable`, which stays as the long note. `reachable.md` owns the rooted unfolding and `dag.md` the rootless form. The `sgf`/`sgt` subgraph rows and the two subgraph rules are copied, not shared, between `Dag`, `Subgraph` and `Reachable`, and each family's document records its own copy |
| [`disjunctive.md`](disjunctive.md) | `disjunctive/` | `Disjunctive` only: `disjunctive_2d/` now has its own document, `disjunctive_2d.md`, split out because it is large. Note `disjunctive-proof-logging.md` stays as the long note, and this document describes `ComparatorNetwork` for both |
| [`disjunctive_2d.md`](disjunctive_2d.md) | `disjunctive_2d/` | `Disjunctive2D` (`diffn`), strict, non-strict and optional, with the cumulative relaxation (route B time-tabling, route A overload / edge-finding / TTEF), `cumulative_projection` and the projection donors; split from `disjunctive.md` because the relaxation is as large as the 1-D family. Note `disjunctive-proof-logging.md` ("2D non-overlap") stays as the long note. `Cumulative`'s propagator, run on each projection, is documented in `cumulative.md`; `ComparatorNetwork` in `disjunctive.md` |
| [`element.md`](element.md) | `element/` | `Element`, `Element2D` |
| [`in.md`](in.md) | `in/` | One class over constants and variable candidates; also the machinery behind every `create_integer_variable(vector)`. `range_literals_spec.md` stays the range-literal reference |
| [`increasing.md`](increasing.md) | `increasing/` | `Increasing`, `StrictlyIncreasing`, `Decreasing` and `StrictlyDecreasing` over one `IncreasingChain`. Not merged with `comparison`: the same row and theorem, no shared code |
| [`inverse.md`](inverse.md) | `inverse/` | One class; its propagator runs `all_different`'s generalised arc consistent algorithm on one array, and is documented there as well |
| [`knapsack.md`](knapsack.md) | `knapsack/` | One class, `Knapsack`, with two proof strategies over one OPB: `PerCall` (default; Demirović et al.'s per-call diagram) and `Upfront` (`knapsack_upfront.{hh,cc}`, the static diagram at `Top`). Shares no code: `BinPacking`'s upfront diagram is a `k = 1` copy, and `subset_sum_strengthening` is not this family's (its callers are `cumulative` and the `cumulative_strengthening` presolver). `knapsack.md` and `decision-diagram-proof-strategies.md` stay as long notes; filed #1337 (negative values from the front ends; MiniZinc's fixed by #1006), #1340 (the quadratic interior pass), #1334 (unchecked row lengths; fixed by #1447) and #1341 (the `multi-knapsack` root); commented on #1229 (at `AssertionLevel::Off`, reachable from MiniZinc) and #1070 |
| [`lex.md`](lex.md) | `lex/`, `lex_smart_table.hh` | The twelve named `Lex*` forms over `LexCompareGreaterThanOrMaybeEqual`, and `LexSmartTable`, whose engine is `smart_table`'s |
| [`linear.md`](linear.md) | `linear/` | Note `linear-slack-waking.md` is folded into its Developer commentary (#1043); `subset-sum-strengthening.md` is not this family's (an `innards/proofs` helper for `cumulative` and the `cumulative_strengthening` presolver; `knapsack` does not use it) |
| [`logical.md`](logical.md) | `logical/` | `And`, `Or`, `AndIf`, `OrIf` over one template and two propagators, the scan and, for a long clause, the watched clause |
| [`mdd.md`](mdd.md) | `mdd/` | One class, `MDD`. Not merged with `regular`: `mdd.cc` carries its own copy of `Regular`'s graph code (`MDDGraph`, `DeadCache`, the degree cascade) with per-layer node sets, and shares no helper, hint or encoding row with it; #200 is the unification. `decision-diagram-proof-strategies.md` stays as the long note shared with `regular`, `knapsack` and `bin_packing`; this document describes only `MDD`'s upfront use of it |
| [`min_distance.md`](min_distance.md) | `min_distance/` | `MinDistance` and its five propagation modes; `min-distance-proofs.md` stays as the long note |
| [`min_max.md`](min_max.md) | `min_max/` | `ArrayMin`, `ArrayMax`, `Min` and `Max` over one `ArrayMinMax`; `Min` and `Max` are its two-entry case |
| [`nogoods.md`](nogoods.md) | `nogoods/` | Search machinery rather than a posted constraint: the learned-nogood store that `solve_with` installs when restarts are on, its two propagators (scan and refined two-watched-literal), and the reduced nld-nogoods the restart unwind records and `emit_learned_nogood` derives in the proof. Reachable as a public class and through the `.scp` reader, which the document records without endorsing; what other uses would need is under its Known limitations and Next steps. Not a candidate merge with `logical` or `table`: it shares no code with them, though their watched clauses are copies of the same scheme (#131). `restarts-nogoods-weighting.md` and `refined-triggers.md` stay as long notes; filed: the optimisation catch-up's late arming (#1390), a restart scale of 0 (#1391), the refined propagator's missing `scope_only` under dom/wdeg (#1392), a user-grown store (#1393), and the refined-watch undo cost (#1394) |
| [`parity.md`](parity.md) | `parity/` | `ParityOdd`, and the GF(2) system propagator in `gf2_system.{hh,cc}` that the `parity_system_gathering` presolver installs; note `parity-system.md` |
| [`path.md`](path.md) | `path/` | `Path` and `DPath`, posted as a `Reachable` / `DReachable` child plus a `LinearEquality` child plus their own degree and endpoint rows. The rows and their propagator are `innards/graph_rules`, shared with `DTree` and catalogued here; `tree.md` owns `DTree`'s use of it. The child's rules and the unfolding are in `reachable.md`. Nothing is shared with `circuit`. `connectivity-proofs.md` stays as the long note |
| [`reachable.md`](reachable.md) | `reachable/` | `Reachable` and `DReachable`, which `connected` / `dconnected` reach through the stdlib and `Tree` / `Path` post as a child; owns the unfolding encoding, the propagator and its forcing. `connectivity-proofs.md` stays, shared with `dag`; `Reachable`, `Subgraph` and `Dag` each carry their own copy of the subgraph rows and rules, and each document records its own; filed #1305, #1312, #1316 |
| [`regular.md`](regular.md) | `regular/` | `Regular`, with its three proof strategies (`Upfront`, the default; `PerCall`, `RegularLegacy`; `Bacchus`, `RegularBacchus`), `canonical_run` (#1266) and the regex front end (`regex.{cc,hh}`), one document: one public class, one propagator in three copies, one encoding. `regular.md` and `decision-diagram-proof-strategies.md` stay as long notes; the latter is shared with `mdd`, `knapsack` and `bin_packing`, and each document describes its own strategies. No code shared with `mdd`, which carries its own copy of the graph maintenance (with the same per-node copy, stale-key and recursive-cascade defects, #1338, #1339 and #1351, each filed for both); `recover_am1_from_pairs`, which the canonical run calls, is documented in its header, and no family document owns it |
| [`seq_precede_chain.md`](seq_precede_chain.md) | `seq_precede_chain/` | Delegates to `value_precede` after a clamp; this document covers the clamp and the delegation |
| [`smart_table.md`](smart_table.md) | `smart_table/` | `SmartTable`, and the engine under `LexSmartTable` and `AtMostOneSmartTable`. The candidate merge with `table`, settled: separate. No shared code; since #1202 both give each row a proof flag reified both ways under an at-least-one, but `SmartTable`'s entries are constraints with flags of their own, where `Table`'s are equality literals |
| [`sort.md`](sort.md) | `sort/` | `Sort`, `ArgSort`; `sortedness.md` stays as the long note |
| [`subgraph.md`](subgraph.md) | `subgraph/` | One class, `Subgraph`. Not merged with `reachable` or `dag`: they carry copies of its two rows and its two rules under their own IDs and hints, and none of them calls it |
| [`table.md`](table.md) | `table/`, `extensional_utils.{hh,cc}` | `Table`, `NegativeTable`, and the extensional propagator that `AutoTable` and the tabulated constraints also run. Not merged with `smart_table`; see its row |
| [`tree.md`](tree.md) | `tree/` | `Tree` and `DTree`; a `Reachable` child, a `LinearEquality` count and, for `DTree`, in-degree rows through `innards/graph_rules`, shared with `path`. Not merged with `reachable` (own `.scp` term, count, rows and hint) or `path` (shares only `graph_rules`); no shared code with `dag` or `circuit` (`dag` copies the two subgraph rows per edge; its unfolding is its own). `connectivity-proofs.md` stays as the long note |
| [`value_precede.md`](value_precede.md) | `value_precede/` | `ValuePrecede`, for a pair or a chain; `seq_precede_chain` installs it |

Not families, and getting no document: `gcs/constraints/innards/` (shared
helpers — documented where they are used, or in `constraints.md`).

Presolvers, one document each under `dev_docs/presolvers/`: `auto_table`,
`cumulative_strengthening`, `difference_logic`, `inferred_cumulative`,
`inferred_disjunctive`, `parity_system_gathering`. Existing notes:
`cumulative-strengthening.md`, `inferred-cumulative.md`,
`inferred-disjunctive.md`, the presolver half of `difference-logic.md`, and the
gathering half of `parity-system.md`. What each one installs, and which family
document owns that machinery, is the table under [The presolver
variant](TEMPLATE.md#the-presolver-variant).

## Families

- [`equals.md`](equals.md) — `Equals`, `NotEquals` and the four reified forms:
  one class and one propagator behind six posted constraints, a definitional
  bit-sum OPB encoding that stays logarithmic in domain width, nine inference
  rules under three wire hints, and the busiest propagator in the solver on
  clique-encoded models (71% of calls, 18% of propagation time). The pilot for
  this template, and the only family so far with **four** audit dates: the
  first pass filed seven issues, six are fixed, and four of the fixes changed
  what the document says rather than only what the code does. The third pass is
  where a rule was **deleted** — #904 gave views their own range literals and
  the per-value fallback rule had nothing left to cover for — and it is the
  family whose interesting answer to `consistency::Auto` is about `NotEquals`:
  a disequality clique keeps nobody's interior pruning alive, where a real
  `AllDifferent` over the same variables does. The fourth pass records #1088,
  which made `NotEquals(x, x)` a root contradiction rather than a
  construction-time throw.
- [`comparison.md`](comparison.md) — `LessThan`, `LessThanEqual`, their
  `Greater*` mirrors and their eight reified forms: twelve posted constraints
  over one propagator whose whole vocabulary is bounds, so one definitional OPB
  row, **no proof flags and no view detour anywhere**, eight inference rules
  each a single RUP, and 11.8% of its own proof. From MiniZinc it is reached
  mostly through the reader's recovery of a two-term unit-coefficient
  `int_lin_le` as `LessThanEqual` (`8c6cb43d`), which is also how every edge
  the difference-logic presolver lifts from MiniZinc arrives. XCSP3's peephole
  posts a top-level binary ordering as a two-term linear inequality instead, so
  from there it is reached through reified orderings, conditions on a count, an
  nValues, a bin load, a knapsack total or an extremum, `circuit`'s tour-size
  bound, and orderings the peephole declines. The document called the family
  nearly unreachable from both front ends until the difference audits, which
  was wrong when written. The audit's two findings are both fixed — a reason
  assembled on every call whether or not anything reads it, 43% of the cycles
  on a family-dominated benchmark (#907 → #916),
  and two reification kinds that threw from `s_expr()` leaving a truncated
  `.scp` behind (#908 → #915). It is also the family that makes
  `consistency::Auto` pay: everything it reads is a bound, so **holes affect
  nothing here**, and a comparison in a model is not a reason for anybody
  else's interior pruning to stay on. Its third pass records #1088, which made
  `LessThan(x, x)` a root contradiction rather than a construction-time
  throw.
- [`element.md`](element.md) — `Element`, `Element2D` and their constant-array
  forms: four posted classes over one templated implementation and **four**
  propagators, and the first family in the arc that is not binary. One
  half-reified equality **per array cell**, so its encoding is linear in the
  array and the slowest proof to verify in the curated set is its; the first with
  a real option (`with_consistency`), the first to claim idempotence, the first
  whose propagators are not all GAC, and the only one whose dominant wire hint
  belongs to another family — 93% of the assertions it is responsible for
  arrive labelled `equals`, because it reuses `enforce_equality`. Two of its
  six rules are published justification procedures and three are ours, rule 1
  since #929 put its certificate over runs. It is also
  **the first and so far only client of optional interior pruning**: under
  `consistency::Auto` its two result propagators are installed as a pair and
  the solver decides, once and per model, whether anything could observe the
  interior values the generalised arc consistent arm removes. Read it for the
  two promises a pair makes and for the shapes where they do not hold.
- [`all_different.md`](all_different.md) — `AllDifferent` at three consistency
  levels, `AllDifferentExcept` and `SymmetricAllDifferent`: one clique encoding,
  nine rules, and the thesis's own Hall set procedures (JP 3.16, 3.17) behind the
  generalised arc consistent arm. The family whose code is most widely
  shared — `Inverse`, `ArgSort`, `Circuit` and `SubCircuit` run its
  propagators —
  and the counterexample for `consistency::Auto`: a bounds consistent arm that
  cannot be paired, because a hole in one variable moves another's bound. The
  audit's headline is in the front end: MiniZinc's `symmetric_all_different`,
  and by the same sweep `inverse` and `arg_sort`, give wrong answers on arrays
  not indexed from 1, and the wrong `UNSATISFIABLE` verifies through the whole
  `cake_pb_cp` chain.
- [`counting.md`](counting.md) — `Count`, `Among`, `NValue` and
  `GlobalCardinality`, four directories and one document. The family list's
  candidate merge is settled as four classes with no shared propagation code
  and four encodings, three of them fixed by `cake_pb_cp`. The one thing to
  read it for is how they relate. `Count` with a constant value of interest is
  the counting constraint the MiniZinc Challenge models use: 1,464 of 1,816
  posts, and `Among` appears in none. It finds the same solutions as a
  one-value `GlobalCardinality`, which explores 1.4 to 3.7 times as many nodes
  per second, so the specialised constraint is the slow one (#1029).
  `GlobalCardinality`'s default bounds arm is likewise slower than its flow arm
  on covers of several values, by up to 3.6 times on real models at equal node
  counts and two orders of magnitude on a synthetic large cover, but its proofs
  have about an eighth as many lines (#1028); on a one-value cover it is the
  faster. The audit's headline is a
  wrong answer: the flow arm binary-searched a cover only the bounds arm
  sorted, so an open constraint with an unsorted cover lost solutions (#1026,
  fixed by #1030). Thirty rules, all justified, two of them unreachable. Five
  proof bugs found since, all at shapes the audit's tests did not post, are
  fixed: a constant in `GlobalCardinality`'s array (#1046, found by the
  `inverse` audit; #1187), aliasing in `GlobalCardinality` and `Count` (#1191,
  #1197, #1201) and a view registered by a later constraint (#1200).
  Re-audited 2026-10-08. Two bugs found after that are fixed: `Count` with `n`
  and `y` one variable could lose solutions (#1304, fixed by #1364), and
  `Among` with `n` among its positions could write proofs VeriPB rejected
  (#1308, fixed by #1365).
- [`linear.md`](linear.md) — `LinearEquality`, `LinearNotEquals`,
  `LinearLessThanEqual`, `LinearGreaterThanEqual` and their reified forms:
  twelve named classes over two base classes and one bound sweep, and the
  family that reaches the most models (250 of 298). Its vocabulary is bounds,
  so one sweep costs terms, never width, but an equality can need a number of
  sweeps linear in the width to reach its fixpoint (#1091), and it reaches only
  `bounds(R)`. Bound pushes used to name every term's bound, trivial ones
  included, so a 0.92 s `shortest_path` search wrote 15 GB (#1035); since
  #1055 they leave out bounds the bits imply or a pin states (or, above
  `Links`, would), and that proof is 617 MB. Three wrong answers, all at the
  edges and none in the propagator,
  all now fixed: an XCSP3 `sum ≠` translation whose wrong `UNSATISFIABLE`
  verified (#1032), constant-condition `If` forms (#1033), and a `gcspy`
  binding posting `≤` for `≥` (#1036). Its inequality's bound pushes were the
  first unhinted assertions any family document recorded. The stateless
  and incremental sweeps find the same solutions and each wins by up to 3×
  somewhere; the default loses 2.2× on one model to per-node heap copies of its
  fold state (#1034).
- [`inverse.md`](inverse.md) — `Inverse`: one class, one propagator that
  channels between two arrays and then runs `all_different`'s generalised arc
  consistent algorithm on one of them, which is `GAC` on the pair whenever every
  position is a different variable. So nearly a third of its assertions arrive
  named for `all_different`, and its Hall proofs derive each pairwise
  at-most-one through two channelling rows rather than reading it from a clique.
  Where it is the cost (`black-hole`) it searches the same number of nodes as
  Gecode, to the same first solution, and is 8–10 times slower, because every
  call rescans every pair (#1048). Re-audited 2026-09-25 after its two other
  issues were fixed. It builds its at-most-ones lazily now, where it used to
  write every value's at the root (#1049 → #1089). It answers a repeated
  variable with a root contradiction instead of an error, and it takes XCSP3's
  one-directional `channel` as an injection form with a Hall-set rule of its own,
  which `cake_pb_cp` cannot check (#1047 → #1088). Checking how it called a
  shared helper found a proof bug in `GlobalCardinality`: a constant in the
  array made its proofs abort or fail (#1046, fixed by #1187).
- [`abs.md`](abs.md) — `Abs`: one class, nine rules, one `pol` shape.
  Re-audited 2026-09-25, after all three of its issues were fixed. Its
  propagator is generalised arc consistent in a single call, and since #1076
  claims it: 18–21% on `celar`, where `Abs` is the largest share of the
  propagation. The encoding is the thesis's; the negative branch is a sum, not
  a difference, so its proofs resolve by `pol` rather than Theorem 2.9's RUP.
  A constant `v2` used to cost time and proof lines in proportion to the
  constant, 30% of `celar`'s proof; since #1080 its runs are plain RUP, at 86
  lines for any constant. Its audit also found the test harness's
  idempotence-claim checker off in 100 lanes (#1056, fixed by #1086). A
  constant operand, `v1` or `v2`, still fails the strict `opbdiff` oracle, in
  two different ways (#1101). Not merged into `arithmetic`: no shared code.
- [`logical.md`](logical.md) — `And`, `Or`, `AndIf` and `OrIf`: four classes
  over one template and two propagators, and after `equals` and `linear` the
  most posted family in the corpus (`bool_clause` alone is 391,679 posts in
  155 models). Every inference is one RUP against one of cake's two rows. The
  audit's one issue is fixed. Its scan did not disable a satisfied clause that
  still had two undecided literals, so one 2,774-literal clause was three
  quarters of `network_50_cstr`'s propagation (#1060). Since #1105 the scan
  stops at a satisfying literal if it meets one before a second undecided
  literal, and a clause of 128 literals or more watches two of them; that
  clause is now 0.03%. Three times as fast as Gecode on `grid-colouring`, in
  the same sitting. The half-reified forms reach
  only CPMpy and the `.scp`, and chain through cake (#1100).
- [`parity.md`](parity.md) — `ParityOdd`, and the certified GF(2) system that
  `ParitySystem` and the `parity_system_gathering` presolver run over many XORs.
  No front end reaches the system (#983). On the one corpus model where parity
  dominates, `parity-learning`, gathering prunes nothing and costs four times as
  much: at every node, unit propagation has already done all elimination could.
  `ParityOdd` alone matches Gecode's node count and is 7.4 times slower.
- [`arithmetic.md`](arithmetic.md) — `Plus`, `Minus`, `Multiply`, `Power`,
  `Divide` and `Modulus`: six classes over four directories. `Plus` / `Minus`
  are GAC over interval lists by default; the other four are cake's
  bit-product encoding, every bound justified through the grid by McIlree's
  Chapter 7. `Multiply` costs under a microsecond a call and is rarely the
  bottleneck, but its derivations are over half of a proof's lines. Four
  findings: `Modulus`'s hints-only proofs fail the solution check (#1067),
  `Divide` could not prune a sign-open quotient (#1065, fixed by #1081), an
  aliased `Plus` converges one value per pass (#1068), and large operands
  overflowed rather than saturating (#1064, fixed by #1079; with proofs on,
  the encoding still stops at 62 bits). Re-audited 2026-09-25 (which also
  corrected the product's strength on `z` from `bounds(Z)` to `bounds(R)`)
  and 2026-10-08. Its audit also found the engine's per-node state copy
  costing 58% of `stable-goods` in page faults (#1063), since fixed by #1113.
- [`table.md`](table.md) — `Table` and `NegativeTable`, and
  `propagate_extensional`, the helper that also propagates the `AutoTable`
  presolver's tables and the tabulated arithmetic and linear constraints.
  `Table` is generalised arc consistent and certified by the thesis's JP 3.3
  and 3.4. It runs a live set or, when `table::Auto` judges it worth it, a
  compact table. Its search is 1.1–1.3× Gecode's on Crossword and 1.4–4.2× on
  a synthetic matrix. End to end it is ahead on six of nine Renault
  instances, where Gecode's time goes on posting the model. `NegativeTable` watches two literals per forbidden
  tuple and is not generalised arc consistent. The audit's headline was a
  proof failure: a table whose rows overlap, which MiniZinc and XCSP3 both
  allow and `yumi-static` posts, wrote proofs VeriPB rejected at the solution
  line, because GCS only half-reified each tuple's selector value. #1202 fixed
  it by taking `cake_pb_cp`'s encoding, a proof flag per tuple reified both
  ways under an at-least-one; and since #1215 a tuple value outside the
  solver's integer range is refused at construction. The width trim that makes a
  wide domain cheap runs too late on two paths, and never runs on a column
  where a tuple has a wildcard, whose domain is then walked on every call
  while a wildcard row is live. A fully justified proof of an
  arity-5 benchmark takes about 800 times its solve to check. Not merged with
  `smart_table`: no shared code, and different entries.
- [`smart_table.md`](smart_table.md) — `SmartTable`: Mairy, Deville and
  Lecoutre's smart table, the engine under `LexSmartTable` and
  `AtMostOneSmartTable`, with McIlree and McCreesh's proof logging. No front end
  posts it; the `.scp` is its only way in from a file. It is generalised arc
  consistent, which a brute-force check over 5,000 random tables with views,
  holes and repeated variables confirms at every node. Each removal is a RUP
  per row after a lemma per tree-filtering step, and dropping those lemmas makes
  VeriPB refuse the thesis's Example 4.3. The audit's headline is the hints-only
  mode: at the `Definitions`, `Links` and `Inferences` levels every removal is
  asserted as a bare unit clause with no reason, and on one enumeration 184 of
  194 are contradicted by later solutions in the same proof. `Circuit` has the
  same defect from the same change. Also: until #1120 (fixed by #1446), the
  default short reasons defined a flag on every call, taking one
  enumeration's checking time from 0.8 s to 15.9 s (1.1 s with the flag
  made only when needed). At equal recursion and solution counts it is 8–23 times
  slower than the native
  `Lex` and `AtMostOne`, about half of it in allocation, hash lookups and map
  helpers. Not merged with
  `table`: no shared code, and different entries.
- [`increasing.md`](increasing.md) — `Increasing`, `StrictlyIncreasing`,
  `Decreasing` and `StrictlyDecreasing`: four classes over one chain of
  comparisons and one two-sweep propagator, generalised arc consistent on
  distinct variables, holes included, and bounds-only, so holes affect nothing
  here. Each inference is one RUP by JP 3.2, and the family is 2 to 6% of its
  own enumeration proofs. Enumerating the same solutions under a different
  branching scheme, it takes 2.5 to 2.7 times Gecode's chain propagator's
  time, and about 10% less than the `n − 1`
  `LessThan`s it replaces. Findings: a chain that repeats a variable in an
  impossible order, such as `StrictlyIncreasing{x, x}`, is noticed only after
  up to W/2 calls on a domain of width W, where `LessThan(x, x)` has
  contradicted at once since #1088; and a repeat through an opposite-sign view
  is not even `bounds(Z)`. MiniZinc's int `decreasing` and
  `strictly_decreasing` never reached it, and all three `fzn_*decreasing*`
  files were dead, until #1178 routed them through `increasing` over the
  reversed array. Not merged with `comparison`: the same row and theorem, but
  no shared code.
- [`value_precede.md`](value_precede.md) — `ValuePrecede`, a value chain
  whose each value first appears before the next: one propagator per
  consecutive pair over a first-occurrence encoding linear in the array per
  chain value (quadratic until #1416), which matches `cake_pb_cp`'s label for
  label once cake makes the same change (#1413). Each pair runs
  Law and Lee's algorithm, so it is GAC over distinct variables; until #1145
  the forcing half was missing, and a backwards enumeration of
  restricted-growth strings met 247,823 failures where Gecode's `precede` has
  none, at 8.0 times the time. A chain is propagated pair by pair. Each
  inference's reason is the earlier positions' `≠ s` literals, and its proof
  is a helper line and a RUP, by a procedure of our own through three of the
  thesis's theorems.
- [`seq_precede_chain.md`](seq_precede_chain.md) — `SeqPrecedeChain`, the
  chain `1, 2, 3, …` over positions: it clamps any variable whose declared
  bound exceeds the array length and installs a `ValuePrecede`, so it inherits
  that document's strength and costs, and is weaker again because the chain is
  propagated pair by pair. The clamp row is part of the encoding's definition,
  since the chain stops at the array length; `cake_pb_cp` writes one for every
  position. Everything is independent of width, because the chain is capped,
  checked by full enumerations up to `2⁶⁰ − 1`, the widest declared domain
  since #1214. The encoding is `Θ(n²)` rows
  and `Θ(n³)` terms. Its class comment misstates the semantics, and MiniZinc's
  standard library wrongly rejects an all-negative array.
- [`lex.md`](lex.md) — the twelve `LexGreaterThan`, `LexGreaterEqual`,
  `LexLessThan` and `LexLessThanEqual` forms, plain, `If` and `Iff`, over one
  Frisch et al. propagator with a flag-per-position encoding matching
  `cake_pb_cp`'s; and `LexSmartTable`, a benchmarking reference. Generalised arc
  consistent on distinct variables, holes and unequal lengths included, at 4.2
  to 4.8 times Gecode's time on the same tree, node for node. The headline is
  the cost of
  a call: it materialised a whole-scope reason on every call until #1141
  deferred it, which proves `mqueens` 2014 optimal on the identical tree in a
  quarter of the time. Also: its proofs are quadratic in the
  array per inference, 654 MB for 211 inferences at 200; repeated variables,
  which lex-leader symmetry breaking produces in seven corpus models, lose
  generalised arc consistency, except, since #1143's first step, where a variable
  only repeats at the same position of both arrays (which used to take W/2 calls
  to fail);
  and the reified detection is incomplete. Fixed since the audit: under the general constructor's `NotIf`
  a correct inference was justified under the wrong half of the condition
  (VeriPB rejected 50 of 160 random proofs; #1179), and `LexSmartTable`
  ignored the lengths, losing solutions when the first array was the longer
  (#1183).
- [`sort.md`](sort.md) — `Sort` and `ArgSort`: the Mehlhorn–Thiel propagator
  over `cake_pb_cp`'s stable-rank encoding, with every inference certified,
  Hall-interval ones included, by a pigeonhole on the rank line;
  [`sortedness.md`](../sortedness.md) stays as the long note. `Sort` is
  `bounds(Z)` on both arrays over distinct variables (GAC is NP-hard) and 2.9
  to 3.2 times Gecode's `sorted`; `ArgSort` is not `bounds(Z)` on `x` or `p`.
  No corpus model posts either. Findings:
  - with proofs off `Sort` ran its proof's `O(n³)` Hall search, which made a
    Hall-heavy benchmark 32 times slower at `n = 100`, until #1140 ran it only
    with proofs on, and in `O(n²)`;
  - `ArgSort`'s rank propagator is up to cubic per call, and walks an
    element's domain value by value to find a proof-only threshold when ties
    leave a hole, 5.5 s at width 10⁹, where no current guard can see it;
  - the proof costs `Θ(n³)` lines at the root, 118 s to check at `n = 80`, plus
    `Θ(n²)` lines per order-statistic inference.
- [`all_equal.md`](all_equal.md) — `AllEqual`: one propagator that intersects
  every domain in a call, bounds first and then holes, over a chain of
  consecutive-pair equalities matching `cake_pb_cp`'s label for label. It is
  generalised arc consistent on distinct variables, holes and views included,
  and holes affect every variable. The audit's headline, wrong answers, is
  fixed by #1180: the propagator disabled itself when `vars[0]` was
  single-valued after its own pruning, but `vars[0]` could become fixed during
  the call while another position was left unequal to it, so
  `AllEqual{x, y}` with `x ∈ {1, 3}`, `y ∈ {2, 4}` reported `(3, 2)`, from
  the C++ API, the `.scp` reader, XCSP3 and, under search, MiniZinc; it now
  disables only when the entry bounds meet. A same-sign repeat with offsets
  (`{x, x + 1}`) takes W/2 calls to fail, and an opposite-sign one is
  not `bounds(Z)`; both need a view, which only the C++ API can post. On an
  identical enumeration it makes 4.0 to 15.0 times fewer calls than the
  `n − 1` `Equals` it replaces, but is no faster, and takes 4.6 to 10.5 times
  Gecode's time. Bounds and values are one RUP each, a removed interval three;
  a bound moved across more than one equality is checked, not argued.
- [`at_most_one.md`](at_most_one.md) — `AtMostOne`, at most one position of an
  array equals a value that may itself be a variable, and
  `AtMostOneSmartTable`, its `SmartTable` baseline. Generalised arc consistent
  on distinct variables, holes and views included, by two rules that read only
  which variables are fixed; not even `bounds(Z)` on repeated ones. Only the
  C++ API and the `.scp` reader reach it: MiniZinc and XCSP3 post `Count`,
  which on the same search tree (same recursions, no failures) takes 1.5 to
  1.8 times its time and writes 1.8 times its proof lines. Findings, each with
  a tested patch: while the value
  variable was unfixed every call walked its whole domain, about 0.4 s a call at
  10⁷ values, until #1155 collected the fixed values instead, `O(n log n)`;
  its `on_change` triggers declared every variable's holes relevant, though
  none is, until #1156 made them `on_instantiated`; every reason was the
  whole scope where two literals suffice, until #1157; and its
  encoding is `Count`'s from before `Count` was conformed to `cake_pb_cp`. Not
  merged with `counting`: no shared code, and it is the cheaper special case.
- [`in.md`](in.md) — `In`: a variable equals one of a list of constants or
  one of a list of variables, over `cake_pb_cp`'s at-least-one and flag-triple
  encoding, matched label for label. Generalised arc consistent on distinct
  variables, holes and views included, with every inference certified by our
  own derivations (guarded bound lemmas carry a range across a selected
  equality); interval-shaped throughout since #874. Gecode's `member` never
  prunes a candidate once posted; enumerating the same solutions without
  failures, under different branching, GCS takes 3.3 to 3.7 times its time.
  Every listed domain from C++ and XCSP3 is an `In`, and so
  is Python's `post_in`, which is where the findings are: carving `K` values
  cost Θ(K²) in the state layer's interval scans until #1160 (fixed by #1435,
  a binary search: 12.1 s at 10⁵ before, 0.021 s after); and, until #1161 (fixed by #1443), the posted `In`
  stayed live after its only useful call, idle on real instances (262,179
  calls on XCSP3's `Dubois-015`, 1.6 million on the `all_equal` benchmark,
  whose time falls 27% with the fix), and its trigger marked the variable's
  holes as observed, which kept other constraints' optional interior pruning
  on. Also: repeated or aliased
  candidates lose `bounds(Z)` and can take W/2 calls to fail; step 1 was
  quadratic in interval counts (#1162, fixed by #1444); and XCSP3's
  index-free `element` was unsupported until #1434 mapped it onto `In`
  (#1164). Since #1215 a constant outside the solver's integer range is
  refused at construction, so the 64-bit overflow the audit found with proofs
  on can no longer be reached.
- [`min_max.md`](min_max.md) — `ArrayMin`, `ArrayMax`, `Min` and `Max`: one
  propagator over a selector-per-entry encoding that matches `cake_pb_cp`'s row
  for row, though unlabelled and in another order. It is generalised arc
  consistent on distinct variables, holes included, but only because of a
  final per-value pass over the array that costs the width of the domains on
  every call. Without that pass the rules are already GAC on interval domains
  and `bounds(D)` with holes, almost exactly where Gecode's domain-consistent
  maximum stops.
  Because of the pass, three MiniZinc Challenge models make no progress in a
  minute, one overshoots its time limit by 44 s, and the audit row stays
  `KnownTrip`. Enumerating the same solutions as Gecode, under different
  branching, it takes 12 to 15 times Gecode's time. Other findings:
  - plainly repeated variables fall below `bounds(Z)`;
  - the single-support rule's reason and proof are per value of the result.

  Fixed since the audit, by #1181: a result that shares a variable with an
  entry through a view (only the C++ API and `gcspy` can post a harmful one)
  made it throw "missing support" instead of failing, and occasionally write
  a proof VeriPB rejected; it now fails in place and verifies.
- [`min_distance.md`](min_distance.md) — `MinDistance`, the smallest distance
  between any two of `p` selected sites, from Lagerkvist's p-dispersion
  propagators: one definitional encoding with a min-attained ladder, and five
  propagation modes from a checker to the conflict-matching bound, every
  inference certified (the matching bound's proof over positions declared
  wider than 100 values was fixed by #1362, for #1224);
  [`min-distance-proofs.md`](../min-distance-proofs.md)
  stays as the long note. Library and `.scp` only; it chains through
  `cake_pb_cp`, strictly, since #1417. Partial by design: forward checking or pairwise arc consistency on
  the sites, upper bounds only on `z`, whose lower bound nothing raises before
  every position is fixed. Findings: with proofs, building the ladder scans
  every site pair once per distinct distance, 26 s at 600 sites against 9 ms
  without; the matching bound concluded `z ≤ t − 1` where its own certificate,
  guarded one distance lower, proves `z ≤ t*`, until #1170, which cuts the
  tree by 26 to 52% on 20-site random instances with six positions and by up
  to 58% with eight; and its assertions carry no hint. Distances near `2⁶³` crashed the
  proof model when `z` could be negative, and through an offset view on `z`
  the propagators too; since #1215 and #1214 such distances and offsets are
  refused at construction.
- [`cumulative.md`](cumulative.md) — `Cumulative`, over optional tasks and
  variable lengths, heights and capacity. This is the largest family and the
  most heavily certified. One propagator carries the whole rule ladder:
  time-tabling, the overload check and its profile, elastic and knapsack
  strengthenings, edge-finding with its time-table and energetic forms, and
  not-first / not-last in our detection and the published one. Every
  inference is proved, under the one shipped encoding: start-checkpoint,
  `6n(n − 1) + n` rows and no time point in the model. The per-time capacity
  rows every rule but the time-table run steps argues over are recovered
  inside the proof the first time something cites them, since #1290 mostly
  by a quadratic chain step from the row below. The same propagator runs the
  derived Cumulatives that three presolvers install, and each axis of a
  `Disjunctive2D`, so this document also covers that runtime machinery.
  [`cumulative-proof-logging.md`](../cumulative-proof-logging.md) stays as the
  long note. Re-audited 2026-10-08 for #1271, #1273, #1278, #1284, #1285,
  #1290 and #1292.

  Findings:
  - at `Definitions`, `Inferences` and `Backtracking`, a derived Cumulative
    installed over a posted donor gets the proof rejected under the
    shipped start-checkpoint encoding, because the donor publishes its row
    deriver at every level but its flag definer only at `Off`. The test-only
    time-indexed encoding verifies. Over a `Disjunctive2D` donor, two
    presolvers decline and the proof verifies, and `CumulativeStrengthening`
    throws a `ProofError` where it has something to strengthen;
  - inputs within the integer range policy throw `IntegerOverflow` at four
    sites, three of them on feasible single-task instances. Since #1271 that
    is a clear error by decision (no 128-bit arithmetic), and
    `integer_ranges_test` pins each site. #1292's published not-first /
    not-last sweep adds a fifth when that detection runs, with a lower limit
    and no lane;
  - fixed since the audit: a push's certificate was linear in its distance
    (295,048 lines for a push of 5,000; one 63-line proof since #1285's run
    steps, though per-time steps remain for variable heights, views and
    derived constraints), and its chain was built even with proofs off
    (#1285 builds it only for a proof); no rule lowered a variable height (#1284); the
    elastic and knapsack conflicts were not counted (#1273); and the
    test-only encodings were public API (#1278, which keeps the environment
    variable as a diagnostic).

  On `data_bl` at the audit, edge-finding and TTEF halved the default's
  instruction count under the example's search. Against Gecode the default is
  the stronger propagator (7 to 34× fewer nodes), and with both solvers on
  the same decomposition (312,333 nodes each) ours was 3.6× slower per node.
  Proofs run to 1.03M lines and 221 s of VeriPB at 8,917 nodes (1.19M and 390
  to 510 s at the audit), about 96% of them this family's own.
- [`disjunctive.md`](disjunctive.md) — `Disjunctive`, the unary resource:
  tasks with variable starts, constant or variable durations and optional
  presences, strict or non-strict. The OPB encoding is purely pairwise, and
  sixteen rules are certified against those rows alone: time-tabling,
  detectable precedences in pairwise and set form, overload checking,
  edge-finding, and not-first / not-last in two detections. The energetic
  rules re-encode time inside the proof, and one overload certificate is a
  proof-only sorting network, `ComparatorNetwork`, which this document
  describes for `disjunctive_2d.md` too. Two energetic proofs (edge-finding
  alone, and the time-indexed overload, edge-finding, sweep not-first /
  not-last and set rule together) pass `cake_pb_cp`'s full verified chain.
  The audit's findings, all closed on 2026-10-08 (re-audited at `0a5b4ec6`):
  - time-tabling's pushes are subsumed by detectable precedences at the
    fixpoint; they stay by decision, and since #1279 their start scan jumps
    past blocked times rather than being quadratic in the duration. Turning
    them off now saves 4.7% of the instructions on `ft06`, not 10.7%;
  - the set rule skipped fixed tasks and edge-finding skipped overloaded
    windows while the overload check was off, so both depended on rule
    order. #1275 fixed both;
  - not-first / not-last never pushed a task its window contains, and only
    ever took Θ as a whole window's contents. #1288 and #1289 lifted both
    for the published detection only: with it and every rule on, the root
    is weaker than Gecode's `unary` on none of 20,000 random machines (452
    with the sweep detection), and `la01` at its optimum finds a schedule
    in 240 recursions;
  - the per-time folds are now kept (#1287), and a reason names only the
    tasks its certificate cites, except in the window rules (#1283).
- [`disjunctive_2d.md`](disjunctive_2d.md) — `Disjunctive2D` (`diffn`): one
  definitional encoding, a reified before flag per ordered pair and axis plus a
  separation clause per pair (five- or six-way with optional rectangles), and every
  inference justified against it. By default the propagation is a pairwise rule
  by forbidden regions. Off by default and reachable only from the C++ API is
  the cumulative relaxation, certified two ways. Route B is time-tabling with a
  per-firing comparator-network certificate. Route A adds the overload check,
  edge-finding and TTEF over a flagged capacity row per time point derived
  inside the proof. There is also a projection that runs `Cumulative`'s own
  propagator on each axis and publishes each axis as a presolver donor. No
  capacity row is in the model. Separated from `disjunctive.md` because the
  relaxation is as large as the 1-D family. Findings (re-audited at
  `0a5b4ec6`, after five fixes on 2026-10-08):
  - The pairwise rule asked for **both** rectangles' mandatory parts where its
    certificate needs only one's compulsory part against the other's bounds.
    #1276 widened it to forbidden regions, with no change to the proof code,
    which takes shikaku `human --autotable` from 312 recursions to 10.
  - Under one static branching, Gecode's `nooverlap` searches 2.6 to 22 times
    fewer nodes than the default rule. Under the same branching, the relaxation
    closes the refuted packings in 1 to 203 recursions, but no frontend can turn
    it on.
  - A size variable that is also a position gave proofs VeriPB rejected
    (fixed by #1269), and so did route B with a variable resource-axis size
    (fixed by #1270). Every inference is now justified.
  - At assertion levels above `Off`, two presolvers derive nothing from a
    projection donor, where they do with proofs off, and
    `CumulativeStrengthening` throws wherever it would strengthen something.
  - The projection did not wake when a presence was decided (fixed by
    #1276).
  - The projection inherits `Cumulative`'s per-call horizon arrays: 8.4 GB for
    four rectangles 2²⁸ wide side by side. The large-domain audit row cannot see this, because it
    runs default rules only.
  - MiniZinc `diffn` with a size that can go negative gets `=====ERROR=====`,
    by decision (#1272 documents it).
  - Route B's 630 MB enumeration proof checks faster than the projection's
    49 MB one, probably because cached `Top` rows slow every RUP (untested).
- [`reachable.md`](reachable.md) — `Reachable` and `DReachable`, MiniZinc's
  `reachable` and `dreachable` and, through the stdlib's wrappers, `connected`
  and `dconnected`; also the child that `Tree` and `Path` post. One propagator
  over a breadth-first unfolding of reachability, `reach[v][k]`, against which
  every removal is a single RUP because unit propagation replays the
  propagator's own search. Generalised arc consistent on nodes, edges and root
  in both spellings with its cut-vertex and bridge forcing on (no unsupported
  value in 12,000 random root states per spelling); with it off, only the
  0-values lose support. The costs are on the proof side and in one algorithm:
  the encoding is `Θ(nodes × (nodes + edges))` rows, 136,395 for an 11-by-11 grid, and it
  taxes every proof line, this family's or not; a forcing made while the root
  is open pins a lemma per candidate root, 96.5% of `hitori` `h11-1`'s 673 MB
  proof, mostly each lemma's own piece's border (narrowing each lemma to its
  piece saves 23.5% and leaves them 95%; #1312); and the directed forcing searches once per candidate per
  node and per edge on every call, 3.3 ms a call at 400 nodes against 0.16 ms
  undirected (#1316). An empty node set is a solver error rather than unsatisfiable
  through the C++ API and `.scp`, and was through MiniZinc's int spelling until #1006
  (#1305, shared with `tree` and `path`). The design note's "not implemented" section
  is stale.
- [`dag.md`](dag.md) — `Dag`, MiniZinc's `dag`: the selected part of a fixed
  digraph has no directed cycle and every selected edge has both endpoints
  selected. That is stricter than the stdlib decomposition, deliberately:
  six solutions to five on one edge, and Chuffed has four. One propagator,
  five rules, each **one RUP** against `Reachable`'s level unfolding with the
  root taken out and restricted to the input's strongly connected components.
  It is generalised arc consistent by downward closure, and 10,000 random
  graphs found no unsupported value. Repeated variables lose that, but no
  solutions. The audit's findings: through MiniZinc, an **empty node set was
  unsatisfiable**, because `fzn_dag.mzn` took `min` of an empty index set,
  which its sibling files guard (#1303, and the four-argument `subgraph`
  had the same defect; both fixed by #1363). The propagator rebuilds everything on every call and
  searches edges that cannot close a cycle; two changes that keep every
  inference cut 29% of the instructions on `maximum-dag` `25_04` (#1310).
  Installing any one-propagator constraint was quadratic in its trigger count,
  about 11 s at the root of a 100,000-node path, until #1309 (engine; fixed by
  #1442, now 1.9 s). The encoding costs
  nodes × (nodes + edges) per strongly connected component, so even one
  400-node cycle is 52 MB of OPB. `connectivity-proofs.md` stays as the design note, shared with
  `reachable.md`.
- [`subgraph.md`](subgraph.md) — `Subgraph`, MiniZinc's `subgraph`: a selected
  edge has both its endpoints selected. Two clause rows per edge, one
  propagator, two rules, each a one-line RUP against its row, and generalised
  arc consistent on the node and edge variables unless a variable appears in two
  positions with opposite signs, which only the C++ API can post (brute force
  on 24,000 random instances). Its rows and its propagation loop are copied,
  not shared, into `Reachable` and `Dag`; nothing calls this class, and no corpus
  model posts it. The audit found a wrong answer in the front end: the
  four-argument MiniZinc spelling over an empty node array computed the
  minimum of an empty index set and came out unsatisfiable, as `fzn_dag.mzn`
  did (#1303, fixed by #1363). And the class costs more than the decomposition it stands in for:
  every call rescans every edge, so a 5×5 grid model through MiniZinc takes
  11.0 s against the stdlib clauses' 6.9 s on the same nodes, and a path of
  10,000 edges with 12 undecided is 9.4 times slower; a candidate with one
  propagator per edge, disabled once its edge is decided or entailed, is as fast as
  the decomposition or slightly faster, with fewer calls (#1311).
- [`tree.md`](tree.md) — `Tree` and `DTree`, MiniZinc's `tree` and `dtree`, and
  through the standard library's wrappers `steiner`, `dsteiner` and both
  `weighted_spanning_tree` spellings: a delegating family that posts a
  `Reachable` child and a `LinearEquality` count under its own ID, and only
  `DTree` adds rows of its own, an at-most-one per node over its entering arcs,
  through the `graph_rules` helper it shares with `Path`. Its cost is the
  reachability child's: on an 8 × 8 grid `Tree` owns 2 of the OPB's 37,208 rows.
  Not GAC, and the brute-force sweep says where: undirected, every missing
  removal at up to four nodes is an edge closing a cycle, and posting one row
  per cycle made `Tree` GAC on every sampled instance up to six nodes (#1315);
  directed, most of the rest is that nothing may enter the root, which `DPath`
  says of its start and for which `DTree` has no rule (#1314). Neither
  strengthening is a RUP against the encoding in general. A fixed cycle can
  leave the root fixpoint standing with no solution. 1,930 random instances (and
  a fact-check re-run that also catches solver errors) agree across both
  MiniZinc versions, both index conventions, the `.scp` reader and Gecode; the
  empty graph was a solver error through MiniZinc where the standard library says
  unsatisfiable, until #1006, and still is through the C++ API and `.scp` (#1305).
- [`path.md`](path.md) — `Path` and `DPath`, MiniZinc's `path` and `dpath`: a
  decomposition with rows of its own. It posts a `Reachable` / `DReachable`
  child from the start and a `LinearEquality` child for `Σ es = Σ ns − 1`,
  both under its own ID. It adds a handful of degree and endpoint rows,
  enforced by the `graph_rules` propagator it shares with `DTree`. Every
  inference of its own is one RUP against its row, of at most five literals
  except for a degree overflow, which names every selected edge at the node.
  No code or encoding is shared with `circuit`. The audit found it sound
  everywhere it looked: 28,000 random root checks against brute force with
  full enumerations at one seed (and again at a second in an independent
  re-run), 1,200 random proofs that all verify, and every MiniZinc route on
  both versions and the `.scp` route against Gecode. The one exception is an
  empty node set, which errored from MiniZinc's `int` spelling instead of
  reporting unsatisfiable until #1006, and still errors from the C++ API and
  `.scp` (#1305), as the rooted `reachable` and `tree` do. It
  is far from GAC, chiefly because nothing states the **degree lower bound**:
  posting it as redundant rows cuts a 5 × 5 grid path enumeration from 887,711
  nodes to 26,481 (#1313). Its own rows are at most `5n` against the
  unfolding's `Θ(n(n + m))`, and they cost 2 to 3% of VeriPB's checking time
  against the child's 51 to 59%. Rules 4 and 5 are not GAC on a row with limit
  at least 1 and a repeated term, such as an undirected self loop or an
  aliased selector. While both ends are open, the `loop` rule cannot fire
  backwards, whether the ends are one variable or two. The cardinality row
  turns out to be implied by the rest, and `Holes affect` over-reports `end`.
- [`circuit.md`](circuit.md) — `Circuit` and `SubCircuit`: two classes, two
  position-labelling encodings, five propagators and a root contradiction,
  sharing only the value consistent all-different pass and its clique with
  `all_different`. Twenty-three rules; `Circuit`'s are McIlree, McCreesh and
  Nordström's published procedures (a telescope for short cycles,
  `ReachTooSmall` for every strongly-connected-component rule), `SubCircuit`'s
  this solver's own, with `subcircuit-proof-logging.md` as the long note.
  Fuzzed against a brute force through every algorithm and option, and against
  Gecode, the MiniZinc decomposition, ACE and the `.scp` reader, it found no
  wrong answer at two nodes or more. Two crashes are fixed: an empty `Circuit`
  (#1307, by #1439), and a large one under the default `SCC`, whose recursive
  walk overflowed an 8 MiB stack from about 7,700 nodes (#1327, by #1440). A one-node
  `circuit` is satisfiable where MiniZinc's own
  decomposition says not (#1319); and with prune skip switched off VeriPB
  could reject the `SCC` proof, because two of its published certificates
  assume the skip edges are already pruned (#1306), until #1367 had the proof
  derive those edges' absence without pruning them. Until #1317 (fixed by #1438), the
  default `SCC` propagator built a whole-scope reason on every call with
  proofs off (up to 14% of the instructions, at equal recursion and
  propagation counts), and with proofs a short-reason flag on every call
  (half a 14-node proof). Its *fix
  required* and *prune skip* rules assert bare units at the assertion levels,
  left unfiled by decision, as in `smart_table`.  A successor declared wide makes `SubCircuit`'s `SCC`
  proofs grow with the declared width (#1326).
- [`regular.md`](regular.md) — `Regular`, a sequence spelling a word an
  automaton accepts, deterministic, non-deterministic or from a MiniZinc-syntax
  regular expression, over Pesant's layered-graph algorithm (one copy per
  strategy) with three proof strategies: `Upfront` (the default: root backward
  chains and per-state dead lines), `PerCall` (McIlree's per-edge
  justifications) and `Bacchus` (a transition-variable encoding derived at the
  root, no per-call proof), plus #1266's canonical run for ambiguous automata.
  Generalised arc consistent on distinct variables under every strategy
  (brute-forced at the root over 12,000 random automata with holes, and per
  node over about 6,000). The audit found two wrong answers and three shapes of
  rejected proof: through MiniZinc a start state other than 1 built a
  different automaton (#1328, fixed by #1361; enum-typed models, and reified
  ones on 2.10.1, reached it); `Bacchus` accepted an empty sequence whose
  start is not final (#1329), and its proofs were rejected because its
  scaffold left out three kinds of published unit clause (#1331), both fixed
  by #1366; above `Off` the default strategy
  omits the static dead lines an unambiguous NFA's solution lines need
  (#1332); and the scaffolding `Regular` writes at every level is rejected at
  `Inferences` and `Backtracking` for a variable declared as a range whose
  bounds unit propagation cannot recover, such as `-1..2`, or a view whose own
  range is one, because the tracker omits the boundary pins above `Links`
  (#1330). Also: an out-of-range state number crashed (#1333, fixed), the `.scp`
  reader refused NFAs (#1335, fixed), the graph is deep-copied at every search node
  (#1338; 49 to 264 times Gecode's instructions on nonograms with the same
  node counts), and a stale entry per declared value makes every node cost
  time linear in the declared width (#1339); a long, narrow sequence
  exhausts the native stack in the recursive degree cascade (#1351, shared
  with `mdd`), and `Upfront`'s and `PerCall`'s cascades rescan a state's
  targets, so one decision that deletes many edges costs quadratic time even
  for a deterministic automaton (#1352); the regex form's value-by-value
  alphabet is a comment on #1227.
- [`mdd.md`](mdd.md) — `MDD`, MiniZinc's and XCSP3's `mdd`: a sequence of
  variables spells a root to accepting path through a deterministic layered
  diagram. One class, one propagator and one rule, `unsupported-value`, made
  by the first call's forward-backward sweep and by the in- and out-degree
  cascade after it, on McIlree's thesis's `Regular` encoding with a flag per
  node. The proof is the "upfront" strategy of
  `decision-diagram-proof-strategies.md`: backward chains at the root, then a
  `¬state` lemma per node as it dies and each removal by RUP, the
  lemma-then-RUP derivation Demirović, McCreesh, McIlree et al. (CP 2024)
  describe for the knapsack diagram; the root chains and per-branch lemma
  cache around it are the upfront arrangement `regular.md`'s Prior art
  assesses for all four families. Generalised arc consistent on distinct
  variables, views included, at every one of 73,723 brute-forced search nodes;
  every proof but the first finding's is accepted at whichever level it was
  run at, `Off` or one of the four assertion levels, since a deterministic
  diagram leaves no flag unassigned on a solution. The audit found a wrong
  answer through the C++ API and the `.scp` reader: a diagram over no
  variables with an empty accepting list reported solutions, and VeriPB
  rejected the proof (#1329, fixed by #1366). Node indices were not validated (a crash, #1333, now refused), and
  MiniZinc's binding errors on six kinds of valid shape, including nodes at
  levels outside `1..L+1`, and reads past two vectors whenever N = 0 (#1336).
  It is 75 to 94 times Gecode's instructions on nonograms at equal node and
  solution counts, because its graph of hash containers is deep-copied at
  every search node, as `Regular`'s is (#1338); and two `operator[]` lookups
  leave an empty map entry per declared domain value for the rest of the
  search, so twelve variables over `0..10⁵` take 66.5 s where `0..1` takes
  0.023 s at the same node counts (#1339). No code is shared with `regular`:
  `mdd.cc` has its own copy of the graph.
- [`knapsack.md`](knapsack.md) — `Knapsack`, `k` non-negative weighted sums of
  one item list each equal to a total, which MiniZinc's `knapsack` and XCSP3's
  `<knapsack>` post as two rows. One propagator, Trick's dynamic programme
  rebuilt on every call, under two proof strategies over the same OPB (the `k`
  equalities): `PerCall`, the default, re-derives the diagram as proof flags
  on every call (Demirović et al., CP 2024 §3.3), and the opt-in `Upfront`
  writes a diagram over the initial domains once at `Top`, with phantom states
  and per-subtree dead-state lemmas; the `k`-dimensional diagram and its
  joint-only phantom closing case are this family's own (`BinPacking`'s `k =
  1` copy keeps the phantoms; the upfront arrangement itself is claimed once,
  in `regular.md`). Both are GAC on items and totals over distinct variables,
  holes included (4,000 random instances brute-forced at the root under each
  strategy), give equal node and solution counts, and verified 1,600 random
  proofs, views and constants among the items; `PerCall` passes the cake chain
  cases, and `Upfront`, which has no chain case, chain-verifies by hand. The
  audit found no wrong answer and no rejected proof. What it found is cost and
  reach: the work is pseudo-polynomial on every call, so the two MiniZinc
  Challenge `multi-knapsack` models spend 43 to 125 s and up to 25 GB in the
  root with proofs off and wrote over 40 GB of proof with them on (#1341); the
  interior-value pass is quadratic in a wide item (#1340); a negative item
  value or total errored from MiniZinc (whose own definition constrains them
  non-negative) until #1006 declared them from 0, and a negative item value aborts XCSP3, where a negative
  weight or profit is `s UNSUPPORTED` since #1447 (#1337); until #1334 (fixed by #1447) `PerCall` silently dropped excess
  coefficients; and #1229's
  constant-total crash with proofs at `AssertionLevel::Off`, reachable from
  a MiniZinc fixed capacity under `--prove`, is fixed. `Upfront`'s
  proofs are 3.0 to 5.9 times smaller in bytes but take 1.10 to 5.9 times
  longer to check (timed solo), and with proofs off it is the slower strategy.
  `dev_docs/knapsack.md` stays as the long note.
- [`bin_packing.md`](bin_packing.md) — `BinPacking`, each item in one bin
  and each bin's sizes summing to its load (or within its capacity), which
  MiniZinc's `bin_packing`, `bin_packing_capa` and `bin_packing_load` and
  XCSP3's `<binPacking>` post. One propagator in three stages over one OPB
  (a row per bin): Stage 2, Shaw's per-bin bounds rules, always; Stage 3, a
  per-bin partial-load diagram (Trick's programme), under the default
  `consistency::GAC`, with two proof strategies, `PerCall` (the default: a
  flag per diagram node at `Top`, each state-independent chain line written
  at `Top` on first use, every inference a bare RUP; the family's own) and
  `Upfront` (a `k = 1` copy of `Knapsack`'s upfront diagram, which
  `knapsack.md` owns); and Stage 4, an opt-in cross-bin counting bound in
  the family of Martello and Toth's L2, certified by one cutting-planes
  derivation per threshold. 128,000 random instances brute-forced at the
  root are sound, 1,600 random and 800 tight proofs verify with the right
  counts, the two strategies give equal node counts (800 random pairs and
  the bench), every assertion carries its reason, and proofs are accepted at
  every assertion level but `Links`, where the generic #1210 (commented on)
  rejects some runs with range-declared variables. The audit found one
  wrong-answer route, in a front end: XCSP3's single-`<condition>` form
  constrained bins no item can take, so it proved satisfiable instances
  `UNSATISFIABLE` and lost solutions (7 of 400 against ACE and a brute
  force; #1345, fixed by #1360). MiniZinc errored on item domains reaching outside the bins,
  on `var opt` models over 1-based bins and on negative load lower bounds,
  all of which its own definition constrains away, until #1006 declared each
  item over the bins and each load from 0; XCSP3 aborts on
  negative sizes, limits and loads, variable loads included (#1347, the
  shape of #1337). On strength, Stage 3 is not the per-bin GAC its header
  claims: it never commits an item to a bin its load forces it into (#1346);
  the loads are never made to sum to the total size (#1348); and in the
  constant-capacity form Stage 3 never changes the fixpoint (and under
  `PerCall` never infers), yet the default builds and sweeps its diagrams
  and writes their flags at `Top` (same trees as `BC`, 2.6 to 3.3 times its
  instructions, and 9.5 times its checking time on a bench enumeration;
  #1349). `Upfront` carries `Knapsack`'s quadratic interior-value pass
  (commented on #1340; 60 s in one root call for a size of 10^8), strands
  its temporary level on failure, and its proofs are 4.5 to 20.8 times
  `PerCall`'s and 3.7 to 6 times slower to check on the bench. Gecode's Shaw
  propagator runs 3.3 to 6 times fewer instructions on equal trees. No cake
  rule exists for `binpacking`. `dev_docs/bin-packing.md` stays as the long
  note.
- [`difference.md`](difference.md) — `DifferenceConstraints`, a system of
  `x − y ≤ d` edges, each optionally half-reified as `cond → x − y ≤ d`,
  propagated as one graph; and the machinery `install_difference_propagator`
  installs for it and for the `difference_logic` presolver, which this
  document owns: the root initialiser (static bounds, disallowed conditions,
  Johnson's root simplification), an incremental route (a never-trailed
  potential, `IncSat`, one Dijkstra per direction, `Do` restored exactly by an
  undo trail under one trailed number) and a from-scratch Bellman-Ford route
  kept as its oracle. One definitional row per posted edge over the deviewed
  variables, no flags, eight rules — rules 1–3 and 8 certified by one `pol`
  over the model's own rows (rules 1–2 adding one bound-literal definition;
  three proof lines), rules 4–7 by a single RUP — and no
  hint on any assertion, so
  four rules are `search` for a justifier. Reached from no front end except
  through the presolver and the `.scp` reader; `cake_pb_cp` has no keyword for
  it and exits 0 on refusing one. A brute force over 1.07 million search nodes
  per route finds the fixpoint `bounds(D)` and range consistent on the
  sub-system of edges whose conditions hold, `bounds(D)` on the whole
  constraint whenever the conditions are separate one-polarity variables that
  are not nodes (sufficient, not necessary), not `GAC`, and nothing on a
  condition during search; 3,060 random `.scp` systems agree with a brute
  force, 770 of them also with proofs, all verifying. The
  audit's two defects are overflows on values nothing needs, with weights
  near the range's edge (#1371 and #1372): the shortest-path
  arithmetic of the incremental route and root simplification (potentials,
  reduced weights, keys, distances, and an untrailed potential that drifts
  down without bound) is plain `Integer`, and so are `difference_graph.cc`'s
  Bellman-Ford bounds and cycle sums (both since closed by decision: the
  throws stay, and say they came from difference logic). Heavy chains, a
  chain with one redundant edge and a heavy negative cycle throw where the
  same rows as linears are refuted at once, through `--difference-logic`'s
  default too (`=====ERROR=====` from MiniZinc). Each issue lists the sites
  found so far and asks for an audit of its files.
  Root simplification is 82% of the solve on a dense unconditional
  `difference_chain` and the whole of a tight RCPSP/max refutation;
  `dev_docs/difference-logic.md` stays as the long note.
- [`nogoods.md`](nogoods.md) — `Nogoods`, the learned-nogood store: search
  machinery for restarts, **not a constraint meant for users**, though it is a
  public class (`gcs.hh` includes it) and the `.scp` reader reads `nogoods`.
  When restarts are on, `solve_with` installs one over a growing store and adds
  each reduced nld-nogood (Lecoutre et al.) at the restart unwind; each is also
  derived in the proof as a RUP line at `Top`, while the ancestors' backtrack
  clauses still supply the dropped negative decisions, and moved to core when
  the abandoned level held a solution's blocking clause. Two propagators, a
  scan and a refined two-watched-literal one (the learned store's default),
  over one definitional row per fixed nogood. Strength is unit propagation per
  clause: GAC on a clause over distinct underlying variables, weaker when two
  literals share one (26,000 brute-forced instances, both paths). A random
  differential of 60,480 runs with a restart schedule (17,581 of which
  restarted) against brute force found no wrong or repeated solution; every
  proved restarting run (1,185) verifies at `Off`, as does Langford 11's
  35,584-solution enumeration, and three mutations of the learned-clause
  derivation are refused. Filed:
  under optimisation the refined store arms a pass's nogoods late whenever the
  next root is seeded by an improved bound (#1390); a restart scale of 0 never
  terminated, through the own `--timeout` of XCSP3, the examples and the
  MiniCP benchmarks, and `luby()` now refuses it (#1391); the refined
  propagator never adopted #506's `scope_only`, so under dom/wdeg its
  conflicts weight no variable, one cause of refined and scan diverging there
  (#1392; with it fixed they still charge some failures to different
  constraints, which dom/wdeg reads); a store grown by user code mid-search was
  enforced on the refined path only at the next root propagation (so never,
  without restarts) and got a rejected proof on the scan path, so the store
  is now in `innards` (#1393); and
  the engine's refined-watch undo, a linear search per removed watch, took
  59% of the profile samples of `tsp --restarts=100`, until searching from the
  back (#1394, by #1441) cut that run's time by 2.5 times.
  What other uses would need is recorded as Known limitations and Next steps.

## Presolvers

- [`cumulative_strengthening.md`](../presolvers/cumulative_strengthening.md) — the
  first of the three scheduling presolver documents, and the first written to the
  template's presolver variant. It covers Schulz's integrality strengthenings of
  each posted `Cumulative`, and of each `Disjunctive2D` projection.
  - **What it does.** It reduces the capacity to the largest load the tasks
    that can run beside something can actually reach, by gcd rounding or a
    knapsack programme. It sets the height of every task that can run beside
    nothing to that capacity, raising or lowering it. The result is installed as a derived `Cumulative` whose
    rows are proved from the donor's and pinned by `ia`, so the OPB and the
    `.scp` are untouched, and every rewrite is time-table neutral.
  - **Reachable only from the C++ API.** No front end or example adds it.
  - **Findings**, re-audited 2026-10-08 after #1280, #1281 and #1286 fixed
    the first three.
    - Its own pass walked every time point of the horizon, with proofs off
      too: 12 s and 5.6 GB at 10⁷. It is per stretch between window edges
      since #1281 (#1240), and the pass is no longer what a long horizon
      costs.
    - Its proof budgets applied only with proofs on, and their predictions
      grew with the horizon and the capacity's magnitude, not with the
      derivation: a fixture scaled by 20 was declined, and the proofs-on
      search took 182 nodes where the proofs-off one refuted at the root.
      #1280 and #1286 removed them (#1242, #1241), so at `Off` proofs on and
      off search identically, at the price of proofs of any size: 767,000
      lines on #1286's sixteen-task example.
    - Raising a height cost up to a `pol` per unit of the capacity. Since
      #1280 it is one proof by contradiction per raised task per row (#1242).
    - Wherever it installs something over a posted donor, like every derived
      `Cumulative` under the default encoding, its proofs are rejected at
      assertion levels above `Off`. Over a `Disjunctive2D` projection donor
      that it would strengthen it is worse: the other two presolvers decline
      there and their proofs verify, but this one throws and the solve
      aborts.
    - Its answer depends on presolver order: `DifferenceLogic`'s initialiser
      can tighten a start before it reads the windows.
- [`inferred_cumulative.md`](../presolvers/inferred_cumulative.md) — the
  `InferredCumulative` presolver. It is Sidorov's (CP 2026) cover-and-lift
  procedure over every posted `Cumulative` and every `Disjunctive2D`
  projection at once. Each lifted cut is posted as a derived `Cumulative`,
  and each per-time row is certified by replaying the knapsack dynamic
  programme that validates the whole cut, built by the same code that answers
  the lifting subproblems. That way no validated cut ever fails to
  certify: zero uncertifiable over 710 MiniZinc RCPSP and 1,999 PSPLib
  instances. Findings:
  - **No front end can run it** (#983). The audit answers what it would detect by
    building the MiniZinc and XCSP3 shapes by hand. A capacity-one resource
    posted as `Disjunctive` is invisible. Per-resource length variables
    break cross-resource lifting (`L` lower on 87 of 710 instances).
    Three spellings zero the certified bound on every instance:
    per-resource length variables, single-value length variables, and
    end-variable makespan rows. At the audit none of them said so; since
    #1282 (#1257) each gets a `General` note. Adding `InferredDisjunctive`
    first can zero it too, where that presolver's bound already reaches this
    one's, and the summary now says so.
  - **#943's single start-checkpoint encoding cost it heavily, and #1290 won
    most of it back** (#1254). One donor row's recovery was about 7,200
    lines, and the reference certificate 6.8 times the lines and 93 times
    the checking time of the time-indexed arm. Recovering each row from the
    one before it takes that certificate from 35.5 s of checking to 0.64 s,
    and the Pack_d certificates check again.
  - **With a makespan named, the root proof is linear in the makespan
    bound,** so in the task lengths, and its checking time worse than linear.
  - **The lifting programme's frontier sweep** cost up to minutes per PSPLib
    J90 or J120 instance with proofs off. #1277 and #1291 (#1255) took
    `J120_59_6` from 57 s to 12 s serially, and #1408, by sharing a cover's
    programmes between its lifting subproblems, to 1.07 s. `J120_19_1` goes
    from 33 s to 1.6 s (3 to 4 minutes at the audit, partly beside other
    jobs), and the slowest of 3,984 RCPSP instances now takes 4.0 s. Its
    state budget still binds on at least 102 of them, changing cuts or
    dropping ones it could not afford to validate, and still counts states
    rather than comparisons (#1255's item 2, not taken).
  - **An `Important` note fired on 556 of the 710 instances** for the
    published procedure's own output budget. Since #1274 (#1256) a drop at
    the default budget is a `General` note.
  - **Assertion levels.** Above `Off`, under the default start-checkpoint
    encoding, a cut over posted donors gets the proof rejected
    (#1234). Over a `Disjunctive2D` projection donor every cut
    is declined instead, and the proof verifies at `Definitions`,
    `Inferences` and `Backtracking`. At `Links` the projection fixtures are
    still rejected, for #1210 (a satisfiable model with a variable declared as
    a range wider than `{0, 1}`; that alone is not always enough). The
    installed constraint's hints
    say `constraint_id unnamed`.
- [`inferred_disjunctive.md`](../presolvers/inferred_disjunctive.md) — the
  `InferredDisjunctive` presolver. It reads every posted
  `Cumulative`, and every `Disjunctive2D` axis projection, as a resource. It
  grows maximal cliques in the cross-resource conflict graph and installs each
  as a derived capacity-one `Cumulative`. Nothing reaches the OPB, and every
  per-time row is proved from the witnessing resources' rows: a pairwise
  at-most-one and its bridges, then a clique merge pinned by `ia`, at
  `(k² + 7k)/2` to `k(7k − 11)/2` lines per time point, depending on how
  many pairs need bridging. Sidorov's stage one, at unit
  coefficients. Findings:
  - **No front end reaches it** (#983).
  - **It cannot see a machine written as a `Disjunctive`** or as pairwise
    non-overlap. That halved the conflict graph on 30 generated instances.
  - **It has nothing to infer on job shops by construction.** At the audit
    it still raised an Important "search may be slower" note there (#1258).
    Since #1274 a drop by a budget at its default is a `General` note only.
  - **Its pass is quadratic in memory**: a 104-byte conflict entry per task
    pair, held about three times over at the peak, so 3.1 GiB at 3,200 tasks.
    With proofs on, each posted clique keeps one copy (#705).
  - **`dropped_subset` cannot fire on an honest run**, so #706 cannot have
    an honest fixture for it.
  - **No declines on 110 Pack and Pack_d instances**: install posts the same
    cliques with proofs on as with them off.
  - **Above `AssertionLevel::Off`**, a proof containing one of its
    constraints over a posted donor is rejected under the default
    start-checkpoint encoding, and over a `Disjunctive2D` projection nothing
    is installed under any encoding (#1234).
  - **Its certified makespan bound is fragile.** It disappears when the
    lengths are single-valued variables or the finish rows go through end
    variables (checked on 110 Pack instances), or when `InferredCumulative`
    runs first and certifies the same bound. Since #1282 (#1257) each of
    these is reported, by a `General` note or the summary.
  - **With proofs on, the bound's certificate grows with the span of the
    window**: a 133 MB root proof on Pack_d `pack008` that checks in 8 s,
    against 2.3 MB without it. At the audit, before #1290, it was 822 MB and
    did not check in 30 minutes.
- [`difference_logic.md`](../presolvers/difference_logic.md) — the
  `DifferenceLogic` presolver. It lifts each two-term unit-coefficient
  `x − y ≤ d` over distinct variables, posted as a linear inequality or as a
  comparison, unconditionally or half-reified, into one global
  difference-logic propagator and a root initialiser. These are installed
  alongside the donors. It writes nothing to the OPB, and every inference is
  certified by citing the donors' own `@c[<id>]` rows in deview mode; the cake
  chain, run by hand, re-checks such proofs for linear donors. The machinery
  it installs is [`difference.md`](difference.md)'s. It is the only presolver
  a front end can turn on (`--difference-logic` in `fzn-glasgow` and the
  XCSP3 solver).
  - **Detection.** No wrong answer and no rejected proof turned up in any of:
    - a 43-shape probe;
    - a fuzz of 8,300 random systems;
    - a differential harness over both front ends (554 MiniZinc models on
      2.9.7 and 2.10.1, and 497 XCSP3 models), against Gecode, ACE and brute
      force.

    3,496 proofs verified in all.
  - **Findings.**
    - No front end ever lifts a conditional edge. MiniZinc delivers
      `b → x − y ≤ d` fully reified, and `Iff` donors are skipped.
      - On the 2024–2025 MiniZinc Challenge it lifted 17,449 edges, all
        unconditional, and fixed no condition at the root.
      - A prototype that lifts the two halves verifies. It reclassified the
        skipped reified donors and found about a quarter of them, about
        129,000, to be differences. Those fixed 13,016 conditions at the root
        (#1373).
      - That prototype meets #1371's limit, which #1403 kept as a throw.
    - In-range weights near `2⁶⁰`, from eight heavy edges, make the installed
      machinery throw on models the donors answer. From MiniZinc that turns
      `=====UNSATISFIABLE=====` into `=====ERROR=====` (#1371). The
      refutation pass's overflow (#1372) needs a configuration no front end
      selects.
    - The default-on root simplification has no budget and does not observe
      `--timeout` (#816). Each round is a Dijkstra per source node, and it
      repeats while it fixes conditions.
      - It took 15 s on a connected random graph of 10,000 nodes and 30,000
        edges.
      - It was most of the presolver's time on `difference_chain`.
      - It took at most 1 ms on any challenge instance.
    - Installing its one propagator was quadratic in the node count (#1309,
      fixed by #1442).
    - `glasgow_scp_solver` has no switch for it (#1374).
    - It raises the degree of every lifted variable, so `dom_then_deg` can
      search differently even where it propagates nothing.
  - **Order.** Its root fixings can change what `InferredCumulative`,
    `InferredDisjunctive` and `CumulativeStrengthening` find, and their
    documents' probes reproduce at `86caad24`. With donors retired, the
    scheduling presolvers' makespan links still work, on a probe (`mk2.cc`).
- [`auto_table.md`](../presolvers/auto_table.md) — the `AutoTable`
  presolver. The caller names a scope. Before search it runs a complete
  search over the scope, propagating the whole model (in full at its root,
  incrementally below), and installs `propagate_extensional` over every
  assignment of the scope that propagation leaves standing, beside the
  posted constraints, none of which it disables. It writes nothing to the
  OPB. At `AssertionLevel::Off` each
  entry is defined by two `red` lines over a proof-only selector, and the
  logged subproblem search derives the at-least-one; above `Off` it writes
  nothing of its own. The machinery it installs is [`table.md`](table.md)'s.
  No front end can add it (#983), and `glasgow_scp_solver` has no
  presolver switch (#1374).
  - **Strength.** On 10,000 random models with views, constants, repeated
    variables, holes and constraints partly outside the scope, there was no
    solution-set mismatch, the tuple count always lay between the
    projection of the solutions and the solutions of the constraints inside
    the scope, and the domains, after every propagator's fixpoint, were GAC
    over the scope's variables relative to those constraints at all 75,370
    branching nodes.
    All 300 random proofs verify at `Off`, and the cake chain re-checks
    eight shapes by hand.
  - **Findings.**
    - Its throwaway root search runs every propagator's first call below a
      guess and then backtracks, stranding once-only state: the bug class
      of #1106 (#1378). An incremental difference propagator,
      posted or installed by an earlier `DifferenceLogic`, throws
      `UnexpectedException`; removing `AutoTable`'s `TrueLiteral` guess
      turns that into lost propagation. `propagate_extensional`'s once-only
      root width trim is lost, for a posted `Table` and for every tabulated
      constraint: a 191-line proof becomes 3.6 million lines and 20 GB at
      width 10⁵, and a tabulated `Power` over a wide variable goes from 4 ms
      to no answer in 60 s. A 485-lane sweep under an injected pseudo-root
      `AutoTable` found no other member.
    - Its backtrack clauses carry every selector value found so far, so `T`
      tuples cost at least `T(T+1)/2` selector literals: 238 MB at 4,032
      tuples, against 2.2 MB with subtree-local clauses (#1379).
    - The subproblem search ignores the abort flag: 4.8 s against a 200 ms
      abort, a case #816 already claims (commented there).
    - Above `Off`, an unsatisfiable subproblem that root propagation does
      not refute gives a proof VeriPB rejects at `Definitions` and `Links`;
      recorded, not filed.
    - `Stats::propagations` counts the subproblem's calls and `recursions`
      does not, so compare searches across it on `recursions`.
  - **What it buys.** On `skyscrapers 7`, tabulating each row and column
    takes the search from 1,232,741 recursions and 35 s to one recursion
    and 0.13 s; on `shikaku human`, from 2,793 recursions to 10. On
    `skyscrapers 5` and `6` it costs 1.2–1.5× the instructions.
- [`parity_system_gathering.md`](../presolvers/parity_system_gathering.md) — the
  `ParitySystemGathering` presolver. It reads every `ParityOdd`, and every
  unconditional `Equals` / `NotEquals` whose operands are within `{0, 1}` when
  it runs, canonicalises their literals into GF(2) atoms, and installs one
  Gauss-Jordan system propagator per connected component of two or more rows,
  retiring the gathered donors' own propagators by default. It writes nothing
  to the OPB; each donor's slack form is derived inside the proof from the rows
  the donor emitted. The machinery it installs is [`parity.md`](parity.md)'s.
  No front end and no example turns it on (#983), and `glasgow_scp_solver` has
  no switch for it (#1374); the C++ API can, including over a
  `.scp` read back with `read_scp`.
  - **Detection.** A 30-shape harness, a fuzz of 9,600 random models against
    brute force, and a MiniZinc differential through a local switch (1,200
    models on each of 2.9.7 and 2.10.1, against Gecode) found no wrong answer
    among the derived classes, and every `Off` proof outside #1381's
    shapes (fixed since) verified.
  - **Order.** `AutoTable` cannot change what it gathers. A `DifferenceLogic`
    added first can, by fixing a bound-literal condition on an operand; the
    solutions agreed.
  - **Findings.**
    - It took a Boolean donor's polarity from `ReifiedEquals`' description-only
      `_neq` flag instead of its condition. `read_scp` builds every
      `not_equals` that way, so a `.scp` written by `fzn-glasgow` and read back
      with the presolver gave 4 solutions where the model has 2. With proofs
      on, VeriPB rejected the proof (#1381, fixed).
    - Its own pass is quadratic in time and memory in the XOR structure: setup
      to the first node takes 6.7 s and 1.4 GB on 32,000 two-row components,
      against 0.13 s without it (#1380; #1309 added the engine's share,
      until #1442).
    - Retiring the gathered donors, the default, is not a saving in general.
      On a chain of unit inferences the system's proof grows quadratically:
      at 4,096 variables with the fixing `Equals` posted first, 145 MB
      retired against 0.56 MB kept, and 3.5 G instructions against 0.42 G
      with proofs off (#1386, the system propagator's).
    - Against `cake_pb_cp`'s OPB, the in-proof slack derivation fails for a
      `ParityOdd` donor with an equality-type literal (`v ≠ 0`, `v = 1`, …)
      over a `{0, 1}` variable, which is what `array_bool_xor` posts: the two
      encoders spell those atoms differently, #1193's cause (commented there).
    - A constant operand is one shared atom, so rows with no variable in
      common are joined into one system for nothing.
    - Through the local switch, `parity-learning` gathers 111 rows into one
      system, with the same 1,523,353 nodes and 4.2 times the time.
    - Three-argument `bool_xor` is skipped as reified (#983), even when its
      condition is a constant, as an explicit MiniZinc `bool_xor(a, b)`
      arrives. The installed system changes `dom_then_deg`'s search through
      degree.
