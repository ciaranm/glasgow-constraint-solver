# `min_max`: a variable is the minimum or the maximum of an array

> **Maturity** production ·
> **Audited** 2026-09-30 at `c9ceea25`; re-audited 2026-10-08 at `0a5b4ec6`
> for #1165 ·
> **Open issues** filed by this audit: #1166 (the per-value entry pass costs
> the width on every call), #1167 (the single-support rule's reason and proof
> are per value). **Fixed since the audit**: #1190, filed from review (the
> result-in-union rule's erases could be quadratic in interval counts), by
> #1436; #1165 (a
> result sharing a variable with an entry through a view threw "missing
> support", or wrote proofs VeriPB rejected), by #1181; see [Re-audit,
> 2026-10-08](#re-audit-2026-10-08). Already open and touching this family:
> #833 (the
> large-domain policy; this family's audit row is `KnownTrip`), #868
> (cross-solver comparisons; this document gives a whole-solve comparison by
> hand, not the identical-tree one #868 asks for). Tracked under #871.

### Re-audit, 2026-10-08

The audit's aliased-view defects are fixed. This pass brings the text into
line with the fix at `0a5b4ec6`.

| Issue | Fixed by | What changed here |
|---|---|---|
| #1165, a result sharing a variable with an entry through a view | #1181 | three changes in `min_max.cc`, two of them not as this document proposed: the union rule is a lambda, run a second time in the same call when the support scan finds no entry, so the node fails there rather than throwing "missing support" (`min_max.cc:148–225`, `240–251`); rule 4's `rule_out_other_selectors` walks the `result_set` copy (`:272`, `:291`); rule 5's justification walks a copy of the result's domain taken before `infer_not_equal`, with proofs on only (`:381–386`). `min_max_test` gains an aliased-view lane. The summary loses its bullet on it; [Semantics](#semantics), [Variable kinds and views](#variable-kinds-and-views), the idempotence and copy paragraphs, [Robustness and limits](#robustness-and-limits), the entry pass's line numbers, the catalogue's preamble, rules 3 to 5, [Tests](#tests), [Proof-logging gaps](#proof-logging-gaps), [Known limitations](#known-limitations) and [Next steps](#next-steps) item 1 follow |

The shape, a justification reading state after its own push, is the one
[`constraints.md`](../constraints.md) now describes under Justifications
(#1205), with this family's #1165 beside #1191 and #1201. #1166, #1167 and
#1190 are unchanged.

**What was measured again**, at `0a5b4ec6` on fataepyc-10, pinned to cores
32–39 with the malloc thresholds fixed, with the audit's probes rebuilt
against main (`tmp/fd871-comments-1008/ordsmall/probes/min_max/`):

- `satthrow.cc`, 20,000 random view-aliased enumerations per direction at
  seed 2, against brute force;
- `mmcheck.cc`'s view-aliased proof sweeps, 2,000 instances each, every
  proof checked with VeriPB 3.0.2 (`--force-checked-deletion`): offsets up
  to 1 at seeds 11 and 21, and up to 2 and up to 3 at seed 31, both
  directions (`sweep.sh`);
- `min_max_test`'s run counts under the default caps, both lanes
  (`probes/tests/mm.*.txt`).

Not re-taken: the root strength probes, the width and proof-size probes,
the CPU, proof and challenge-model tables and the profile, all from
`c9ceea25`. #1181 adds a domain copy per removed value to rule 5 with proofs
on, kept out of the proofs-off instantiation by `if constexpr`, and a second
union pass only on the aliased shape. #1181's body measured a fixed-work
proofs-off enumeration level with `main` in wall time; this pass did not
re-measure it.

Four posted classes, `ArrayMin`, `ArrayMax`, `Min` and `Max`, over one class,
`ArrayMinMax`, and one propagator. `Min` and `Max` are the two-entry case.
The encoding says "the result is at most (or at least) every entry, and equal
to one of them", with a selector flag per entry. The propagator:
- pushes bounds both ways;
- cuts the result to the union of the entries;
- makes the last entry that can still reach the result equal to it;
- then makes a per-value pass over the array.

Four things to know before touching it.

- **It is generalised arc consistent on distinct variables, holes included.**
  But the last pass is what buys that, and it costs the width of the domains
  on every call, whether or not it removes anything.
  - **Without the pass,** the other rules are already GAC on interval domains,
    and `bounds(D)` with holes. Gecode's domain-consistent maximum stops
    almost exactly there: its binary propagator also equates an entry that
    dominates the other with the result, which rules 1 to 4 do not.
  - **What the pass costs.** On three MiniZinc Challenge models with wide
    domains, calls average 1 to 6 s, and one call on `2022_tower` takes about
    a minute. The search makes one to seven nodes in a minute and finds no
    solution, and the time limit overshoots by up to 44 s. With the pass
    switched off, the same models find 3 to 58 solutions.
  - **Why the audit row trips.** This pass is why the family's large-domain
    audit row is still `KnownTrip`.
- **Plainly repeated variables are sound but weaker.** `ArrayMin{x, x} = y`
  does not even reach `bounds(Z)`.
- **The encoding matches `cake_pb_cp`'s row for row, but it is unlabelled and
  in a different order.** So the three SCP chain cases can only be `none`.
  The comment that gave #358 as the reason was stale until #1396 corrected it.
- **Its single-support rule's reason and proof are per value of the result.**
  The reason names `x ≠ r` for every value `r`, where a bound would do.

## What it is

### Semantics

`ArrayMinMax(vars, result, min)` holds exactly when `result` equals the
smallest value in `vars` (for `min`) or the largest (for `max`).
- **The four classes:** `ArrayMin` and `ArrayMax` fix the flag. `Min{a, b, r}`
  and `Max{a, b, r}` are the same with `vars = {a, b}`.

The degenerate cases:
- **Empty array:** rejected. `prepare()` throws
  `InvalidProblemDefinitionException` ("not sure how min and max are defined
  over an empty array"), at install, so from inside `solve`. `min_max_test`
  checks this for both directions (#254).
- **One entry:** `result = x`, propagated as the general case. MiniZinc never
  posts it: `max([x])` flattens to an alias.
- **Constants,** in the array or as the result, are accepted. The test covers
  all-constant arrays with a constant result, true and false (#254).
- **A repeated variable** is accepted anywhere. With a plain repeat (no view)
  it stays sound and loses strength. The result sharing a variable with an
  entry through a view was the broken case until #1181; since then it is
  right, with verifying proofs, on every instance tried. See [Robustness and
  limits](#robustness-and-limits).

### Concrete constraints and frontend coverage

| C++ class | MiniZinc / FlatZinc | XCSP3 | CPMpy | SCP `s_expr` | Notes |
|---|---|---|---|---|---|
| `ArrayMin` | ✓ `array_int_minimum`[^mzn] | ✓ `minimum` over a list of variables, with a condition[^xcsp]; `min` inside `intension` | ✓ `min(…) == y`, through `gcspy`'s `post_min`[^cpmpy] | ✓ `array_min` | |
| `ArrayMax` | ✓ `array_int_maximum`[^mzn] | ✓ `maximum`, and `max` inside `intension`[^xcsp] | ✓ `max(…) == y`, through `post_max`[^cpmpy] | ✓ `array_max` | |
| `Min` | ✓ `int_min` | through `ArrayMin` | through `ArrayMin` | written as a two-entry `array_min` | |
| `Max` | ✓ `int_max` | through `ArrayMax` | through `ArrayMax` | written as a two-entry `array_max` | |
| `arg_min`, `arg_max` | `decompose`: the standard library's, which posts an `array_int_minimum` or `array_int_maximum` and reified comparisons | `unsupported`: `minimumArg`, `maximumArg` | ? | — | no class exists |
| indexed or tree-list `minimum` / `maximum` | n/a | `unsupported`[^xcsp] | — | — | |

[^mzn]: `fzn_glasgow.cc` posts `array_int_minimum` / `array_int_maximum` at
    line 580, and `int_max` / `int_min` at lines 753 and 759. The mznlib
    declares the two array builtins in `redefinitions-2.0.mzn`. Flattening
    fourteen shapes with `build/glasgow.msc` on 2.9.7 and 2.10.1
    (`tmp/fd-small/min_max/mzn/shapes.sh`) gives the same builtins on both:
    - `max([x])` flattens to nothing, an alias;
    - `max` over two entries flattens to `int_max`;
    - three or more give `array_int_maximum`, which keeps a constant entry
      (`max([x1, x2, x3, 4])`) and takes expressions through `int_lin_eq`
      helpers;
    - a Boolean `max` goes through `bool2int` to `array_int_maximum`;
    - `b <-> (max(x) = 3)` is the functional `array_int_maximum` plus an
      `int_eq_reif`, so no reified form is needed;
    - an optional-variable array and `arg_max` reach `array_int_maximum` inside
      the standard library's decomposition.

    The twelve satisfaction shapes that post the family (all but `max([x])`
    and a `minimize max(x)` objective) give the same number of solutions as
    Gecode on both versions.

[^xcsp]: `build_min_max_common` (`xcsp_glasgow_constraint_solver.cc`, line
    1202) creates an auxiliary result over the entries' hull, posts
    `ArrayMin`/`ArrayMax`, and applies the condition to the result.
    `intension`'s `min` and `max` (line 1451) also make a fresh result, with
    tighter bounds than the hull: the minimum's upper bound is the smallest
    upper bound, and the maximum's lower bound the largest lower bound.
    The indexed, tree-list and `*Arg` forms fall through to the parser's
    defaults, which throw. The solver reports `s UNSUPPORTED`, checked for the
    indexed `minimum` (`tmp/fd-small/min_max/xcsp/minargs.xml`). Since the
    result is always fresh, XCSP3 could not reach the aliased-view defect
    (#1165, fixed by #1181).

[^cpmpy]: CPMpy's upstream GCS interface, checked 2026-09-30, lists `min` and
    `max` among its supported globals and posts `min(args) == rhs` as
    `post_min(args, rhs)`. The one view its variable translation makes is
    `1 − b`, for a negated Boolean; its other `negate` calls build the
    arguments of linear constraints. All 672 min/max shapes over two
    Booleans and their negations, up to three entries, give the right answer
    and verifying proofs (each run with `tmp/fd-small/min_max/one.cc`; the
    fact-check's `boolshapes.cc` driver agrees). `min([b, 1 − b]) == b` is the
    aliased shape, so CPMpy can post it, but over `{0, 1}` no instance goes
    wrong. `gcspy` can post the harmful integer shapes.
    - **A binding bug.** `gcspy.hh` defines `WRITE_API_CALLS` unconditionally,
      and `post_min`'s logging loop runs to `var_ids.size() − 1` and reads
      `var_ids.back()`, both undefined on an empty list. So an empty
      `post_min` has undefined behaviour rather than the clean exception.
    - **A logging bug.** `post_max` logs only the string `post_max`.

Positions are all that matter here: no value is an index, so an array indexed
from something other than 1 cannot be mistranslated the way #987's were.

### Options

`None.` There is no `with_consistency()` and no algorithm switch.

### Variable kinds and views

Any `IntegerVariableID`, in any position. The propagator reads domains through
`State`, so a view is propagated like a variable.

**The proof handles views** on distinct variables. Since #904 a registered
view has its own range literals over its own encoded variable, and the model
states its rows in that same representation. So the bound atoms the `cases`
lines split on cross the rows directly (see
[`large-domains.md`](../large-domains.md), "Getting a range removal past the
checker"). The `view_mixed` lane runs every test shape with
views wrapped around distinct variables. So do 3,000 random enumerations per
direction, each position a `±` view with offset `−1..1` of its own variable,
under the idempotence checker (`tmp/fd-small/min_max/idemv.cc`).

**A result that shares a variable with an entry through a different view**
was the exception until #1181: it threw, or wrote proofs VeriPB rejected.
Since #1181 its enumerations and proofs are right on every instance tried; its
consistency is not checked. See [Robustness and
limits](#robustness-and-limits).

### Reification

`None.` Minimum and maximum are functional and total, so a reified use is the
functional constraint plus a reified equality on its result. That is how
MiniZinc flattens `b <-> (max(x) = 3)`. No class is wanted.

### Relation to other families

- **Decomposes into it:**
  - MiniZinc's `int_min`, `int_max`, `array_int_minimum` and
    `array_int_maximum`, and the standard library's `arg_min` / `arg_max` and
    optional-variable decompositions;
  - XCSP3's `minimum`, `maximum`, and `min` / `max` inside `intension`.
- **Child constraints:** none.
- **Shares code:** the single-support rule's bridge splits on
  `case_variables_across_equality` (`innards/justify_not_in_range`), as
  `equals`, `all_equal` and `in` do. `in` also calls
  `justify_not_in_range_across_equality`, the older two-lemma form, with a
  guard; `element` writes that lemma argument inline (`element.cc:474`). The
  result-in-union rule chooses its own case variables, not through the
  helper.
- **Presolvers:** none recognises it. `AutoTable` tabulates whatever the
  variables it is given carry; see [`table.md`](table.md).
- **Reachable directly:** yes, from every front end.

## The proof model

### OPB encoding

For `min` (for `max`, negate both sides of every row). One selector flag
`f_i` per entry, named `x[<id>][i]`:

```
for each i:   x_i − result ≥ 0                   the result is at most every entry
for each i:   f_i ⇒ x_i − result ≤ 0             a selected entry equals it
for each i:  ¬f_i ⇒ x_i − result ≥ 1             an unselected entry is strictly above it
              Σ_i f_i ≥ 1                         some entry is selected
```

- **It is definitional:** `result = min(x)` exactly when some `f` assignment
  satisfies the rows, and a solution fixes each `f_i` to `[x_i = result]`.
- **Its size:** `3n + 1` rows and `n` flags. The rows are over bit sums, so
  the encoding is logarithmic in width.
- **Why the third line is there.** The `¬f_i` half makes the selector
  fully reified. That is what lets an enumeration proof pin `f_i` at a
  solution, as `cake_pb_cp`'s encoding needs.

### Labels

`None.` No row is labelled, and no rule cites one. Every step is a RUP or a
`cases` line that finds its rows by propagation, and the selectors are named
proof flags, `x[<constraint id>][<position>]`.

### Cake conformity

`cake_pb_cp`'s `array_min` / `array_max` is the same `3n + 1` rows:
- `@x[id][i][f]` and `@x[id][i][r]` for the two halves of each selector;
- `@c[id][<i>ge]` for the unconditional rows;
- `@c[id][al1]` for the at-least-one.

**`opbdiff --unordered` finds the two OPBs semantically equivalent**, 18
constraints each, for all three chain cases (`array_min_sat`, `array_max_sat`,
`array_min_unsat`; `tmp/fd-small/min_max/chain/`). The solver writes the rows
unlabelled and in a different order. So `--match-labels` falls back to
position and fails, and the cases are registered as `none`. All three
chain-verify.

`verified_encodings/scp_cases/CMakeLists.txt` (line 290) gives the eq/ge
literal divergence of #358 as the reason they stay `none`. #358 is closed, and
these OPBs carry no eq/ge literal definitions to diverge; the reason now is
only the labels and the order.

### Proof-time state

- **The selectors** are the only auxiliaries. They are **in the OPB**,
  introduced by `define_proof_model`, and each is fixed by unit propagation on
  a solution: the value of `x_i − result` decides which half-row can hold.
- **Nothing is emitted at the root** as scaffolding.
  - Every `cases` line is written at `ProofLevel::Temporary` and deleted
    with its inference.
  - Every conclusion is written at the current search level, and the shared
    backtrack machinery deletes it.
  - Nothing a later step needs is deleted.
- **Abbreviated reasons.** Rules 3, 4 and 5 run their justifications under
  `WithAbbreviatedReason`, but it no longer changes their proofs. Every line
  those justifications write is a `cases` line, and a `cases` line names the
  flag `r` only if an earlier line under the guard has already defined it; it
  never defines it. So no flag is defined, and every line keeps the reason
  (less its root-fixed literals). The opt-in was measured when the rules
  wrote RUP lemmas, which did define it; see
  [`abbreviated-reasons.md`](../abbreviated-reasons.md).
- **Naming.** An external tool finds a selector by name, `x[<constraint
  id>][<position>]`, and the rows by the selectors and variables they mention.
- **Proofs off.** `_selectors` stays empty when proofs are off, since
  `define_proof_model` is not called. Only the justifications index it, and
  they run only with a logger.

## The implementation

### Initialisation and global data

- **`prepare()`** throws on an empty array and otherwise does nothing.
- **Initialiser:** none.
- **`define_proof_model`** writes the `3n + 1` rows.
- **Nothing is precomputed.**

### Propagator inventory

| Propagator | Triggers | Holes affect | Rule(s) | Enabled by | Idempotent? | Self-disables? |
|---|---|---|---|---|---|---|
| the min/max propagator | `on_change`, the result and every entry | derived: **every variable**, and truly | 1–5 | always | never claims; one call is a fixpoint on distinct variables | never |

**Holes affect: the derived answer is the true one.** The result-in-union rule
reads every entry's interior and the result's. The entry pass reads both
through `in_domain` and the per-value walks. So a hole anywhere can change what
is inferred.

**Idempotence.** Not claimed, since the propagator always returns `Enable`. A
claim would be true on distinct variables:
- **How it was checked.** A build patched to return `EnableButIdempotent`, run
  under `GCS_CHECK_IDEMPOTENT_CLAIMS`, refutes no claim in full enumerations of
  3,000 random instances per direction, both over domains with holes and over
  intervals. It refutes none in 3,000 per direction over distinct variables
  behind views either.
- **The control.** The same build with `Increasing` patched the same way throws
  "claimed idempotence, but re-running it did more" on `increasing.md`'s
  two-call shape (`tmp/fd-small/min_max/idem.cc`, `idemv.cc`, `idemctl.cc`).
- **Aliasing.** The machinery ignores a claim when trigger positions alias, so
  a claim would also be safe on repeated variables. The fix for the
  aliased-view throw does not rely on a second call: #1181 fails in the same
  call, by a second union pass.

**Self-disabling.** Never, even once everything is fixed.

### Mutable state and incrementality

`None.` Nothing persists between calls.
- **What each call copies:** the result's domain, and each entry's in turn,
  for the union, and again for the second union pass on the aliased shape;
  the support's and the result's domains again when the single-support rule
  fires; `vector scope = vars` for the entry pass, a heap allocation on every
  call; and, with proofs on only, the result's domain once per value the entry
  pass removes (`min_max.cc:381–384`, since #1181).
- **What each call recomputes:** the other entries' limit and the extreme
  value any other entry can supply, for every position.
- **What maintaining them would buy:** the pass's `n²` factor. That is minor
  next to its width factor ([Interval efficiency](#interval-efficiency)).

### Interior values and optional pruning

**Offers.** `None.` The per-value entry pass is the natural candidate:
- **What it would buy.** Measured at the root, the rules without it stay
  `bounds(D)` on every instance, so the pass removes only interior values.
- **Why it does not qualify as it stands.** The second promise fails: the
  result-in-union rule reads the entries' interiors, so an interior value the
  pass removes can change what the union rule removes from the result.
- **What would make it qualify.** A pair would have to take the result as a
  target as well as the array. See [Next steps](#next-steps).

**Observes.** **Every variable, result and array alike.** A min or max in a
model keeps any other constraint's optional interior pruning alive on all of
its variables. That is correct, since both the union rule and the pass read
interiors.

### Robustness and limits

**Unbounded domains.** Every call walks the result's domain once per entry,
and each entry's domain once, in the entry pass. See [Interval
efficiency](#interval-efficiency). One call over three entries and a result,
all `0..10⁸`, takes 12.4 s.

**Negative values and zero.** Tested: the fixed shapes reach from −8 to 12,
and the random ones from −5 to 13.

**Degenerate shapes.**
- *Empty:* throws, as [above](#semantics).
- *One entry, constants, all-constant:* covered by the test.
- ***A plain repeated variable*** is sound, but weaker than `bounds(Z)`.
  - **Measured.** At the root, over 3,000 random instances per direction with
    holes, where positions draw from fewer variables and there are no views
    (`tmp/fd-small/min_max/mmcheck.cc`, mode `alias`, seed 1):
    - GAC fails on 133 (min) and 133 (max);
    - `bounds(D)` and `bounds(Z)` fail on 41 and 39.
  - **An example.** `ArrayMin{x, x} = y`, with `x ∈ {−3, 0, 1, 2, 3}` and
    `y ∈ {−3, −2, −1, 0, 1, 2}`, keeps `x = 3`, which has no support.
  - **Why.** The rules take the two positions for two variables. Each counts
    the other as a possible support, so the single-support rule never fires.
  - **Proofs.** 150 random instances per direction verify, as do the test's
    duplicate runs.
- ***A result sharing a variable with an entry through a different view***
  (`Min{z, y, z − 1}`, `ArrayMin{{z + 1}, z}`, `ArrayMin{{y + 1, 1 − x, y + 1},
  −x}`) broke two things until #1181; since then it is right, with verifying
  proofs, on every instance tried.
  Entries sharing a variable with each other through views, the result having
  its own, are only weaker: 1,500 enumerations per direction all give
  verifying proofs with no throw, and the root probe finds `bounds(Z)` failing
  on 1,289 (min) and 1,277 (max) of 3,000 (`mmcheck.cc`, mode `entryviews`,
  at `c9ceea25`).
  - **The support scan.** The union rule removes result values no entry
    holds. Those removals also shrink the entry the result shares a variable
    with, so the support scan straight after can find no entry meeting the
    result. Since #1181 the union rule is a lambda
    (`remove_values_no_var_holds`, `min_max.cc:148`), and when the scan finds
    no support it runs a second time (`:249`): every value left is unheld, so
    its last removal empties the result and the node fails in the same call,
    justified as any union removal. A guard throw, "union pass did not wipe
    out result", follows it (`:250`); #1181 describes it as unreachable.
    - **Before #1181** the scan threw `UnexpectedException: missing support,
      bug in MinMaxArray propagator` (`min_max.cc`, line 199 at `c9ceea25`)
      where the node should fail. On an unsatisfiable model that was the only
      answer (`ArrayMin{{z + 1}, z}`). Over 20,000 random instances per
      direction whose positions are `±` views of shared variables (about
      14,000 of them with the result sharing a variable with an entry through
      a different view), it threw on 44 satisfiable (min) and 32 (max), 38 and
      28 of them before the last solution (`satthrow.cc`, seed 2). At
      `0a5b4ec6` the same 40,000 give the right count, with no throw.
  - **Two justifications read `state` after their own inference, until
    #1181.** The tracker applies an inference before running its
    justification (`inference_tracker.hh`: rule 5's `infer_not_equal` around
    line 306, rule 4's `infer_not_in_range` at lines 533–540, at `c9ceea25`).
    So when the variable an inference is on shares a variable with the
    result, result values the lemmas walked were already gone, their lemmas
    were never written, and VeriPB rejected the proof, in both directions.
    Since #1181 rule 5 walks a copy of the result's domain taken before
    `infer_not_equal` (`min_max.cc:381–386`), and rule 4 walks `result_set`,
    the copy taken at the start of the rule (`:272`, `:291`). The record, at
    `c9ceea25`:
    - **The entry pass (rule 5).** `ArrayMin{{y + 1, 1 − x, y + 1}, −x}` with
      `x ∈ {1, 3, 4}` and `y ∈ {−2, 4}` was rejected at its conclusion.
      `ArrayMax{{−y, 1 − w, y + 1, −1 − w}, y + 2}` with `y ∈ {0, 3, 4}` and
      `w ∈ {−3, −1, 4}` was rejected too.
    - **The single-support rule (rule 4).** `rule_out_other_selectors` walked
      `state` after `infer_not_in_range` on the support, and then the bridge
      lemma failed. `ArrayMin{{v1 − 2, −v2, 1 − v0}, −v0 − 2}` with
      `v0 ∈ −3..3`, `v1 ∈ {−3, −2, −1, 4}`, `v2 ∈ {−2, 4}`, and
      `ArrayMax{{x, y − 2, y}, y + 2}` with `x ∈ {−2, 3, 4}`,
      `y ∈ {−3, −2, 0, 1, 2}`, were rejected. The rule-4 failures found need
      two views whose offsets differ by at least 2; none was seen at 1.
      `ArrayMin{{−x − 1, −y − 4}, −x − 3}`, with `x ∈ 1..5` and
      `y ∈ {−2, 3, 4}`, is a difference of 2.
    - **How often.** Rare. Over the random view-aliased sweeps (`mmcheck.cc`,
      views mode, positions `±v + b`):
      - `b ∈ −1..1`, seeds 11 and 21: min rejected 3 of 1,922 and 1 of 1,939;
        max none of 1,949 and 1,957;
      - `b ∈ −2..2`, seed 31: min none of 1,919, max 1 of 1,939;
      - `b ∈ −3..3`, seed 31: none of 1,914 and 1,932.

      Every one of these was rule 5's. (The denominators leave out the
      instances that threw.) At `0a5b4ec6` all eight sweeps verify 2,000 of
      2,000, with no throw
      (`tmp/fd871-comments-1008/ordsmall/probes/min_max/sweep.sh`).
    - **All seven instances above** are in `min_max_test` since #1181; see
      [Tests](#tests).
  - **The fixes.** The audit proposed three (`fix-aliased-views.patch`): return
    `Enable` instead of throwing, so that the propagator is woken again by its
    own removals; capture the result's values before inferring, in rule 5;
    walk the pre-inference `result_set` in rule 4. With all three, on
    `c9ceea25`, the four instances above verified, 8,000 of 8,000 random
    proofs verified with view offsets up to 2 and up to 3 (seed 31, both
    directions), with no throw, and the fact-check's own sweep verified
    16,000 of 16,000; with only the first two, the rule-4 instances were
    still rejected. #1181 took the third as proposed, and differed on the
    other two: it fails in place by the second union pass, which does not
    depend on the queue, and it copies the result's domain once per removed
    value, each copy a step per interval of the result, with proofs on only,
    where the patch captured the values one by one.
  - **Who can reach it.** The C++ API and `gcspy`:
    - FlatZinc hands min and max only plain variables and constants.
      `fzn_glasgow.cc` does make views, but not into min and max: it recovers a
      two-term equality (around line 678) as an `Equals` between a variable
      and a view, and it shifts zero-based arrays for other families;
    - XCSP3's result is always fresh;
    - the `.scp` reader takes only atoms as operands, so a `.scp` file cannot
      post a view, although the writer emits one.

**Overflow.** Every `+ 1` is on a bound (`ub + 1`, `hi + 1`) and goes through
`Integer`, which throws `IntegerOverflow` rather than wrapping. A bound at
`±2⁶¹` plus one is in range.

**Time limits.** A call is not interruptible: the abort flag is checked
between propagators. On `2022_tower`, 77 calls take 104 s against a 60 s
limit, and one of them takes 59.8 s on its own (the fact-check's per-call
timer; the next slowest take 7.4, 2.6 and 2.5 s). See [CPU
performance](#cpu-performance).

### Interval efficiency

**Not width-independent: the entry pass is per value, on every call.** The
rest of the propagation is interval-level.

1. **The propagation side.**
   - **The two bound rules:** `O(n)` bounds reads.
   - **Result in union:** `IntervalSet::erase_range` over each entry's
     intervals, and `infer_not_in_range` per remaining run (#815). Per
     interval, but not linear in intervals: each erase scans the scratch copy
     from the front (`interval_set.hh:314–352`), an erase inside an interval
     splits it, inserting into the vector, so the copy grows and later erases
     rescan the pieces, and an interval an erase covers is dropped with a
     vector erase that shifts the tail. With `E = Σ_i intervals(x_i)` erases
     over a result copy that starts with `I₀` intervals, the copy never
     exceeds `I₀ + E` intervals: the scans are `O(E · (I₀ + E))` steps, and
     each interval dropped (at most `I₀ + E`) or split off (at most `E`)
     shifts up to `I₀ + E` entries, so the pass is `O((I₀ + E)²)`.
     - *Many erases over one interval:* with `result ∈ 0..3K`, one entry over
       `{0, 3, 6, …, 3K}` and one fixed at 0, the scans take 5,051, 20,101 and
       80,201 loop iterations at `K` = 100, 200 and 400
       (`tmp/fd-codex-1005/small/probes/cmpcount.cc`, a verbatim copy of
       `erase_range`, counting only it); the splits insert at the end, so
       nothing shifts. At `K` = 16,000, `perf` puts 16% of a root-only solve
       of that `ArrayMax` in `erase_range`; the rest is the state layer
       (#1160) and the entry pass's `in_domain` scans (below).
     - *One erase over many intervals:* in `ArrayMax{{x, c}, r}` with `r` over
       30,000 even values, `x` over an interval covering them and `c` fixed at
       0, `x`'s one erase drops every interval of the copy, and `perf` puts
       13% of a 4.8 s root in `erase_range`, which here is that shift
       (`tmp/fd-codex-1005/small/factcheck/maxdrop.cc`).

     Both are worst cases, separate from the entry pass's per-value cost
     (#1166); filed from Codex's review as #1190, beside `In`'s #1162 (fixed by
     #1444, the same way).

     **Since #1190** only the first 16 entry intervals are erased one at a
     time, which keeps the usual handful as cheap as before and still stops
     copying entries once nothing is left unsupported. Any further intervals
     are gathered, sorted and coalesced into their union, and the copy is
     reduced by that union in one `each_interval_minus` pass: `O(E log E +
     I₀)` in all, with the same result, so the same runs are removed in the
     same order (every `min_max_test` proof at `--seed=1` is byte-identical).
     The scratch step alone, on the construction above with `result ∈ 0..3K`
     and an entry over `{0, 3, …, 3K}` (`tmp/round1108/1190/unionbench.cc`,
     fataepyc-09, 2026-11-08): at `K` = 10⁵ the erase loop takes 4.41 s in
     ascending order and 3.96 s shuffled, the merge 19 ms. With #1160's
     binary search in `IntervalSet` the ascending erase loop falls to 4.9 ms,
     faster than the merge, but the shuffled one still takes 1.79 s in vector
     shifts. A whole root solve of that `ArrayMax` stays quadratic for other
     reasons: 97% of it is the entry pass's `in_domain` scans (#1166). The
     enumeration under [CPU performance](#cpu-performance), where this pass is
     most of the propagator, loses 4.3 to 4.4% of its instructions on the same
     tree, because the pass now walks each entry with `for_each_interval`
     rather than an `each_interval()` coroutine (a first version that kept the
     coroutine cost 0.9 to 1.0%). `min_max_test`'s `many_intervals` instances (entries
     over 21 and 8 separated values, 29 intervals) reach the merge, with and
     without proofs; dropping the merged union loses solutions there.
   - **Single support:** `domains_intersect` to find the supports, and
     `each_interval_minus` for the runs to remove. Per interval.
   - **The entry pass (`min_max.cc:340–400`; 278–325 at `c9ceea25`) is per
     value.** For each position `i`, it walks the result's domain (line 320),
     with an `in_domain` scan over the other entries per value. It then walks
     `x_i`'s domain (line 332).
   - **Cost per call:** `Θ(Σ_i |D(x_i)|)`, plus between `n·|D(result)|` and
     `n²·|D(result)|` steps, whatever it removes.
   - **Measured.** One root call of `ArrayMax` over three entries and a
     result, all `0..W` (`wprobe.cc`): 0.013–0.025 s at `W = 10⁵`,
     0.124–0.130 s at 10⁶, 1.29–1.75 s at 10⁷ (three runs each), and 12.4 s
     at 10⁸ (one run). At `W = 10⁶`: 0.086 s with two entries, 0.249 s
     with six.
   - **The guard.** A guard build of `c9ceea25` trips at line 291, or at line
     303 when the result is narrow (`wprobe.cc`, modes `root` and `single`);
     those are lines 320 and 332 at `0a5b4ec6`.
   - **What the pass buys.** It removes nothing on interval domains. Without
     it, the root fixpoint is GAC on all 6,000 random interval instances
     (1,702 of which fail at the root, trivially) and `bounds(D)` on all
     6,000 with holes, with GAC failing on 114 (min) and 99
     (max) (`mmcheck.cc`, modes `plainiv` and `plain`, against a build with
     the pass switched off).
2. **The reason side.**
   - **The bound rules:** one literal, built as an `ExplicitReason` for every
     entry on every call, including when nothing changes, unguarded.
     `ReasonLiterals` holds two literals inline, so these do not allocate;
     they cost `2n` variant constructions and resets per call.
   - **Result in union:** one `x_i ∉ [lo, hi]` per entry and run, built per
     run, unguarded.
   - **Single support: per value.** The reason names `x_k ≠ r` for every
     other entry and **every value `r` of the result**. It is guarded on
     `want_reasons()`, so it costs nothing with proofs off.
   - **The entry pass:** `generic_reason` over the whole scope. It is
     snapshotted before each inference, and so materialised eagerly, only with
     proofs on, once per removed value. Its hole literals are per run. Since
     #1181 the justification also copies the result's domain, per interval,
     once per removed value, with proofs on only.
3. **The proof side.**
   - **Result in union:** two lines per run, a `cases` line and the
     conclusion, whatever its width.
   - **Single support:** `n + 1` lines per run removed, but each of the
     `n − 1` selector lines splits on every value of the result, so their
     length grows with its width. Before the `cases` lines (PR #421) it was
     one lemma per other entry and per value of the result, repeated for every
     run: at the root of `Max{x, y, r}` with `x ∈ 0..5`, `y ∈ 0..W` and
     `r ∈ W/2..W`, 61 `rup` lines at `W = 100` and 511 at `W = 1,000`
     (`psize.cc`, mode `single`).
   - **The entry pass: per removed value**, one `cases` line for every result
     value beyond it. That is **quadratic in width** on a holey result. Before
     PR #421 it was `(n + 1)` lemmas per such value: `max(x, 0) = r`, with
     `x ∈ 0..W` and `r` over the even values, wrote 674, 2,544 and 9,884 `rup`
     lines at `W = 40`, 80 and 160 (mode `quad`).
   - **No width gate** picks between forms anywhere.
4. **The audit lane.** One row, `ArrayMinMax`, pinned `KnownTrip`: `ArrayMax`
   over three wide distinct variables into a fourth (`large_domain_audit_test.cc`,
   line 601).
   - **Its comment was stale**, until #1396 corrected it. It blamed "H1b (a
     missing hull bound) and H1a (the union scan)". The union scan has been
     interval-level since #815, and the trip is the entry pass.
   - **What it does not vary:** holes, views, `min`, a narrow result (which
     reaches line 332 rather than 320), a single-support shape, or proofs. So
     the reason and proof sides above are outside it.
   - **The proof-size case:** no row in `"Large domain proof sizes"`.

## Inference catalogue

Five rules. Three facts hold for all of them.

**There is one wire form.** `hints::MinMax`, `(constraint_id <id>)`, with no
subhint and no payload. The clause's shape tells the rules apart, and fixes
the procedure. Rules 1 and 2 share a shape, and a procedure.

**No rule has a published procedure.** McIlree's thesis has none for minimum
or maximum. The rules rest on its general results, which
[`justification-techniques.md`](../justification-techniques.md) collects:
- Theorem 2.9 for a bound crossing a row with `B ∈ {0, 1}`;
- Theorem 2.6 for a step under a selector;
- Theorem 2.8 for a value crossing an equality;
- Theorem 3.2 for a collapse.

The two bound rules are JP 3.2 exactly. The union and entry rules are
Element's JP 3.10 and JP 3.9 in shape, generalised to a range and to a
selector per entry.

**A conflict is not a rule.** It arises when an inference's literal is already
false. The tracker then asserts `attempted literal ∨ ¬reason` as for a success,
and the backtrack closes it. No rule calls `contradiction()`. Until #1181 the
aliased-view throw was a place that should have failed and did not; since
#1181 that state fails through rule 3's second pass
([Robustness](#robustness-and-limits)).

The shapes below are for `max`; `min` mirrors them.

### Rule: result-bound-from-entry

- **Infers** — for `max`, `result ≥ lb(x_i)` for each entry. For `min`,
  `result ≤ ub(x_i)`.
- **Fires when** — any variable changes; the first loop of every call.
- **Strength** — with rules 2–4, `GAC` on interval domains and `bounds(D)` with
  holes, on distinct variables. With rule 5, `GAC` with holes. Checked by brute
  force at the root over 3,000 random instances per direction and shape
  (`mmcheck.cc`; seed 1). `min_max_test` also checks GAC at every node.
- **Algorithm** — one pass over the entries, `O(n)` bounds reads.
- **Why it is true** — the maximum is at least every entry.
- **Proof technique** — `RUP`, by **JP 3.2**, licensed by **Theorem 2.9** with
  `B = 0`. The reason, the negated conclusion and the unconditional row
  `result − x_i ≥ 0` are 2.9's triple.
- **Reason** — `{x_i ≥ lb(x_i)}`, one literal. Minimal. Built on every call for
  every entry, unguarded.
- **Assertion** — `result ≥ L ∨ ¬(x_i ≥ L)`. Measured at `Inferences`:
  ```
  a 1 i[r][ge5] 1 ~i[x2][ge5] >= 1::min_max:((constraint_id _1));
  ```
  Rule 2's clauses have this same shape over the same row, so the two are one
  procedure to a reconstructor.
- **Hint** — `hints::MinMax`: `originator`, the `ConstraintID`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line per inference.
- **Gaps** — `None.`
- **Tightness** — `Not shown.` No mutation lane exists for this family.

### Rule: entry-bound-from-result

- **Infers** — for `max`, `x_i ≤ ub(result)` for each entry. For `min`,
  `x_i ≥ lb(result)`.
- **Fires when** — the second loop of every call.
- **Strength** — as rule 1.
- **Algorithm** — `O(n)` bounds reads.
- **Why it is true** — no entry exceeds the maximum.
- **Proof technique** — `RUP`, by **JP 3.2** over the same unconditional row.
- **Reason** — `{result ≤ ub(result)}`, one literal. Minimal. Unguarded.
- **Assertion** — `¬(x_i ≥ U + 1) ∨ result ≥ U + 1`, the same clause shape as
  rule 1. For `min`, measured: `a 1 ~i[r][ge1] 1 i[x2][ge1] >= 1::min_max:…`.
- **Hint** — `hints::MinMax`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: result-in-union

- **Infers** — `result ∉ [lo, hi]` for each run of the result's domain that no
  entry holds.
- **Fires when** — every call, after rules 1 and 2. This is also what bounds
  the result from its loose side: the result's lower bound for `min`, and its
  upper bound for `max`. Since #1181 it runs a second time in the same call
  when rule 4's support scan finds no entry meeting the result, which only a
  result sharing a variable with an entry through a view reaches; that pass
  empties the result, and the node fails (`min_max.cc:240–251`).
- **Strength** — as rule 1.
- **Algorithm** — copy the result's domain, erase the first 16 entry
  intervals from it one at a time, take out any further ones by merging them
  into their union and subtracting that in one pass, and remove what is left
  run by run (#815). `O(E log E + I₀)` for `E = Σ_i intervals(x_i)` and
  `I₀ = intervals(result)`. Until #1190 every interval was erased one at a
  time, `O((I₀ + E)²)`; see [Interval efficiency](#interval-efficiency).
- **Why it is true** — the result equals some entry, and none can take a value
  in the run.
- **Proof technique** — `cases`, then `RUP`, ours. A reason literal
  `x_i ∉ [lo, hi]` is a disjunction of two order atoms, which unit propagation
  cannot split (see [`large-domains.md`](../large-domains.md)), so the
  checker is asked to split on them.
  - **The `cases` line** derives `result ∉ [lo, hi]` under the reason,
    splitting on `[x_i ≥ lo]` for every entry and then on every selector
    `f_i`. The atoms come first, because a selector's branches close only
    once they are settled.
  - **Why each branch closes,** for `max`: an entry above the range crosses
    the unconditional row `result ≥ x_i` against `result ≤ hi`, and under
    `f_i` an entry below the range crosses the half-reified row
    `result ≤ x_i` against `result ≥ lo`. That is Theorem 2.9 with `B = 0`,
    under Theorem 2.6 for the guarded one. So every selector falls, and the
    at-least-one row fails. `min` is the mirror image.
  - **The conclusion:** RUP from the `cases` line (`ThenRUP::Yes`).
  - **The precondition:** the rows are over each operand's own encoded
    variable, which since #904 holds for views too.
  - **Before PR #421** this was a `RUP sequence` of three lemmas per entry (two
    bound lemmas and a selector clause) and the conclusion, `3n + 1` lines.
- **Reason** — `{x_i ∉ [lo, hi]}` for every entry: `n` literals per run,
  minimal given the run, unguarded.
- **Assertion** — `result ∉ [lo, hi] ∨ ⋁_i x_i ∈ [lo, hi]`. Measured:
  ```
  a 1 ~i[r][in5_7] 1 i[x0][in5_7] 1 i[x1][in5_7] 1 i[x2][in5_7] >= 1::min_max:((constraint_id _1));
  ```
- **Hint** — `hints::MinMax`.
- **Offline reconstructibility** — `offline`. The run and the entries are read
  off the clause, the selectors are found by name, and the procedure is fixed.
- **Proof size** — two lines per run, the `cases` line over `2n` case
  variables and the conclusion, **independent of width**.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: single-support

- **Infers** — `x_s ∉ [lo, hi]` for each run of `D(x_s) \ D(result)`, when
  `x_s` is the only entry whose domain meets the result's.
- **Fires when** — every call, after rule 3, when `domains_intersect` finds
  exactly one supporting entry.
- **Strength** — as rule 1; this is what makes the last support equal to the
  result.
- **Algorithm** — `domains_intersect` per entry until two supports are found,
  then `each_interval_minus`. Per interval.
- **Why it is true** — the result equals some entry, only `x_s` can, so
  `x_s = result`.
- **Proof technique** — `cases`, then `RUP`, ours.
  - **The other selectors.** For every other entry `x_k`, one `cases` line
    derives `¬f_k`, splitting on the result's equality atoms `[result = r]`,
    one per value (`case_variables_over_values`). Under each, `f_k` would make
    `x_k` equal `r`, which the reason excludes (Theorem 2.8); with every atom
    false, the reason's `generic_reason(result)` leaves the result no value.
  - **The bridge.** With those, the at-least-one row forces `f_s`, and one
    `cases` line on the result's two bound atoms, `[result ≥ lo]` and
    `[result ≥ hi + 1]` (`case_variables_across_equality`), carries
    `result ∉ [lo, hi]` across the now-active equality to `x_s ∉ [lo, hi]`. In
    each branch the bound crosses the equality by Theorem 2.9 with `B = 0`, or
    the reason's range literal is falsified. Then the conclusion by RUP.
  - **Where the values come from.** `rule_out_other_selectors` splits on
    `result_set`, the copy of the result's domain taken at the start of the
    rule, from which the reason's `x_k ≠ r` literals were also built
    (`min_max.cc:265`, `:272`). Until #1181 it read `state` inside the
    justification, after the inference; see Gaps.
  - **Per run.** `rule_out_other_selectors` runs inside each run's
    justification, so the selector lines are written again for every run.
  - **Before PR #421** each `¬f_k` was one RUP per value of the result and
    then `¬f_k`, and the bridge was the two bound lemmas of
    `justify_not_in_range_across_equality`.
- **Reason** — **per value:** `generic_reason(result)` plus `x_k ≠ r` for every
  other entry and every value `r` of the result, plus `result ∉ [lo, hi]`.
  Guarded on `want_reasons()`. Not minimal: the per-value literals are often
  implied by a bound that one literal would state. At the root of
  `Max{x, y, r}`, `x ∈ 0..5`, `r ∈ 10..20`, it names `x ≠ 10`, …, `x ≠ 20`.
- **Assertion** — measured, `D = 8`:
  ```
  a 1 ~i[x2][in0_3] 1 ~i[r][ge4] 1 i[r][ge8] 1 i[x0][eq4] 1 i[x0][eq5] 1 i[x0][eq6] 1 i[x0][eq7] 1 i[x1][eq4] 1 i[x1][eq5] 1 i[x1][eq6] 1 i[x1][eq7] 1 i[r][in0_3] >= 1::min_max:((constraint_id _1));
  ```
- **Hint** — `hints::MinMax`.
- **Offline reconstructibility** — `offline`. The supporting entry is the one
  the clause removes from, the other entries and the result's values are read
  off the reason, and the selectors are named.
- **Proof size** — **per run:** `runs × (n + 1)` lines: `n − 1` selector
  lines, the bridge and the conclusion. Each selector line lists one equality
  atom per value of the result, and the reason names one literal per other
  entry and value, so the lines' length is per value. The equality literals
  also need defining. Before PR #421 it was `runs × ((n − 1)(|D(result)| + 1)
  + 3)` lines: for `Max{x, y, r}` with `x ∈ 0..5`, `y ∈ 0..100` and
  `|D(r)| = 22`, one run removed wrote 23 selector lemmas and two runs wrote
  46 (the fact-check's `sruns.cc`); 61 `rup` and 1,288 lines in total at
  `W = 100`, and 511 and 12,088 at `W = 1,000` (`psize.cc`, mode `single`).
- **Gaps** — `None.` Until #1181, `rule_out_other_selectors` walked the
  result's current values, and when the support and the result shared a
  variable through views, the removal from the support had already taken
  values off the result: their lemmas were missing, and the bridge lemma was
  not RUP, in both directions, with view offsets differing by at least 2
  ([Robustness](#robustness-and-limits)).
- **Tightness** — `Not shown.`

### Rule: entry-gac

- **Infers** — `x_i ≠ v` for each value `v` of each entry that is neither a
  feasible maximum nor under a larger maximum another entry can supply:
  - **not a feasible maximum:** `v ∉ D(result)`, or `v` is below the largest
    lower bound `L₋ᵢ` among the other entries;
  - **not under a larger maximum:** `v ≥ E`, where `E` is the largest result
    value `≥ L₋ᵢ` that another entry holds.
- **Fires when** — every call, last. It is the only rule that removes interior
  values from the array.
- **Strength** — completes `GAC` on distinct variables, holes included (0 of
  3,000 per direction at the root; per node in `min_max_test`). It removes
  nothing on interval domains, where rules 1–4 are already GAC.
- **Algorithm** — **per value**: for each position, a walk of the result's
  domain with an `in_domain` scan over the others, then a walk of `x_i`'s
  domain. `Θ(Σ_i |D(x_i)|)`, plus between `n·|D(result)|` and `n²·|D(result)|`
  steps per call, whatever it removes. Written for #413's per-node consistency
  check.
- **Why it is true** — if `x_i = v`, the maximum is at least `v`.
  - **A result value above `v`** would have to be taken by another entry
    (`x_i` cannot take it). The ones at or above `L₋ᵢ` are all above `E`, so no
    other entry holds them; the ones below `L₋ᵢ` are ruled out by that entry's
    lower bound.
  - **So the maximum is `v`.** That needs `v ∈ D(result)` and every other entry
    at most `v`, and one of the two fails.
- **Proof technique** — `cases`, then `RUP`, ours. For each result value `r`
  beyond `v`, in a copy of the result's domain taken before `infer_not_equal`
  (since #1181, `min_max.cc:381–384`), the justification writes one `cases`
  line deriving `x_i ≠ v ∨ result ≠ r`, split on the selectors. Under `f_k`,
  `x_k` equals the result, and either the reason excludes `r` from `x_k`, or
  `k = i` and `x_i = v ≠ r` (Theorem 2.8); with every selector false, the
  at-least-one row fails.

  The conclusion is then RUP, by Theorem 3.2's collapse and the unconditional
  row. Before PR #421, each `r` was one RUP per selector and then
  `x_i ≠ v ∨ result ≠ r`.
- **Reason** — `generic_reason` over the whole scope, snapshotted before the
  inference, with proofs on only, once per removed value; per run within each
  domain. Not minimal.
- **Assertion** — measured, `max(x, 0) = r` with `x ∈ 0..4` and `r ∈ {0, 4}`:
  ```
  a 1 ~i[x][eq1] 1 ~i[x][ge0] 1 i[x][ge5] 1 ~i[r][ge0] 1 i[r][ge5] 1 i[r][in1_3] >= 1::min_max:((constraint_id _2));
  ```
  The constant entry contributes no literal.
- **Hint** — `hints::MinMax`.
- **Offline reconstructibility** — `offline`. The removed value and the
  result's domain are read off the clause and the reason.
- **Proof size** — **per removed value**, one `cases` line for every result
  value beyond it, plus the conclusion. That is **quadratic in width** on a
  holey result. Before PR #421 it was `(n + 1)` lemmas per such value:
  `max(x, 0) = r`, with `x ∈ 0..W` and `r` over the even values, wrote 674,
  2,544 and 9,884 `rup` lines at `W = 40`, 80 and 160 (`psize.cc`, mode
  `quad`), close to `3W²/8`.
- **Gaps** — `None.` Until #1181 the values it walked were the result's
  current ones, read after the tracker had applied the inference. So when
  `x_i` and the result shared a variable through a view, the removal had
  already taken a value off the result, its lemma group was missing, and the
  conclusion was not RUP. At `c9ceea25` VeriPB rejected 4 of 3,861 random
  view-aliased `min` proofs and none of 3,906 `max` ones at view offsets up to
  1, and 1 `max` of 1,939 at offsets up to 2; at `0a5b4ec6` the same sweeps
  verify every proof ([Robustness](#robustness-and-limits)).
- **Tightness** — `Not shown.`

## Evidence

### Tests

- **`min_max_test`** (`min_max_constraint`, plus
  `min_max_constraint_view_mixed` and, since #1208, its `_view_mixed_late`
  twin, which posts a vacuous row over each view after the constraint):
  - **The shapes.** For both directions: 20 fixed shapes (singletons, repeats
    of one range, constants mid-array, the #254 all-constant rows), then 10
    random shapes with a ranged result and 10 with a constant one, each of one
    to five entries, all within `−5..13`.
  - **The check.** Each runs with and without proofs under
    `solve_for_tests_checking_consistency`, checking **GAC** on the result and
    the array at every node. The harness branches with
    `reject_random_interval`, so the per-node check does see holes.
  - **VeriPB** runs when it is on the path. The tests are seeded (`--seed`).
- **Duplicate runs,** bare lane only: `{x, x, y}`, `{x, y, x}`, the result
  equal to an entry, and the result equal to the second of three entries.
  These are plain variables over `1..5` and `1..4`, under `solve_for_tests`,
  so full enumeration and the proof but no consistency check.
- **Aliased views,** since #1181, bare lane only, with and without proofs:
  `run_aliased_view_min_max_test` (`min_max_test.cc:155`, called at
  300–342). It runs the seven instances under
  [Robustness](#robustness-and-limits), each under the solver's default
  branching and under the harness's seeded random branching, then 15 random
  instances per direction under the random branching: holey domains in
  `−3..4`, every position `±v + b` with `b ∈ −3..3`, and the result sharing
  its variable with at least one entry. It checks enumeration against brute
  force, and the proof, but not consistency. #1181's body reports that each
  fixed instance failed under default branching on the old code.
- **The empty array** is checked to throw `InvalidProblemDefinitionException`
  in both directions.
- **`scp_reader_test`** counts the solutions of `array_min` and `array_max`.
- **`scp_chain_array_{min,max}_sat` and `scp_chain_array_min_unsat`:** see
  [Cake conformity](#cake-conformity).
- **MiniZinc:** `arithmetic/array_min_max.mzn` (`array_int_minimum`/`maximum`, with
  `alldifferent`) and `arithmetic/min_max.mzn` (`int_min`/`int_max`), both optimisation.
- **XCSP3:** `minimum.xml`, `maximum.xml`.
- **Python:** `test_min` and `test_max` in `python_test.py`, which no ctest
  runs (#1078).
- **Audit lane:** the `ArrayMinMax` row; see [Interval
  efficiency](#interval-efficiency).

**Runtime caps.** No lane sets or clears one, and **the default caps fire**. At
`--seed=1` with `GCS_TEST_MAX_SOLUTIONS=300 GCS_TEST_MAX_RECURSIONS=1500`
(`0a5b4ec6`):
- **The bare lane** truncates 6 of its 264 runs (6 of 176 at `c9ceea25`; the
  88 added are the aliased-view lane's, none truncated; its 14
  default-branching runs call `solve_with` directly, outside the caps);
- **`view_mixed`** truncates 6 of 160, as at `c9ceea25`;
- **which runs:** in each lane, the `min` direction of two fixed shapes and one
  random one (420, 4,224 and 2,592 solutions), each with and without proofs.

Those six are checked for soundness only, against a partial proof. Everything
else runs to completion.

**Tightness:** no mutation lane, and no refusal shown by hand.

**What the tests do not cover.**

- **The consistency of a result sharing a variable with an entry through a
  view.** Since #1181 the aliased-view lane covers its soundness and proofs;
  before it, the duplicate runs used plain variables and the view lanes
  wrapped distinct ones, so the throw and the rejected proofs were invisible
  to the suite.
- **The consistency of repeated variables,** deliberately. Plain repeats are
  weaker than `bounds(Z)`.
- **Width.** Every tested domain is at most 16 wide, and the audit lane does
  not vary holes, a narrow result or proofs.
- **`Min` and `Max`** as classes: only through MiniZinc's `arithmetic/min_max.mzn`, and as
  two-entry arrays in the fixed and random shapes.
- **Real instances:** none ported.

### Benchmarks and examples

- **In the repository:**
  - `examples/colour` (`ArrayMax` for the number of colours);
  - `examples/talent` (`ArrayMin` and `ArrayMax` of each actor's slots);
  - `examples/p_dispersion` (`ArrayMin` over the pairwise distances, whose
    `tuple` variant's comment notes that the constraint reads the distances'
    interiors, #902).
- **Corpus:** 74 of the 285 flattened MiniZinc Challenge models post this
  family (one instance each; `tmp/fd-small/min_max/scan_corpus.py`).
  - **Posts:** 2,043 `array_int_maximum`, 2,846 `array_int_minimum`, 3,699
    `int_max` and 6,214 `int_min`.
  - **Array lengths:** 2 to 1,490.
  - **Wide domains:** nine models post one over a declared domain wider than
    10⁵. They are `largescheduling` 2015 and 2018, `tower` 2020, 2022 and
    2025, `ATSP` 2021, `atsp` 2025, and `road-cons` 2014 and 2017, with widths
    up to 3.2·10⁷. A tenth, `filters` 2010 (#815's), posts an
    `array_int_maximum` whose result has no declared domain at all.
- **For CPU:** the enumeration below. It reaches rules 1 to 4, and runs rule
  5's pass on every call without it ever removing anything.
- **For proof verification:** the same enumeration at `n = 3`, with `D` from 8
  to 24.
- **Never run uncapped:** `2022_tower`, `2018_largescheduling` and
  `2017_road-cons`. A single call can outlast the time limit
  ([CPU performance](#cpu-performance)).

### CPU performance

*Release build of `c9ceea25` (GCC 15.2.0, `-O3 -march=native`); Gecode 6.3.0,
built locally; fataepyc-10, boost off, pinned with `taskset -c 33`,
`GLIBC_TUNABLES` fixing the malloc thresholds; median of five runs; wall time
of the whole solve, proofs off; 2026-09-30.*

**The benchmark.** Enumerate every solution of `r = max(x₁, …, x_n)`, with
`x_i ∈ 0..D−1` and `r ∈ D/2..D−1`, branching on the `x_i` in input order,
smallest value first (`mm_gcs.cc`, `mm_gecode.cc` in
`tmp/fd-small/min_max/bench/`).

**The same solutions, not the same tree.** Every model here is GAC on these
interval domains, so every search enumerates the same solutions, in the same
order, with no failure in any. The trees differ: GCS's `smallest_first` gives
a variable one child per value, where Gecode's `INT_VAL_MIN` branches in two,
so the internal nodes, the intermediate domains and the propagation work all
differ, and so do the node counts.

**The "pass off" column** is a different binary: `c9ceea25` plus the first
two aliased-view fixes and an environment switch skipping rule 5. The third
fix and the switch are both in `tmp/fd-small/min_max/exp-all.diff` now. None
of the fixes is reached here. Compare it
with the first column for what the pass costs, allowing for layout noise.

| n | D | Solutions | GCS | GCS, pass off | Gecode `IPL_BND` | Gecode `IPL_DOM` |
|---|---|---|---|---|---|---|
| 4 | 16 | 61,440 | 0.312 s | 0.176 s | 0.023 s | 0.026 s |
| 4 | 32 | 983,040 | 5.06 s | 2.89 s | 0.338 s | 0.378 s |
| 3 | 64 | 229,376 | 0.981 s | 0.575 s | 0.073 s | 0.081 s |
| 3 | 128 | 1,835,008 | 7.79 s | 4.61 s | 0.569 s | 0.628 s |

| n | D | GCS recursions | GCS propagations | Gecode nodes | Gecode propagations (`BND`, `DOM`) |
|---|---|---|---|---|---|
| 4 | 16 | 65,809 | 117,352 | 122,879 | 117,050, 160,440 |
| 4 | 32 | 1,016,865 | 1,918,032 | 1,966,079 | 1,877,586, 2,570,140 |
| 3 | 64 | 233,537 | 457,328 | 458,751 | 455,084, 604,705 |
| 3 | 128 | 1,851,521 | 3,664,096 | 3,670,015 | 3,652,460, 4,861,025 |

- **GCS takes 12 to 15 times Gecode's time for the whole enumeration** (11.1
  to 14.7 in the fact-check's re-run, same node and propagation counts as the
  first run). This is a whole-solve comparison on a benchmark with no
  failures, under different branching schemes (65,809 GCS recursions against
  122,879 Gecode nodes on the first row), so it measures the search loop and
  the solution callback as well as the propagator. It is not the
  identical-tree comparison #868 asks for: that would need the branch
  decisions aligned.
- **The pass is 36% to 41% of GCS's time here** (the two GCS columns differ
  by about 1.7 times), although it never removes a value.
- **Without the pass, GCS is still 6.8 to 8.6 times Gecode** (6.6 to 8.7 in
  the re-run). A profile of the pass-off build at `n = 4, D = 32`, as hotspot
  context only:
  - the propagator's own body, 31%;
  - `State::copy_of_values`, 6%;
  - resetting the `Reason` variant, 4%;
  - `malloc` and `free`, about 7%.

  The per-call copies and `std::generator` frames are the obvious suspects:
  the fact-check counts 12.7 heap allocations per propagation with the pass
  off at `n = 4, D = 16`, a smaller size than the profile's (30.7 with it
  on). None of them is from the bound rules' one-literal reasons, which are
  inline. Nothing has been measured on its own.
- **Gecode's two levels do the same here.** `IPL_DOM` leaves the interior
  values rule 5 removes: on the instance in `gecode_dom.cc` it keeps `x0 = 2`
  and `x0 = 3`, which GCS removes. How the two compare in general is under
  [Prior art](#prior-art).
- **What the benchmark does not exercise:** holes (so rule 5 never removes),
  `min`, conflicts, repetition and views.

**Challenge models, 60 s limit (10 s for `yumi-static`).**
- **The set-up:** `fzn-glasgow -s -t 60000` under
  `GCS_PROPAGATOR_STATS=time`, same machine and pinning, one run each.
- **The builds:** "pass off" is the build above.

| Model | Build | Solve time | Nodes | Min/max calls | Time in min/max | Solutions |
|---|---|---|---|---|---|---|
| `2018_largescheduling` | `c9ceea25` | 66.4 s | 7 | 11 | 64.2 s | 0 |
| | pass off | 60.1 s | 226 | 259 | 0.006 s | 3 |
| `2022_tower` | `c9ceea25` | **104.1 s** | 1 | 77 | 104.0 s | 0 |
| | pass off | 59.9 s | 78,979 | 8,927,510 | 37.2 s | 58 |
| `2017_road-cons` | `c9ceea25` | 60.0 s | 1 | 64 | 59.9 s | 0 |
| | pass off | 59.6 s | 2,854 | 18,567,330 | 45.4 s | 14 |
| `2022_yumi-static` (10 s limit) | `c9ceea25` | 10.0 s | 200 | 28,578 | 9.69 s | 1 |
| | pass off | 10.0 s | 3,332 | 1,449,481 | 3.04 s | 1 |

- **Even with the pass off,** this family takes 62% and 76% of the `tower`
  and `road-cons` solves, at 4 µs and 2.4 µs a call.
- **The width need not be large.** `yumi-static`'s row is 12 constraints:
  one `array_int_maximum` over 23 entries and eleven two-entry `int_max`
  (`Max`, which reports under the same name), with declared domains at most
  3,099 wide and no holes. Averaged over the 12, the pass makes a call cost
  339 µs rather than 2.1 µs, and switching it off gives 16.7 times the nodes
  in the same 10 s. The model's two `int_min` posts take 0.13 s between them
  with the pass on, and 0.10 s with it off.

### Proof performance

*Same build and machine. `mm_gcs max 3 D D/2`, the enumeration above over three
entries, all solutions, VeriPB 3.0.2 with `--force-checked-deletion`; one
VeriPB run each.*

These figures predate the abbreviated reasons, and the `cases` lines of PR
#421, which replaced rule 3's `3n + 1` lines per run with two.

| D | Solutions | Lines, `Off` | Bytes, `Off` | VeriPB, `Off` | This family's lines, `Off` | Firings | Lines, `Definitions` | VeriPB, `Definitions` |
|---|---|---|---|---|---|---|---|---|
| 8 | 448 | 7,515 | 384 KB | 0.09 s | 3,488 (46%) | 426 | 4,453 | 0.05 s |
| 16 | 3,584 | 62,463 | 3.88 MB | 1.49 s | 34,860 (56%) | 4,054 | 31,639 | 0.78 s |
| 24 | 12,096 | 215,715 | 14.3 MB | 8.75 s | 126,232 (59%) | 14,466 | 103,897 | 4.64 s |

- **How the family's lines are counted.** They are the `rup` and `del` lines
  that disappear at `Definitions`, where each firing becomes one `a` line.
- **Firings** are the `a` lines carrying the `min_max` hint at `Inferences`.
- **The family is over half the proof,** growing with `D`: 7.3, 7.7 and 7.8
  `rup` lines per firing.
  - **Most firings are rule 3,** at `3n + 1 = 10` lines per run: 279, 2,863 and
    10,439 of them.
  - **Next, the bound rules,** at one line each: 131, 1,127 and 3,883.
  - **The single-support rule's assertions** grow with the result's width,
    from 12 literals at `D = 8` to 20 and 28.

**Assertion levels.** On these probes the results are the usual ones:
- **`Off`:** every proof verifies.
- **`Definitions` and `Inferences`:** VeriPB accepts each proof with
  `s UNDER ASSERTIONS`, not `VERIFIED`. Every one of this family's inferences
  is an `a` line there, so only `Off` checks the family.
- **`Links`:** none is accepted. Each fails at a `solx` step (line 199 at
  `D = 8`, 263 at 16), which is generic, as other families' `Links` runs
  show.
- **The family's share at `Inferences`:** 426 of 1,395 assertions at `D = 8`,
  4,054 of 11,495 at 16, and 14,466 of 39,259 at 24. The rest are the search's
  own.

## Status, gaps, and next steps

### Proof-logging gaps

`None.` The propagator is the same with proofs on or off, apart from the
domain copy rule 5's justification takes with proofs on.

Until #1181 there were two, both under a view-aliased result: rules 4 and 5
read post-inference state, and VeriPB rejected the proof; and the aliased-view
throw, not a proof gap, since nothing was asserted, ended the proof. See
rules 4 and 5 and [Robustness](#robustness-and-limits).

### Known limitations

- **A min or max over wide domains is slow on every call:** one call over
  three entries of width 10⁷ takes over a second. Three challenge models make
  no progress in a minute, and a time limit can be overshot by the length of
  one call: one call on `2022_tower` takes about a minute, overshooting by
  44 s.
- **Repeating a plain variable** (`ArrayMin{x, x} = y`) is sound but weaker
  than bounds consistency.
- **XCSP3's indexed, tree-list and `*Arg` forms** of `minimum` and `maximum`
  are unsupported.
- **The single-support rule's proofs** grow with the result's width.

### Next steps

1. **Fix the aliased-view defects.** **Done by #1181**, which took the rule 4
   change as proposed and two others differently: the throw became a second
   union pass in the same call, which fails the node without depending on
   the queue, and rule 5 copies the result's domain (once per removed value,
   a step per interval of the result each time, proofs on only) rather than
   capturing its values, which supersedes the note below
   about taking them from the reason. The duplicate lane went in as
   `min_max_test`'s aliased-view lane (offsets up to ±3, negated views on
   both sides, both branchings for the fixed instances); see [Tests](#tests).
   Filed as #1165. The proposal, as the audit wrote it: three changes, tested
   together (`fix-aliased-views.patch`):
   - **The throw.** Return `Enable` where it throws. The propagator claims no
     idempotence, so its own removals wake it, and the next union pass empties
     the result.
   - **Rule 5's justification.** Capture the result's values beyond `v` before
     `infer_not_equal`.
   - **Rule 4's justification.** Walk the pre-inference `result_set` in
     `rule_out_other_selectors`, not `state`.

   With all three, `satthrow`'s 40,000 random enumerations (about 28,000 of
   them with the result sharing a variable with an entry through a different
   view) give the right counts with no throw, and 8,000 of 8,000 proofs
   verify at view offsets up to 2 and 3 (16,000 of 16,000 in the first
   fact-check's sweep, and 54,000 enumerations in the second's). The rule 5
   snapshot as written is itself per value; take the values from the reason
   instead. Add a duplicate lane to `min_max_test` whose view offsets differ by
   2 or more, with negated views on both sides and varied branching. Small;
   filed as #1165.
2. **Stop the entry pass costing the width on every call.**
   - **Cheapest:** skip it when no variable in scope has a hole, an `O(n)`
     check. It has nothing to remove then.
   - **Proper:** do it by intervals. For `max`, `x_i` keeps
     `(D(result) ∩ [L₋ᵢ, ∞)) ∪ (−∞, E − 1]`, both computable by walking
     intervals, and `each_interval_minus` gives the runs to remove. Each run
     then needs a range form of its `cases` line, as rule 3 has.
   - **What it buys:** the three challenge models above, and the audit row
     flipping to `Clean`.
   - **A later option:** offering the pass as optional interior pruning, which
     would have to target the result too.

   Medium; filed as #1166.
3. **Update the audit row's comment** (done by #1396), and add rows
   with a narrow result, with holes, and with proofs. Trivial.
4. **Make the single-support rule's reason and proof per run.** State "no
   other entry meets the result" as each other entry's generic reason, and one
   `¬f_k` per entry by a lemma per run. Small; filed as #1167.
5. **Label the rows as cake does, in cake's order.** That makes the three
   chain cases `strict`. Also correct the CMake comment's stale #358 reason
   (done by #1396). Small.
6. **Measure the per-call overheads:** the domain copies, the `scope` vector,
   the generator frames, and the bound rules' unconditional (though
   non-allocating) reasons. These are candidates for the remaining 6.8 to 8.6
   times against Gecode.
7. **`gcspy`:** guard `post_min`'s logging against an empty list, and make
   `post_max` log a replayable call. Trivial.

## Prior art

Nobody publishes a propagation algorithm for minimum or maximum beyond the
obvious.
- **Gecode 6.3.0** has bounds (`NaryMaxBnd`) and "domain"
  (`NaryMaxDom`) propagators (`gecode/int/arithmetic/max.hpp`); `min` is `max`
  over `MinusView`s.
  - **The domain one** does almost exactly what this family's rules 1 to 4
    do: bounds, the result cut to the union, and the last support made equal.
    Its binary form also equates an entry that dominates the other with the
    result, which rules 1 to 4 do not. Against GCS with the pass off, at the
    root of 3,000 random holey instances per direction, it is equal on 2,997
    (min) and 2,999 (max), and stronger on the rest (`x0 ∈ −3..0`,
    `x1 ∈ 0..4`, `r ∈ {−3, −2, 0, 3}` gives `x1 ∈ {0, 3}` in Gecode and `0..3`
    without the pass). Against full GCS it is never stronger, and weaker on
    164 and 155 (the fact-check's `strength.cc`).
  - **What it lacks** is rule 5's interior pruning of the array. So it is not
    GAC on the array, and GCS's default is stronger than Gecode's strongest
    level.
- **The proof side** is ours: McIlree's thesis has no procedure for minimum or
  maximum. It rests on the thesis's Theorems 2.6, 2.8, 2.9 and 3.2, with shapes
  close to Element's JP 3.9 and 3.10.
- **The range form of rule 3** is this solver's (#815, #904), and
  [`large-domains.md`](../large-domains.md) describes it.

## Further reading

- [`large-domains.md`](../large-domains.md), "Getting a range removal past the
  checker": why a range removal needs a split that unit propagation cannot
  make, with `ArrayMinMax` as the worked example of a guarded equality.
- [`justification-techniques.md`](../justification-techniques.md): Theorems
  2.6, 2.8, 2.9 and 3.2, and JP 3.2, 3.9 and 3.10.
- [`view-proof-logging.md`](../view-proof-logging.md): why a view's rows are
  over its own encoded variable.
- [`optional-interior-pruning.md`](../optional-interior-pruning.md): the
  mechanism step 2's later option would use.
