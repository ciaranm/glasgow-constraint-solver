# `Increasing`: a sequence is monotone, strictly or not, up or down

> **Maturity** production ·
> **Audited** 2026-09-29 at `c9ceea25`; re-audited 2026-10-08 at `0a5b4ec6`
> for #1146 ·
> **Open issues:** filed from review of #1178: #1186 (the
> standard library's reified forms are wrong over an empty array). **Fixed
> since the audit**: #1146 (MiniZinc's int `decreasing` never reached the
> family), by #1178; #1186, for this solver, by our own reified
> decompositions (#1006); see [Re-audit, 2026-10-08](#re-audit-2026-10-08);
> #1144 (an impossible repeated pair cost the width of its domain).
> Already open and touching this family: #833 (the large-domain policy), #868
> (cross-solver comparisons; this document gives a whole-solve comparison by
> hand, not #868's identical-tree one). Tracked under #871.

### Re-audit, 2026-10-08

One fix to this family has merged since the audit, in the MiniZinc library
only. This pass brings the text into line with it at `0a5b4ec6`. No C++ in the
family has changed since `c9ceea25`.

| Issue | Fixed by | What changed here |
|---|---|---|
| #1146, MiniZinc's int `decreasing` never reached the family | #1178 | `redefinitions.mzn` sends an int or enum `decreasing` / `strictly_decreasing` to `increasing` / `strictly_increasing` over the reversed array, and the three dead `fzn_*decreasing*` files are deleted. The summary loses its bullet on it; the [frontend table](#concrete-constraints-and-frontend-coverage) and its `[^mznrev]` footnote, [Reification](#reification), [Tests](#tests), the corpus note in [Benchmarks and examples](#benchmarks-and-examples), [Known limitations](#known-limitations) and [Next steps](#next-steps) item 2 follow. #1186, found by #1178's review, is new under Known limitations |

**What was measured again.** Only MiniZinc's side. The flattening, at
`0a5b4ec6` with `build/glasgow.msc` on MiniZinc 2.9.7 and 2.10.1, which agree:
`increasing/decreasing_basic.mzn` and `increasing/strictly_decreasing_basic.mzn` flatten to one
`glasgow_increasing_int` and one `glasgow_strictly_increasing_int` over the
reversed array, `increasing/decreasing_reif.mzn` to three `int_lin_le_reif`, one
`array_bool_and` and one `bool_clause`, and a model posting `decreasing` and
`strictly_increasing` with no `include` reaches both builtins
(`tmp/fd871-comments-1008/ordsmall/probes/mzn/`). #1186's worst case, under
Known limitations, was also solved and proof-checked. The MiniZinc lanes were
not run here; #1178's body reports all ten passing on both versions. Every other
figure (CPU, proof sizes, runtime-cap counts, corpus) is as the first pass and
the 2026-10-05 review round took it, and was **not** re-taken; the family's C++
has not changed since `c9ceea25`.

Four posted classes, `Increasing`, `StrictlyIncreasing`, `Decreasing` and
`StrictlyDecreasing`, over one class, `IncreasingChain`, and one propagator. A
descending chain is reversed at install, so everything below the constructor is
one ascending sweep. The encoding is the chain of `n − 1` comparisons, and the
propagator is a forward sweep of lower bounds and a backward sweep of upper
bounds.

Three things to know before touching it.

- **It is generalised arc consistent, and cheap, on distinct variables.** A
  chain of comparisons at its bounds fixpoint supports every value in every
  domain, holes or not, and the propagator reads nothing but bounds. So **holes
  affect nothing here**, the same answer [`comparison`](comparison.md) gives.
  GCS takes 2.5 to 2.7 times Gecode's time to enumerate the same solutions,
  under different branching schemes, and one chain takes about 10% less time
  than the `n − 1` `LessThan`s it replaces.
- **A repeated variable weakens it to `bounds(Z)`.** The sweeps see each
  position as a variable of its own. What any two positions over one variable say
  between themselves is settled once at the root (#1144), so an impossible pair
  such as `StrictlyIncreasing{x, x}` fails there, and `Increasing{x, c − x}`
  bounds `x`. It is weaker still if one variable is repeated with both signs and
  another is repeated too (see [Robustness](#robustness-and-limits)).
- **No front end can reach a reified form, and no presolver reads it.** The
  chain's rows are difference constraints, but the difference-logic presolver
  recognises only `Comparison` and two-term linear donors, so a model that
  posts `increasing` rather than pairwise `<=` hides its edges from it.

## What it is

### Semantics

`IncreasingChain(vars, strict, descending)` holds exactly when every adjacent
pair satisfies the comparison: `vars[i] ≤ vars[i + 1]` for `Increasing`, `<`
for `StrictlyIncreasing`, and `≥` and `>` for the two descending classes. The
four user-facing classes are thin constructors fixing the two flags.

- **Empty array, or one variable:** trivially true. `prepare()` returns false,
  so nothing is installed and no OPB row is written.
- **All constants:** a true/false check, handled by the ordinary propagator
  (#254 made sure it does not crash). `{1, 2, 3}` satisfies both ascending
  classes; `{2, 2, 3}` only the non-strict one.
- **A repeated variable** is accepted in every class. `Increasing{x, y, x}`
  forces `x = y`; `StrictlyIncreasing{x, x}` is unsatisfiable. See [Robustness
  and limits](#robustness-and-limits) for what that costs.

### Concrete constraints and frontend coverage

| C++ class | MiniZinc / FlatZinc | XCSP3 | CPMpy | SCP `s_expr` | Notes |
|---|---|---|---|---|---|
| `Increasing` | ✓ `fzn_increasing_int`, `fzn_increasing_bool` | ✓ `ordered` with `le` | ?[^gcspy] | ✓ `increasing` | |
| `StrictlyIncreasing` | ✓ `fzn_strictly_increasing_int` | ✓ `ordered` with `lt` | ?[^gcspy] | ✓ `strictly_increasing` | |
| `Decreasing` | ✓ as `Increasing` over the reversed array: int and enum through `redefinitions.mzn`[^mznrev], bool through the stdlib's own overload | ✓ `ordered` with `ge` | ?[^gcspy] | ✓ `decreasing` | |
| `StrictlyDecreasing` | ✓ as `StrictlyIncreasing` over the reversed array, through `redefinitions.mzn`[^mznrev] | ✓ `ordered` with `gt` | ?[^gcspy] | ✓ `strictly_decreasing` | |
| any reified form | `decompose`: the stdlib's `fzn_*_reif`, or for int and bool `increasing` and int `strictly_increasing` our copies of them that decide an empty array (#1186) | n/a | — | — | no class exists |
| `ordered` with `lengths` | n/a | `decompose`: one two-term linear inequality per pair[^xlen] | — | — | not this family |

[^gcspy]: `gcspy` binds none of the four, so CPMpy can reach this family only
    through a decomposition of its own, if at all. Not checked.

[^mznrev]: Since #1178, `minizinc/mznlib/redefinitions.mzn` (lines 3–23)
    adds `decreasing` and `strictly_decreasing` overloads for
    `array [$X] of var $$E: xs`, as `increasing` / `strictly_increasing` over
    `reverse(array1d(xs))`, so an int or enum array reaches
    `glasgow_increasing_int` or `glasgow_strictly_increasing_int`. An array of
    length 0 or 1 is decided `true` at flattening time, because the stdlib's
    `fzn_increasing_int_reif` takes `min(index_set(...))`, which is undefined
    on an empty array (#1186). A bool `decreasing` still reaches
    `glasgow_increasing_bool` through the stdlib's own `var bool` overload. The
    file includes `increasing.mzn` and `strictly_increasing.mzn`, and is
    always included, so on this solver all four globals compile without
    `include "globals.mzn"`, where other solvers reject the model. Before
    #1178 the stdlib had no plain `var int` overload of `decreasing`, so an
    int array took the `var opt` one and came out as pairwise `int_lin_le`,
    and the solver's `fzn_decreasing_int.mzn`, `fzn_decreasing_bool.mzn` and
    `fzn_strictly_decreasing_int.mzn` were dead; #1178 deleted them.

[^xlen]: `buildConstraintOrdered` with `lengths` posts
    `vars[i] + lengths[i] (op) vars[i + 1]` as a `WeightedSum` inequality per
    pair, which is XCSP3's semantics for the form.

Positions are all that matter here: no value is an index, so an array indexed
from something other than 1 cannot be mistranslated the way #987's were.

### Options

`None.` There is no consistency tag and no algorithm switch.

### Variable kinds and views

Plain variables, constants and views of either sign are all accepted, and the
propagator is the same for all of them: it reads `bounds()` and infers bounds.

**The proof handles views too.** A view is given its own bit-sum proof variable
with `@w[X][c][le]`/`[ge]` link rows (see
[`view-proof-logging.md`](../view-proof-logging.md)), and the chain row is
written over that variable. So the row's constant stays the chain's step, 0 or
1, whatever the view's offset or sign, and the argument in the [Inference
catalogue](#inference-catalogue) applies unchanged. Checked: `Increasing{x0,
x1 + 1, −x2 + 5, x3}` over `0..4` enumerates its 55 solutions with a verifying
proof (`tmp/fd-ordering/probes/fam.cc`, mode `inc_views`), and the test's
`view_mixed` lane runs every shape with views mixed in.

### Reification

`None.` MiniZinc's `increasing_int_reif` and its siblings reach the solver as
the standard library's decomposition into reified comparisons, before
flattening, so a flattened model cannot show whether one was written. A
reified int `decreasing` takes the same path since #1178, over the reversed
array, where before it took the `var opt` decomposition. Those stdlib
decompositions are wrong over an empty array (#1186, upstream's), so since
#1006 `minizinc/mznlib/fzn_increasing_int_reif.mzn`,
`fzn_strictly_increasing_int_reif.mzn` and `fzn_increasing_bool_reif.mzn`
replace them with copies that decide an empty array first.
`redefinitions.mzn`'s length guard on int `decreasing` predates them.
There is no case for a class of its own yet.

### Relation to other families

- **Decomposes into it:** nothing.
- **Child constraints:** none. The chain is its own rows and its own
  propagator.
- **Shares code:** none. `increasing.cc` includes no helper from another
  family.
- **Presolvers:** none reads it. The difference-logic presolver lifts
  `Comparison` and two-term `LinearInequality` donors, found by
  `dynamic_cast`, and has no case for an `IncreasingChain`, whose `n − 1` rows
  are difference edges, so it is invisible to it. See
  [Next steps](#next-steps).
- **The merge question with `comparison`:** separate. The encoding is the same
  row, and the proof argument is the same theorem, but the classes share no
  code, and the chain's sweep is the reason it exists. Posting the `n − 1`
  comparisons instead reaches the same fixpoint, a propagation at a time.

## The proof model

### OPB encoding

For the ordered array `v` (reversed first for a descending class), and
`step` = 1 for the strict classes and 0 otherwise:

```
for i in 0 .. n-2:    v[i] − v[i+1] ≤ −step
```

That is the whole encoding. **It is definitional**: the rows are the
constraint's meaning and nothing more. It is `n − 1` rows over bit sums, so it
is logarithmic in domain width.

### Labels

The row between the `i`th and `i + 1`th variables *as posted* is `@c[id][i]`, and
the rows are written in that order, since #1144. For a descending class that is
the reverse of the order the propagator works in, so `_pair_lines` is reversed
once they are written. Only rule 3 cites a row; the sweeps' inferences are plain
RUPs.

### Cake conformity

`cake_pb_cp` encodes the family as the same chain of comparisons, labelled
`@c[id][i]`, and all six chain cases (`increasing_sat`, `increasing_unsat`,
`strictly_increasing_sat`, `strictly_increasing_unsat`, `decreasing_sat` and
`strictly_decreasing_unsat`) are `strict`. The last was `none` until the rows
were labelled and written in the posted order (#1144).

### Proof-time state

Nothing is emitted at the root unless a variable is repeated (rule 3), and there
is no proof-only auxiliary. The
family writes no scaffolding and deletes nothing itself; its inference lines
are written at the current search level, and the shared backtrack machinery
deletes them when search leaves that level. Nothing a later step
needs is deleted. The only things the proof mentions besides the chain rows
are the variables' order literals, which the shared literal layer introduces
lazily the first time an inference names them.

## The implementation

### Initialisation and global data

`prepare()` moves the variables into `_ordered_vars`, reversing them for a
descending class, and declines to install anything for fewer than two.

`find_repeats()` lists the pairs of positions over one underlying variable that
matter, and if there are any, an initialiser settles them at the root (rule 3).
Each position is paired with the latest earlier one of each sign. Other pairs
add nothing: the offsets less the accumulated steps must be nondecreasing along
the positions of one sign, so the nearest pairs are the tightest. So there are
at most two per position. The sweeps still run over every position.

### Propagator inventory

| Propagator | Triggers | Holes affect | Rule(s) | Enabled by | Idempotent? | Self-disables? |
|---|---|---|---|---|---|---|
| the chain sweep | `on_bounds`, every variable | derived: **nothing** | 1, 2 | always, for two or more variables | never claims, and is not over holes | yes, once every adjacent pair is separated by the step |

**`on_bounds` is the whole trigger story, and it is exact.** The sweep reads
`state.bounds()` and nothing else, so no hole can change what it infers.
Nothing sets `Triggers::holes_affect_propagation`.

**Idempotence.** Not claimed, and a claim would be wrong over holes. The
forward sweep carries the bound it *asked for* to the next variable, not the one
the domain landed on: with `x0 ∈ 1..5`, `x1 ∈ {0, 3, 4, 5}` and `x2 ∈ 0..5`,
the first call pushes `x1 ≥ 1`, which lands on 3, and carries 1 on to `x2`. The
second call finishes the job. Measured: five propagations, three effectful, to
reach `x1 ≥ 3, x2 ≥ 3` at the root (`probes/incidem.cc`). Over interval domains
and distinct variables one call is a fixpoint. Carrying `state.lower_bound()`
after each push would make it one over holes too, still on distinct variables. An idempotence claim would nonetheless be safe, since the
propagator machinery ignores claims when positions alias (`propagators.cc`,
around lines 113–120 and 780). See [Next steps](#next-steps).

**Self-disabling.** The pass ends by checking every adjacent pair for
`ub(v[i]) + step ≤ lb(v[i+1])`, and disables until backtrack when all of them
hold.

### Mutable state and incrementality

`None.` Nothing persists between calls. Every call is two sweeps and an
entailment check, each `O(n)` bounds reads, and there is nothing to cache that
would cost less to keep valid.

### Interior values and optional pruning

**Offers.** `None.` Every rule moves a bound, and at its fixpoint the sweep is
already generalised arc consistent on distinct variables, so there is no
stronger interior pruning to make optional.

**Observes.** **Nothing, on any variable.** The family's whole vocabulary is
bounds, which is the case that makes the mechanism pay: an `Increasing` in a
model is never a reason for anybody else's interior pruning to stay on. The
same argument [`comparison.md`](comparison.md) makes for a single comparison
applies to a chain of them.

### Robustness and limits

**Unbounded domains.** Every call is `O(n)` bounds reads whatever the width. The
number of calls can depend upon the width only where one variable is repeated
with both signs and another is repeated too; see below.

**Negative values and zero.** Tested: `increasing_test` runs `[−2, 1]`,
`[−1, 2]` and `[0, 3]`, and its random shapes reach from −3 to 7.

**Degenerate shapes.**

- *Empty, singleton, all constant:* covered by the test, per #254.
- *A repeated non-strict variable* is sound but not generalised arc consistent.
  `Increasing{x, y, x}` forces `x = y`, and the sweep brings their bounds
  together, but leaves a value of `x` whose partner is missing from `y`'s
  domain. The root probe below finds `bounds(D)` on every one of 3,000 random
  aliased instances, and GAC failing on 579 of them (seed 2; 596 at seed 1).
  That holds for plain repeats and same-sign views only.
- *A repeat through an opposite-sign view* bounds the variable to one side, which
  rule 3 infers. The fact-check's sweep over 3,000 aliased instances with `±1`
  views (`tmp/fd-ordering/factcheck2/increasing/chk2.cc`, `aliasviews`, seed 1)
  finds no `bounds(Z)` failure in any of the four classes, and every
  unsatisfiable instance fails at the root. Before #1144, `bounds(Z)` failed on
  129, 70, 120 and 74 (`Increasing`, strict, `Decreasing`, strict), and 11, 5, 10
  and 0 unsatisfiable ones were not failed at the root.
- *An impossible repeated pair* fails at the root, by rule 3. Before #1144 each
  call only pushed the variable's two bounds in, by how far the pair falls short,
  so over `0..10⁵` `StrictlyIncreasing{x, x}` and `Increasing{x + 1, x}` took
  50,001 propagations and `StrictlyIncreasing{x, y, x}` took 25,001.
- ***Two repeated variables, one of them with both signs, can miss a bound.***
  In `StrictlyDecreasing{−x₁ − 2, −x₀ + 1, x₁ − 3, −x₀ − 3}` with `x₀ ∈ 0..5` and
  `x₁ ∈ −2..2`, the root leaves `x₀ = 2`, which has no support. The first two
  terms and the last two each bound `x₀` by `x₁`, in opposite directions, and only
  their sum says `x₀ ≥ 3`. In a model of the sweeps and rule 3 checked against
  brute force on 500,000 random chains (up to six positions over up to three
  variables, 2026-12-31), the bounds were wrong, or an unsatisfiable chain was not
  failed, on 375 of the 98,368 with such repeats, and on none of the others. The
  same kind of repeat can cost the width: `Increasing{x, y, 10 − x,
  9 − y}` is unsatisfiable, but no two positions over one variable say so on their
  own. Over `±10⁵` it took 100,001 propagations, and 50,003 with rule 3's
  bounds.
- *A satisfiable repeat through a same-sign view* is harmless:
  `StrictlyIncreasing{x, x + 1}` holds for every `x` and takes two propagations
  at W = 10⁵.

**Overflow.** `prev_lb + step` and `prev_ub − step` go through
`Integer::operator+` and `operator−`, which throw `IntegerOverflow` rather than
wrap. A bound at `±2⁶¹` plus one is still in range.

### Interval efficiency

**Fine at any width**, by inspection. There is no loop
over values anywhere in `increasing.cc`.

1. **The propagation side.** Two `O(n)` sweeps and an `O(n)` entailment check,
   all bounds reads. No `each_value`, no `in_domain`, no `IntervalSet`.
2. **The reason side.** One order literal per inference, never per value. It
   is built as an `ExplicitReason` at the inference site, so only when an
   inference is made, and it is not guarded on `want_reasons()`. Its one
   literal is stored inline (`ReasonLiterals` is a `small_vector` with inline
   capacity 2), so there is no heap allocation, per inference or per call.
3. **The proof side.** One RUP line per inference, with no lemma and no second
   form, so there is nothing for a width gate to choose.
4. **The audit lane.** One row, `IncreasingChain`, pinned `Clean`:
   `Increasing{wide(p, 4)}`, four distinct plain variables over `0..10⁹`. It
   does not vary strictness, direction, repetition, holes or views. A repeat that
   costs calls rather than work per call is invisible to it, since the guard
   counts values walked per call, so `increasing_test` counts propagations for
   those instead (`run_wide_impossible_repeat_test`).

## Inference catalogue

Two rules, one per sweep, and a third that runs once at the root if a variable is
repeated. A conflict in a sweep is not a rule of its own: it arises when a sweep
pushes a bound past the other bound, and the tracker asserts the attempted
literal with its reason, exactly as for a successful push.

Three facts hold for the two sweep rules.

**Each is a bare RUP, licensed by JP 3.2 (comparison) and Theorem 2.9.** The
negated conclusion bounds one variable, the reason bounds its neighbour, and
the row between them is `v[i+1] − v[i] ≥ step` with `step ∈ {0, 1}`, which is
Theorem 2.9's precondition exactly. See
[`justification-techniques.md`](../justification-techniques.md). Views keep
the step in range because the row is written over the view's own proof
variable, as [above](#variable-kinds-and-views). So **Proof size** is one line
for both rules, and **Offline reconstructibility** is `offline` for both: a
plain RUP against the database needs nothing chosen. (A *hinted* RUP would
have to name the row, `@c[id][i]`.)

**There is one wire form.** `hints::Increasing`, `(constraint_id <id>)`, no
subhint and no payload. Measured on the probe enumerations: 121 annotations
for `Increasing` over five variables in `0..4`, 73 for the strict class over
`0..7`, every one that form.

**No justification reads `state`.** Rule 3's is the family's only
`JustifyExplicitly`.

### Rule: lower-bound-forward

- **Infers** — `v[i] ≥ lb(v[i−1]) + step`, for `i` from 1 up, where the
  `lb(v[i−1])` carried is the bound the previous push asked for, when there was
  one.
- **Fires when** — any variable's bounds move, in the chain sweep's forward
  pass.
- **Strength** — `GAC` on distinct variables, together with rule 2. At the
  fixpoint of both sweeps, `lb(v[i]) + step ≤ lb(v[i+1])` and
  `ub(v[i]) + step ≤ ub(v[i+1])` for every `i`. A value `a` of `v[k]` is then
  supported by taking every earlier variable at its lower bound and every later
  one at its upper bound: `lb(v[k−1]) ≤ lb(v[k]) − step ≤ a − step`, and
  `ub(v[k+1]) ≥ ub(v[k]) + step ≥ a + step`, and each of those is a domain
  value. Holes cannot remove this support, since it uses only bounds. On a
  **repeated** variable it is `bounds(D)`, not `GAC`, for plain and same-sign
  repeats, and with rule 3 usually `bounds(Z)` through an opposite-sign view (see
  [Robustness](#robustness-and-limits)). Checked by brute force at the root
  over random domains with holes (`tmp/fd-ordering/ordcheck.cc`, 3,000
  instances per class): no GAC failure on distinct variables in any of the four
  classes (seed 1), and on plain repeated variables GAC failing on 579 of 3,000
  (`Increasing`, seed 2) with `bounds(D)` holding on all of them.
  `increasing_test` also checks GAC at every node, on domains that start as
  intervals and gain holes from the test brancher (see
  [Tests](#tests)).
- **Algorithm** — one pass over `v`, `O(n)` bounds reads. Carrying the asked-for
  bound rather than the landed one is why the pass is not a fixpoint over holes
  (see [Propagator inventory](#propagator-inventory)).
- **Why it is true** — `v[i−1] ≥ L` and `v[i−1] + step ≤ v[i]` give
  `v[i] ≥ L + step`.
- **Proof technique** — `RUP`, by **JP 3.2**, licensed by **Theorem 2.9** with
  `B = step ∈ {0, 1}`: the negated conclusion `v[i] < L + step`, the reason
  `v[i−1] ≥ L`, and the row between them are 2.9's triple.
- **Reason** — `{v[i−1] ≥ L}`, one literal. Minimal. Not guarded on
  `want_reasons()`, but built only when the push is made.
- **Assertion** — `v[i] ≥ L + step ∨ ¬(v[i−1] ≥ L)`. On a view, measured at
  `Inferences`:
  ```
  a 1 ~i[x[0]][ge2] 1 p[0_view_of_x[1]_plus_1][ge2] >= 1::increasing:((constraint_id _1));
  ```
  A failed push asserts the same shape; the conflict is closed by the backtrack.
- **Hint** — `hints::Increasing`: `originator`, the `ConstraintID`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line per inference, whatever the width.
- **Gaps** — `None.`
- **Tightness** — `Not shown.` No mutation lane exists for this family, which
  is an ordinary answer per [`TEMPLATE.md`](TEMPLATE.md). The corruption to try
  is the obvious one: drop the reason literal.

### Rule: upper-bound-backward

- **Infers** — `v[i] ≤ ub(v[i+1]) − step`, for `i` from `n − 2` down, carrying
  the asked-for bound as rule 1 does.
- **Fires when** — any variable's bounds move, in the backward pass, after the
  forward pass.
- **Strength** — `GAC` on distinct variables, with rule 1; see there.
- **Algorithm** — one pass over `v` in reverse, `O(n)` bounds reads.
- **Why it is true** — `v[i+1] ≤ U` and `v[i] + step ≤ v[i+1]` give
  `v[i] ≤ U − step`.
- **Proof technique** — `RUP`, by **JP 3.2**, licensed by **Theorem 2.9**, as
  rule 1 with the roles of the two bounds exchanged.
- **Reason** — `{v[i+1] ≤ U}`, one literal. Minimal.
- **Assertion** — `v[i] < U − step + 1 ∨ ¬(v[i+1] ≤ U)`. Measured at
  `Inferences`:
  ```
  a 1 ~p[1_neg_view_of_x[2]_plus_5][ge5] 1 i[x[3]][ge5] >= 1::increasing:((constraint_id _1));
  ```
- **Hint** — `hints::Increasing`: `originator`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line per inference.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: repeated-variable

(Rule 3, in an initialiser, once per pair `find_repeats()` lists.)

- **Infers** — for positions `i < j` over one underlying `u`, with offsets `b_i`
  and `b_j`, let `s = b_j − b_i − step·(j − i)`. With the same sign, a
  contradiction if `s < 0`, and otherwise nothing. With opposite signs,
  `u ≤ ⌊s / 2⌋` if `i` is the plain one, and `u ≥ −⌊s / 2⌋` if `j` is.
- **Fires when** — at the root.
- **Strength** — all that the pair says on its own.
- **Algorithm** — constant time per pair, at most two pairs per position.
- **Why it is true** — the rows from `i` to `j` sum to
  `v[i] + step·(j − i) ≤ v[j]`, in which `u` cancels or is doubled.
- **Proof technique** — `pol`: the sum of those rows, each in its deview form.
  With the same sign that is `0 ≥ 1`. With opposite signs it is divided by 2 and
  added to the definition of the negated conclusion's order atom, which leaves a
  unit clause.
- **Reason** — none.
- **Hint** — `hints::Increasing`: `originator`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one `pol` of `j − i` rows and one RUP per pair that says
  something new.
- **Gaps** — `None.`
- **Tightness** — by hand: citing a descending chain's rows in the wrong order
  makes VeriPB reject `increasing_test`'s repeated shapes.

## Evidence

### Tests

- **`increasing_test`** (`increasing_constraint`, plus
  `increasing_constraint_view_mixed` and, since #1208, its `_view_mixed_late`
  twin, which posts a vacuous row over each view after the constraint): for each
  of the four classes, a fixed
  list of shapes (trivial, pairs, triples, a negative range, tight strict
  chains, length five, constants mid-chain, all-constant chains per #254) and
  five random shapes of two to five variables, each a range whose lower bound is
  in `−3..3` and which is two to four wider, or a constant in `−3..7`. Each runs with and
  without proofs under `solve_for_tests_checking_gac`, so every value left in a
  domain at every node is checked against the solution set. VeriPB runs when it
  is on the path. Seeded (`--seed`).
- **Duplicate-variable runs**, bare lanes only: `{x, x}`, `{x, x, y}` and
  `{x, y, x}` over `1..5` and `1..4`, under plain `solve_for_tests`, so full
  enumeration and the proof but no consistency check.
- **Repeats through views**, bare lanes only, since #1144: 16 fixed shapes and 40
  random ones over one to three variables, checked at every node for `bounds(Z)`
  where it holds (`run_repeats_test`), and one fixed shape where it does not; and five impossible chains over `±10⁵`, which must take no
  more than 10 propagations.
- **`scp_chain_{increasing,strictly_increasing}_{sat,unsat}`,
  `scp_chain_decreasing_sat`, `scp_chain_strictly_decreasing_unsat`:** see
  [Cake conformity](#cake-conformity).
- **MiniZinc:** `increasing/basic.mzn`, `increasing/strictly_increasing_basic.mzn`,
  `increasing/decreasing_basic.mzn` and `increasing/strictly_decreasing_basic.mzn` (`increasing.mzn` and
  `decreasing.mzn` before #1178 renamed them; the ctest names are unchanged),
  compared against the reference solver. Since #1178 the two descending lanes
  carry `--fzn-count 1` guards on `glasgow_increasing_int` and
  `glasgow_strictly_increasing_int` (`minizinc/tests/increasing/CMakeLists.txt:15`, `:35–36`),
  so they fail if the family stops being reached. #1178 added
  `minizinc-decreasing-shapes` (int, enum, expression, mixed-literal,
  negatively indexed 2-D, strict and bool arrays, guarded at 5, 2 and 1 posts
  of the three builtins), `minizinc-decreasing-reif` (reified and
  half-reified forms still flatten), `minizinc-decreasing-trivial` (lengths 0
  and 1 under `<->` and `->`), `minizinc-decreasing-empty-halfnot`, and
  `minizinc-decreasing-empty-not` and `minizinc-strictlydecreasing-empty-not`
  (`--unsatisfiable`, settled while flattening, so no proof;
  `minizinc/tests/increasing/CMakeLists.txt:17–31`).
- **XCSP3:** `ordered_strict.xml`. (`ordered_lengths.xml` exercises the linear
  decomposition, not this family.)
- **Audit lane:** the `IncreasingChain` row; see [Interval
  efficiency](#interval-efficiency).

**Runtime caps.** No lane sets or clears one, and the default caps **never
fire** on this family: 184 runs in the bare lane and 168 in `view_mixed`, all
complete (`GCS_TEST_MAX_SOLUTIONS=300 GCS_TEST_MAX_RECURSIONS=1500
increasing_test --seed=1`, and the same with `--view-position=mixed`, at
`c9ceea25`). So the capped and uncapped runs check the same thing here.

**Tightness:** no mutation lane, and no refusal shown by hand.

**What the tests do not cover.**

- **Holey initial domains.** Every tested domain starts as an interval. Holes
  made by branching do reach the per-node GAC check: the shared test brancher
  uses `value_order::reject_random_interval`, and rejecting an interior
  interval leaves a hole. Under the branching pair of `--seed=1`
  (`variable_order::random(p, 1)`, `reject_random_interval(2)`), a
  three-variable `Increasing` over `0..3` has a hole at 13 of its 19 trace
  callbacks, and at 8 to 14 of 19 across seeds 1, 2, 3, 7 and 42
  (`tmp/fd-codex-1005/ordering/probes/holes.cc` and, for the seed range,
  `holes_seed.cc`: standalone probes of the brancher, not counts from inside
  `increasing_test`). No test posts a
  second constraint, so holes made by another constraint are not exercised;
  the root probe above covers explicitly holey initial domains.
- **Real instances:** none ported.

### Benchmarks and examples

- **In the repository:** no example or benchmark posts this family.
- **Corpus:** 23 `increasing_int` and 5 `increasing_bool` posts across 11 of
  the 285 flattened MiniZinc Challenge models (one instance each;
  `tmp/fd-ordering/scan_corpus.py`), none of them strict. That corpus was
  flattened before #1178, when an int `decreasing` arrived as pairwise
  `int_lin_le`, so it cannot say how many were written that way, or count them
  here; a fresh flattening would show them as `glasgow_increasing_int` over a
  reversed array. A bool `decreasing` arrives as
  `increasing_bool` over the reversed array, so the 5 `increasing_bool` posts
  may include decreasing ones. Chains are 2 to 17
  variables for `int`, up to 65 for `bool`. One more model is missing from that
  corpus because its data are JSON: `gt-sort` 2025, whose 7-element instance
  posts three `strictly_increasing` chains (flattened by hand,
  `tmp/fd-ordering/mzn/gtsort.fzn`). The family is never a meaningful share of
  a solve: on `yumi-static` 2022, its busiest user, it takes about 8,100 calls
  and 1 ms of a 10 s run (8,093 and 8,088 in two runs;
  `GCS_PROPAGATOR_STATS=time`).
- **For CPU:** the strictly increasing enumeration below, which reaches both
  rules and nothing else, and has a known solution count, `C(D, n)`.
- **For proof verification:** the same enumeration at `n = 4`, with `D` from 8
  to 32 (below). It grows with the solution count, so pick `D` by the budget.

### CPU performance

*Release build of `c9ceea25` (GCC 15.2.0, `-O3 -march=native`); Gecode 6.3.0,
built locally; fataepyc-10, boost off, pinned with `taskset -c 4`,
`GLIBC_TUNABLES` fixing the malloc thresholds; median of five runs; wall time
of the whole solve, proofs off; 2026-09-29.*

Enumerating every strictly increasing sequence of length `n` over `0..D−1`,
branching in input order on the smallest value (`inc_gcs.cc`,
`inc_gecode.cc` in `tmp/fd-ordering/bench/`). Every model here is generalised
arc consistent, so none of them fails, and each search is depth-first, in input
order, smallest value first, so all three enumerate the same solutions in the
same order. The searches are not the same tree: GCS's
`smallest_first` gives a variable one child per value, where Gecode's
`INT_VAL_MIN` branches in two (`x = min`, `x ≠ min`), so the internal nodes,
the intermediate domains and the propagation work differ, as the node counts
below show.

| n | D | Solutions | GCS `StrictlyIncreasing` | GCS, `n − 1` `LessThan` | Gecode `rel(x, IRT_LE)` |
|---|---|---|---|---|---|
| 10 | 20 | 184,756 | 0.212 s | 0.238 s | 0.084 s |
| 12 | 22 | 646,646 | 0.827 s | 0.924 s | 0.307 s |

| n | D | GCS recursions | GCS propagations, chain | GCS propagations, pairs | Gecode nodes | Gecode propagations |
|---|---|---|---|---|---|---|
| 10 | 20 | 277,134 | 160,446 | 379,712 | 369,511 | 245,352 |
| 12 | 22 | 999,362 | 629,850 | 1,595,673 | 1,293,291 | 861,852 |

- **GCS takes 2.5 to 2.7 times Gecode's time to enumerate the same
  solutions.** This is a whole-solve enumeration comparison under the two
  branching schemes above, on a benchmark with no failures, so it measures the
  search loop, the branching and the solution callback as much as the
  propagator. It is not the identical-tree comparison #868 asks for: the
  branch decisions were not aligned, and no tree was compared. It was done by
  hand with an API-level Gecode driver rather than through the harness in
  [`cross-solver-benchmarking.md`](../cross-solver-benchmarking.md).
- **The chain takes 10.9% and 10.5% less time than the pairs** (the pairs take
  11 to 12% longer; the fact-check's re-run gives 9.9% and 10.0% less), with
  2.4 to 2.5 times fewer propagations: one call sweeps what the pairs pass
  along one propagation at a time. That is the case for the class existing at
  all. Gecode's column is a chain too: `rel(x, IRT_LE)` posts one n-ary
  `NaryLqLe` propagator (`gecode/int/rel.cpp`), so the comparison is chain
  against chain.
- **What the benchmark does not exercise:** conflicts (there are none), the
  descending classes (which are the same code reversed), repetition, views and
  holes.

### Proof performance

*Same build and machine. `inc_gcs chain 4 D p`: `StrictlyIncreasing` over four
variables in `0..D−1`, all `C(D, 4)` solutions, VeriPB 3.0.2 with
`--force-checked-deletion`.*

| D | Solutions | Lines, `Off` | Bytes, `Off` | This family's lines | Share | VeriPB, `Off` | Lines, `Inferences` |
|---|---|---|---|---|---|---|---|
| 8 | 70 | 972 | 28.7 KB | 58 | 6.0% | 0.01 s | 622 |
| 16 | 1,820 | 16,134 | 452 KB | 562 | 3.5% | 0.27 s | 13,306 |
| 32 | 35,960 | 280,138 | 7.88 MB | 4,962 | 1.8% | 11.8 s | 238,706 |

"This family's lines" is the count of `a` lines carrying the `increasing` hint
at `Inferences`, which is one-for-one with the rule firings, since each is one
RUP at `Off`. **The family writes one line per inference, and almost nothing
else is its.** At `D = 32` the fully justified proof is 80,482 `del`, 76,415
comment, 45,420 `rup` (of which 4,962 are the family's and the rest
backtracking), 41,157 `core`, 35,960 `solx`, 472 `red` and 228 `pol` lines.
The proof is an enumeration proof: its size tracks the solution count, and the
chain is a rounding error in it.

**Assertion levels.** At `Off` every probe proof verifies, for all four classes
and the view shape (`probes/fam.cc`, `probes/runfam.sh`). At `Definitions` and
`Inferences` VeriPB accepts each proof with `s UNDER ASSERTIONS`, not
`VERIFIED`: every one of this family's inferences is an `a` line there (121 of
121 at `Definitions` for `Increasing` over `0..4`), so only `Off` checks the
family. At `Links` none is accepted: each fails at a `solx` step, which is
generic rather than this family's, since other families' probes fail at `Links`
the same way. Of the `Inferences` assertions, 121 of 443 (`Increasing`, `0..4`)
and 73 of 220 (strict, `0..7`) carry this family's hint; the rest are the
search's own.

## Status, gaps, and next steps

### Proof-logging gaps

`None.` Every inference is justified at `Off`, and the propagator is the same
with proofs on or off.

### Known limitations

- **A non-strict chain that repeats a variable is only bounds consistent** on
  it: `Increasing{x, y, x}` forces `x = y` but does not remove the values of
  one that the other lacks.
- **Two repeated variables, one of them with both signs,** can miss a bound, and
  can still take time proportional to their domains to fail (see
  [Robustness](#robustness-and-limits)).
- **A reified `increasing` or `decreasing` from MiniZinc over an empty
  array was wrong** until #1006, which replaced the three reified
  decompositions below with copies that decide an empty array first; every
  model in #1186 now gets the right answer, and the lanes
  `minizinc-increasing-reif-empty`, `-increasing-empty-not` and
  `-decreasing-bool-empty-not` pin them. What follows is the history. The
  standard library decomposes them into reified comparisons, and over an
  empty array that decomposition is wrong (#1186, upstream's): `r <-> increasing(e)` is
  unsatisfiable on every solver #1186 tried, and on this solver
  `r <-> decreasing(e)` over a bool array is too. The worst case is a wrong
  solution count that proofs do not catch: `not decreasing(e)` over an empty
  `var bool` array has two solutions on this solver, on 2.9.7 and 2.10.1,
  where it should be unsatisfiable, and VeriPB verifies the enumeration proof
  of either flattening, since the flattened model is already wrong. MiniZinc
  does warn while flattening ("undefined result becomes false in Boolean
  context", from the stdlib's `fzn_increasing_bool_reif.mzn`) (`0a5b4ec6`;
  `tmp/fd871-comments-1008/ordsmall/probes/mzn/boolnotdec.mzn`). An int or
  enum `decreasing` over an empty array is kept right by `redefinitions.mzn`'s
  length guard.
- **An `increasing` in a model is invisible to `--difference-logic`,** though
  its rows are exactly difference constraints.

### Next steps

1. **Decide a repeated variable at install** (#1144). **Done**, at the root, as
   rule 3. Not done: a satisfiable non-strict repeat makes everything between the
   two positions equal, for which Gecode posts `NaryEqBnd` (`NaryLqLe::post`,
   `gecode/int/rel/lq-le.hpp`, lines 208–235 in 6.3.0).
2. **Route MiniZinc's `decreasing` to the family.** **Done by #1178,** much
   as proposed below, with one addition: the overloads decide an array of
   length 0 or 1 as `true` at flattening time, which #1178's review found
   was needed because the stdlib's `_reif` decompositions are wrong over an
   empty array (#1186). The dead files are deleted and the two test files
   renamed `increasingtest.mzn` and `decreasingtest.mzn`; see
   [Tests](#tests). The proposal, as the audit wrote it: append to
   `minizinc/mznlib/redefinitions.mzn`:
   ```
   include "increasing.mzn"; include "strictly_increasing.mzn";
   predicate decreasing(array [$X] of var $$E: xs) = increasing(reverse(array1d(xs)));
   predicate strictly_decreasing(array [$X] of var $$E: xs) = strictly_increasing(reverse(array1d(xs)));
   ```
   Tested in scratch, not in the repository
   (`tmp/fd-ordering/factcheck2/increasing/ovl/mznlib_E`): on 2.9.7 and
   2.10.1, with no warnings, int, enum and expression arrays reach the family;
   bool and opt arrays flatten as before; reified forms still decompose; and
   the four repository tests give their 10 solutions each. The parameter name
   `xs` is load-bearing: named `x`, the overloads disagree with the standard
   library's on the parameter name, and 2.10.1 warns about it. Plain `var int`
   overloads calling the `glasgow_*` builtins directly are not enough: they
   break `r <-> decreasing(x)`, which then fails to flatten on both versions.
   Then delete the three dead `fzn_*decreasing*` files, and consider renaming
   `minizinc/tests/increasing.mzn` and `decreasing.mzn`, whose file names
   shadow the standard library's, with a warning on both versions. Small.
   Filed as #1146.
3. **Carry the landed bound, not the asked-for one.** Reading `lower_bound()`
   after each push makes one call a fixpoint over holes, which saves the
   re-run the probe shows. Trivial; not worth an issue on its own, but it
   should come with the idempotence claim it would then support.
4. **Label the rows `@c[id][i]`, in the user's order.** **Done** (#1144).
5. **Let the difference-logic presolver lift a chain.** Its donor enumeration
   is by class, and needs a labelled row per edge, which it now has.
   Whether it would ever help is empirical: no corpus model where the chain
   matters has been found. Not worth an issue yet.

## Prior art

Nobody publishes a propagation algorithm for a monotone chain as such: it is the
conjunction of binary comparisons, and a solver either posts it that way (the
MiniZinc standard library does) or propagates the chain as one, as here.
Gecode's `rel(home, x, IRT_LE)` on an array posts one n-ary chain propagator,
`Rel::NaryLqLe` (`gecode/int/rel.cpp`, `rel.hh`), reversing the array for `>`
and `≥`. The proof side is the comparison's, JP 3.2 in Matthew McIlree's
thesis, and there is nothing new in it.

## Further reading

- [`comparison.md`](comparison.md): the binary case, the same theorem, and the
  `#1088` check this family lacks.
- [`justification-techniques.md`](../justification-techniques.md): JP 3.2 and
  Theorem 2.9's `B ∈ {0,1}` boundary.
- [`view-proof-logging.md`](../view-proof-logging.md): why a view's offset does
  not move a row's constant.
