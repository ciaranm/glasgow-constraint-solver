# Proof logging for `Cumulative`

This document explains how the `Cumulative` propagator's three inferences
are backed by VeriPB proofs. The technique generalises beyond cumulative
to any constraint whose propagator reasons about a *load profile* over a
set of integer variables with constant coefficients (binPacking,
disjunctive, energetic-time-table extensions).

For the constraint itself — the basic case, the OPB encoding, the
time-table algorithm — read `gcs/constraints/cumulative/cumulative.{hh,cc}`. For
the broader proof-logging framework (justifications, the OPB scaffold,
`emit_rup_proof_line_under_reason`), read [`constraints.md`](constraints.md).

## What is and is not covered

Worth stating plainly, because "we can certify cumulative scheduling" is an
easy thing to write and a wrong thing to claim. Certified here: **time-tabling**
(the overflow check, both bound pushes and the height rule), the **overload
check** and the window-energy lemma under it, **derived-constraint inference**
(capacity strengthening, conflict cliques, lifted cover cuts), and **makespan
lower bounds** — over optional tasks and over variable durations, heights and
capacities.

Also certified, off by default: **edge-finding**, in both directions, under
`CumulativeRules::edge_finding`, **time-table extended edge-finding** (TTEF)
under `CumulativeRules::time_table_edge_finding`, **energetic edge-finding**
(#755) under `CumulativeRules::energetic_edge_finding`, **not-first / not-last**
under `CumulativeRules::not_first_not_last` and, in the published detection,
under `CumulativeRules::not_first_not_last_published` (#746), and the two
elastic rungs of the overload check, **(TTHE-OC)** and **(KAOC)** (#550, and
over variable heights since #1114), under `CumulativeRules::elastic_overload`
and `CumulativeRules::knapsack_overload`. See the sections below.

Not here: energetic reasoning proper, the energetic check and its bound
adjustments as Baptiste, Le Pape and Nuijten state them. Energetic edge-finding
counts the same guaranteed energy, but over edge-finding's windows and towards
edge-finding's conclusions. The claim to make is "a wide range of commonly used
techniques", not completeness. The Open follow-ups section at the end says what
is still open.

## What's hard about it

The TT propagator on its own is textbook. The proof-logging is not: the
inference "task `j` cannot start at any `s ∈ [cur_lb, new_lb−1]`" hinges
on a *disjunctive* fact

```
∀ blocked t.    s_j > t   ∨   s_j ≤ t − l_j
```

— and that disjunction is exactly the shape memory flags as a hazard
(`X ∉ [a, b]` as one Boolean breaks RUP-closure under backtrack-from-guess).
So we can't reify the blocked-time fact as a single flag.

The way out is *chained bound pushes under extended reason*: at each
blocked time `t_i` in turn, we use the lower-bound work the previous
chain step did to close the disjunction's lower branch, leaving only
the upper branch `s_j > t_i` to derive.

## The OPB scaffolding (recap)

For every task `i` and every time `t` in its possible-active window,
`define_proof_model` emits three fully-reified flags:

| Flag                  | Reification                                                  |
|-----------------------|--------------------------------------------------------------|
| `before_{i,t}`        | `s_i ≤ t`                                                    |
| `after_{i,t}`         | `s_i ≥ t − l_i + 1`                                          |
| `active_{i,t}`        | `before_{i,t} ∧ after_{i,t}` (AND-gate over the two)         |

and, for each `t` in the union of possible-active windows, a single
time-table constraint

```
C_t :    Σ_i  h_i · active_{i,t}   ≤   capacity .
```

All three inferences below cite these flags and `C_t` lines by handle —
the `Cumulative` class stores them as private members (`_before_flags`,
`_after_flags`, `_active_flags`, `_capacity_lines`) so `install_propagators`
can capture them in the propagator closure.

That was the time-indexed encoding, and it is no longer what the OPB holds.
Since #780 the only encoding `Cumulative` ships is the start-checkpoint one: the
per-`(i, t)` flags are defined inside the proof when something first cites them,
and each `C_t` is derived in the proof from the start-checkpoint rows rather
than written to the OPB. The inferences below cite the same flags and rows,
and the run steps (#1237) of a bound push or a presence falsification also
cite that task's own start-checkpoint row;
[The start-checkpoint encoding, beside the time-indexed one
(#780)](#the-start-checkpoint-encoding-beside-the-time-indexed-one-780) says how
they come to exist.

## Inference 1 — `mand_load[t] > capacity ⇒ contradiction`

### Semantics

For each task `i`, the *mandatory part* is the half-open interval
`[lst_i, eet_i) = [ub(s_i), lb(s_i) + l_i)`. It's non-empty iff
`l_i > ub(s_i) − lb(s_i)`. Any feasible `s_i` puts the task active
at every `t ∈ [lst_i, eet_i)`, so `active_{i,t}` is forced to 1 by
unit propagation from the bound literals `s_i ≥ lb(s_i)` and
`s_i ≤ ub(s_i)`.

If `mand_load[t] = Σ_{i mandatory at t} h_i > capacity`, then `C_t`
can't be satisfied: the mandatory tasks alone already overflow.

This contradiction runs whatever the rule selection is, and
`CumulativeRules::time_table = false` switches off only the bound pushes
of inferences 2 and 3. At an all-fixed leaf every present task's
mandatory part is its whole active interval, so this scan is what makes
the propagator a checker. Nothing else is: the overload check only
speaks about eligible tasks against a constant capacity. When it was
gated on the rule, two unit tasks of length 2 on capacity 1 with starts
in `{0, 1}` (direct-only encoded, so outside the overload check) had
all four overlapping assignments accepted (#1037). `Disjunctive`'s
mandatory-overlap contradiction is unswitchable for the same reason.

### Proof emission

In the `JustifyExplicitly{…, ThenRUP::Yes}` emit callback:

1. For each task `i` mandatory at `t`, emit three RUPs under the
   bounds reason:
   ```cpp
   rup before_{i,t} >= 1   ;
   rup after_{i,t}  >= 1   ;
   rup active_{i,t} >= 1   ;
   ```
   The intermediate `before`/`after` lines are necessary because
   VeriPB UP cannot chase through the AND-gate of `active`'s
   reverse-half in one step.

2. Emit a single `pol`:
   ```
   pol  C_t  L_1 h_1 * +  L_2 h_2 * +  ...  ;
   ```
   where each `L_i` is the line ID returned by the active-pinning
   RUP. The result, evaluated against the bounds reason, is a
   trivially-false PB constraint (max LHS `< Σ h_i − capacity + Σ h_j`
   for non-mandatory `j`). The framework's wrapping RUP step closes
   the contradiction.

This is the "vanilla" shape: one blocked time, no chaining, no
extended reasons. The other two inferences are built on top of it.

## Inferences 2 & 3 — bound pushes

### Setup

After the mandatory-overflow check passes, the propagator scans, for
each unfixed task `j` and each candidate start `s`, whether
*"placing `j` at `s` is feasible"*. Concretely, `fits_at(s)` is false
iff there's some `t ∈ [s, s + l_j − 1]` with

```
mand_load[t] − h_j · [t ∈ mand_j] + h_j   >   capacity .
```

Call such a `t` **blocked for `j`**. The propagator sweeps `s` upward
(for `lb`-push) or downward (for `ub`-push) until `fits_at(s)` holds,
and pushes `s_j`'s bound to that fitting value.

For each blocked `t`, the underlying fact is

```
s_j ∉ [t − l_j + 1, t]      ⇔      s_j > t   ∨   s_j ≤ t − l_j .
```

Both branches are needed; neither alone gets us anywhere generic.

### The chain idea

Walk the bound one blocked-time at a time. At step `i`, we hold a
*running bound* `B_{i−1}` already established by previous steps
(initially the original bound from the reason). For the step's `t_i`:

- If `t_i − l_j + 1 ≤ B_{i−1}` (the *precondition*), then the lower
  branch `s_j ≤ t_i − l_j` is incompatible with `s_j ≥ B_{i−1}`,
  closing it. The remaining branch gives `s_j ≥ t_i + 1`.
- Symmetrically for `ub`-push, with `B_{i−1}` an upper bound and the
  precondition `t_i ≥ B_{i−1}` closing the *upper* branch
  `s_j ≥ t_i + 1`, leaving the lower one `s_j ≤ t_i − l_j`.

So the proof advances the bound exactly one blocked-time per step,
threading the previous step's intermediate fact into the next step's
preconditions. The chain terminates at `new_lb` (or `new_ub`).

### Step structure (shared)

The per-step proof emission is the same shape for both `lb`-push and
`ub`-push, with only the *extended-reason literal* and the *intermediate
fact* differing:

| Push     | Extended literal `ext_lit`            | Intermediate fact deposited |
|----------|---------------------------------------|------------------------------|
| `lb`     | `s_j ≥ t + 1`                          | same                         |
| `ub`     | `s_j < t − l_j + 1` (= `s_j ≤ t − l_j`) | same                         |

`ext_lit` is the *negation* of the literal we want to add to the
reason ("task `j` is active at `t` given its bounds-so-far") — it's
what appears as an extra disjunct in PB-form reified lines.

A single helper `emit_chain_step` in `cumulative/cumulative.cc` emits the four
sub-pieces below, parameterised by `j`, `t`, the contributing tasks,
`ext_lit`, and whether this is the last step.

**(a) Mandatory tasks at `t` (other than `j`):** the same three RUPs
as inference 1, under the bounds reason. Each pins `active_{i,t} = 1`.

**(b) Task `j` itself, under the EXTENDED reason `{bounds ∪ ¬ext_lit}`:**
three RUPs of the same shape, but each line has `ext_lit` appended as
an extra disjunct:

```cpp
rup  1·before_{j,t}  + 1·ext_lit  >= 1  [reified under bounds reason] ;
rup  1·after_{j,t}   + 1·ext_lit  >= 1  ;
rup  1·active_{j,t}  + 1·ext_lit  >= 1  ;
```

PB-form: "if the bounds reason holds AND `¬ext_lit` holds, then the
flag is 1". VeriPB checks each RUP by negating the goal — including
`ext_lit = 0` — which together with the bounds reason brings it back
into the same UP chain as inference 1.

**(c) A `pol` combining `C_t` with the scaled `active = 1` lines for
every task in `(M_t ∪ {j})`:**

```
pol  C_t  L_1 h_1 * +  ...  L_k h_k * +  L_j h_j * +  ;
```

Critically, the `j`-line carries the `ext_lit` baggage from step (b),
so after cancellation against `C_t` the `pol` result is dominated by
the term `(M_t + h_j − capacity) · ext_lit` plus negated-reason terms.
Under the bounds reason, the negated-reason terms vanish, leaving a
unit-strength constraint that forces `ext_lit = 1` — i.e., the new
bound.

**(d) If this isn't the last step**, deposit `ext_lit = 1` as an
explicit RUP under reason. This is the *intermediate fact* that
subsequent steps' (b)-lines depend on for their preconditions to
close.

### Why this works mechanically

The pol-derived constraint at step `i` has the form
```
(M_{t_i} + h_j) · ext_lit + Σ h_? · ¬active_{l,t_i}  +  K · [¬reason-block]  ≥  S
```
with `S − max(LHS_under_reason) > 0`. Under the bounds reason,
`[¬reason-block] = 0`. So:
- If `step + 1 < chain.size()`: a separate RUP for `ext_lit ≥ 1`
  under reason closes via UP (`ext_lit = 0` would force the LHS
  below `S`).
- If this is the last step: the framework's wrapping RUP for the
  inference negates the target literal (which is exactly `ext_lit`,
  since `ext_lit` *is* the new-bound literal), gets `ext_lit = 0`
  under reason, and the same pol-derived constraint produces the
  conflict via UP.

### Chain construction (asymmetric)

The two chains pick different `t`s at each step to advance as far as
possible:

| Push    | Window scanned                                | Pick                  |
|---------|-----------------------------------------------|-----------------------|
| `lb`    | `[B_{i−1}, B_{i−1} + l_j − 1]`                | largest blocked `t`   |
| `ub`    | `[U_{i−1}, U_{i−1} + l_j − 1]`                | smallest blocked `t`  |

(Both windows are the same shape — the active window of `j` placed at
the running boundary — but "largest first" / "smallest first" matches
which end of `s_j` we're tightening.)

Where the pushed task has a start-checkpoint row, a step may instead rule
out a whole run of starts at once; see "Run steps", below.

### Edge case: `j` is itself mandatory at some `t`

The blocked-time condition `mand_load[t] + h_j > capacity` requires
`t ∉ mand_j` (otherwise it reduces to `mand_load[t] > capacity`, which
inference 1 would already have caught). So blocked `t`'s for `j`
never include `j`'s own mandatory part; the contributing list never
mentions `j`; no aliasing in the pol.

### Run steps: a whole run of starts against one row (#1237)

A chain step rules out the starts whose window reaches one blocked time
point. For a short task that is a handful of starts per step, so a task of
length 1 pushed across a plateau of width `W` took `W` steps --- and each
step cites a time point nothing has cited before, which is where most of
the cost was: the point's flag definitions and the recovery of its `C_t`
(see "Recovering `C_t` from the checkpoints" below), about 59 proof lines a
point. #1237's probe pushes a task of length 1 by 5,000 (`H = 10,000`),
and its proof was 295,048 lines at `7e1c4178`.

The per-time rows cannot do better, since each of them speaks about one
point. The pushed task's own **start-checkpoint row** can: `C^start_j` says
the load at the moment `j` starts is within the capacity, *wherever* that
is. So if some tasks `K`, present and of constant height, all satisfy

```
ub(s_i) <= lo     and     lb(s_i) + lb(l_i) >= hi       for every i in K
h_j + Sum_K h_i > capacity
```

then every start in `[lo, hi)` puts `j` beside all of them and does not
fit, and one step says so. The step's `pol` is `C^start_j`, plus for each
`i` in `K` three clauses at `h_i` that cancel `sact_{i,j}` (below), plus
`j`'s own diagonal term where the encoding minted a flag for it; and what
is left is dominated by the `ext` literal exactly as in a per-time step,
which the next step's deposit or the push's wrapping RUP closes. The lb direction runs from
the running bound `lo = B` and concludes `s_j >= hi`; the ub direction
runs down from `hi = U + 1` and concludes `s_j < lo`. Either way the
running bound is one of the two start literals the pins need, and `ext`
is the other.

**Cancelling a pair term.** The reverse half of `sact_{i,j}` is the
clause `sact_{i,j} \/ ~sb_{i,j} \/ ~sa_{i,j} [\/ ~present_i]`, so it
goes into the step's `pol` as it is, beside a clause for each conjunct.
Those are reified on the *difference* of two starts, which no order
literal speaks about by itself, so unit propagation cannot reach them from
the reason the way it reaches a per-time `before_{i,t}`. Each is one
`pol`: the flag's reverse half, plus the defining halves of the order
literals that bound the difference (`s_i <= ub(s_i)` and `s_j >= lo` for
`sb`; `s_i >= lb(s_i)`, `l_i >= lb(l_i)` and `s_j < hi` for `sa`),
saturated. The starts cancel and leave a clause; added at `h_i` beside the
`sact` half, `sb` and `sa` cancel too, and what remains of the three is
`sact_{i,j}` against the reason and the run's two start literals, one of
which is `ext` and the other the running bound. There is no per-task
`rup`, which a first version had, spelling out the whole reason once per
cited task; a Fable consult pointed out the half was already a clause. A
constant start or length has no literal and is already a number on the
row. The diagonal's half is a clause too, unless the pushed task's length
is a variable, which is cancelled the same way against `l_j >= lb(l_j)`
first. A fixed task's reason is its value, `s_i = c`, rather than its two
bounds; the order literals cancelled against are reached from that
through the value's own definition, which the closing RUP propagates.

**Choosing.** At each step the chain asks both kinds of step how far they
reach, counting nothing past the chain's target, and takes the further,
and the run on a tie, since it never needs a time point recovered. A run's `K` is taken greedily from the tasks
mandatory at the running bound: by latest completion going up, by earliest
latest-start going down, until the heights overflow. So the run reaches the
first completion (or the last latest-start) among the tasks it keeps, and
keeps the ones that stay longest. A task too tall for the resource on its
own takes nothing, and its run reaches the target in one step. The chain
is now proportional to the profile's plateaus rather than to the distance:
the issue's push is one step, 41 lines from its comment to its deletions in
a 63-line proof, the same at every `H` from 10³ to 10⁶ (measured at
`86caad24`).

**What a run does not speak about**, and leaves to per-time steps: a
pushed task or cited task of variable height (its contribution bits are on
the row, and the per-time steps already pin those), which includes every
chain the height rule builds, below; starts or lengths that
are views; and any constraint without checkpoint rows of its own, which is
the time-indexed arm and every derived Cumulative. Presence falsification
takes runs as a push does, with `present_j = 0` alongside `ext`; a run
that ends its chain stops at `cur_ub + 1`, so the `s_j < hi` it cancels
against is the reason's own upper bound.

**Mutations.** `RunOneTooFar` has the last run of an upward push claim one
start further than its tasks stay mandatory, and pushes the bound that far
with it; `DropRunContributor` leaves the first cited task out of the
`pol`. Both are rejected on `cumulative_run_test`'s mutation fixture. Two
things that do not work, and why:

- Claiming one further on a run *before* the last is not a corruption at
  all. Every start below the push is ruled out, so the over-reach is true,
  and the next step's deposit verifies. And claiming it on the last step
  without moving the push verifies too, since nothing then relies on the
  claim and the wrapping RUP of the push itself still holds. So the
  mutation has to move the destination, as presence falsification's
  `ClaimOneTooFar` does.
- The drop is *accepted* where the cited task is fixed: a start with one
  value has its bits settled, so unit propagation over the model reaches
  `sact_{i,j}` and closes the push without the term. The fixture gives the
  cited task a start range for that reason.

An optional task whose start is the same variable as a present task's is
falsified by a run citing that task, whose pair rows name the one variable
on both sides; `cumulative_run_test` has it as a fixture of its own.

**The scans.** Finding where the push lands used to try each start in
turn and walk the task's window for each, `O(span x l_j)`. A blocked time
`t` rules out every start whose window reaches it, so the lb scan goes to
`t + 1` and the ub scan to `t - l_j`, and walks each time point once:
`O(span + l_j)`, landing where the old scans did. The profile is still a
flat array over the horizon, so Cloutier & Quimper's Profile is still the
open follow-up below. And the chains, which are proof-only, are now built
only when there is a proof, as are the overflow's contributor list and the
(TTOC) pins; with proofs off a push pays for the scan alone.

## The general pattern

Two reusable ideas crystallise out of the above:

1. **`pol` over `active = 1` reified flags.** When a constraint
   ships a per-time-point sum `Σ h_i · active_{i,t} ≤ capacity` and
   the propagator detects "the load already exceeds capacity here",
   the proof is a `pol` summing scaled unit-active lines into the
   time-table constraint. VeriPB cannot do this via RUP alone:
   unit-propagating the flags to 1 is fine, but combining their
   *coefficients* with the time-table constraint's coefficients is a
   linear arithmetic step that RUP's UP loop won't perform. `pol`
   materialises the coefficient-sum directly. See
   [`constraints.md`](constraints.md#when-rup-isnt-enough-explicit-pol)
   for the generic shape.

2. **Extended-reason pinning for hypothetical literals.** When the
   inference depends on a fact that's *not* in the reason (here:
   "task `j` is also active at `t`, assuming `s_j` is in its active
   window"), pin that fact in the proof database as
   `flag + ext_lit ≥ 1` (reified under the actual reason). VeriPB
   treats it as "given the reason and `¬ext_lit`, the flag holds";
   the closing RUP supplies `¬ext_lit` from its negated goal.

Both ideas were expected to apply to `BinPacking` (#148), which has
since landed; see [`constraints/bin_packing.md`](constraints/bin_packing.md).
`Disjunctive` is the instructive counter-example: at `h = 1`,
`capacity = 1` every time-table inference is a two-task ordering
statement, so its proofs skip the time-indexed vocabulary entirely and
justify pairwise against the declarative encoding instead (#495) — see
[`disjunctive-proof-logging.md`](disjunctive-proof-logging.md). The
patterns above are for constraints whose profile argument is
irreducibly time-indexed, which heights make cumulative's.

## Variable durations, heights, and capacity

The basic case (constant `d`/`r`/`b`) generalises to full
`cumulative(var s, var d, var r, var b)` while staying time-table
strength. The propagator reasons over *bounds*: a task's mandatory part
and its guaranteed footprint when placed use `lb(l_i)`, the
possible-active flag window uses `ub(l_i)`, the guaranteed demand uses
`lb(h_i)`, and the overflow/blocked threshold uses `ub(capacity)`. Every
non-constant `d`/`r`/`b` joins the reason. Each extension touches the OPB
and the pol differently:

- **Variable capacity** is nearly free: `C_t` becomes
  `Σ h_i·active_{i,t} − capacity ≤ 0` (the bound moves left as a single
  linear term). The existing pol closes unchanged because the wrapping
  RUP now has `capacity ≤ ub(capacity)` in the reason.

- **Variable heights** linearise the nonlinear product `h_i·active_{i,t}`
  over `cake_pb_cp`'s per-bit contribution flags `cc_k = v[id][i_t_k][cc]`
  (weight `2^k`): `contrib_{i,t} = Σ 2^k·cc_k`, half-reified
  `active ⇒ contrib = h_i` and `¬active ⇒ contrib = 0` (the flags carry no
  domain bound of their own — `cle`/`cz` constrain them, exactly as cake
  does). `C_t` sums `contrib` for variable heights (and `h_i·active` for
  constant ones, so the all-constant proof is byte-identical). The pol pins
  `contrib_{i,t} ≥ lb(h_i)` (coeff 1) instead of an `active = 1` line
  scaled by the constant height; for the pushed task it deposits
  `contrib_j + lb(h_j)·ext_lit ≥ lb(h_j)`. This is **variable × Boolean**,
  which is linear — *not* the multiplication frontier. Because the `cc`
  flags are exactly cake's contribution encoding (to VeriPB they are
  ordinary Booleans, just as the solver's were), the variable-height load
  reasoning **chain-verifies** (`scp_chain_cumulative_var_height_sat`).

- **Variable durations** rewrite `after_{i,t} ⇔ s_i + l_i ≥ t+1`. The
  pinning `after = 1` then needs the *cross-variable* fact
  `s_i + l_i ≥ B`, which RUP cannot derive from the operands' bounds
  alone (the VeriPB linear-combination limit). `after` stays reified on
  `s_i + l_i` directly (matching `cake_pb_cp`, which has no `end`
  variable). To recover a single-variable pin when **both** `s_i` and
  `l_i` vary, a proof-only `end_i = s_i + l_i` is introduced **inside the
  proof** as a conservative extension (`ProofLogger::introduce_bits_of`,
  no OPB encoding: `cake_pb_cp` has no such variable, so keeping it out
  of the OPB is what makes the proof chain-portable) by the install
  initialiser, which also emits, per `(i,t)`, the **bridge lemma**
  `end_i ≥ t+1 → after_{i,t}`:

  ```
  pol  @v[id][i_t][ca][f]  ( ¬after → s+l ≤ t )  +  end_le ( end ≤ s+l )
     = M·after − end_i + t ≥ 0
  ```

  The `s+l` bits cancel exactly, leaving a single-variable-in-`end`
  handle. The pin then materialises `end_i ≥ s_lo + lb(l_i)` with a `pol`
  over `end`'s in-proof `end ≥ s + l` line plus the two operand
  order-literal defining lines, and the `after = 1` RUP closes
  single-variable in `end_i` against the bridge lemma — exactly like the
  constant-duration case. `s_lo` is the chain running bound (lb-push),
  `t − lb(l_j) + 1` (ub-push, i.e. `¬ext_lit`), or `lb(s_i)` (a mandatory
  task). If either operand is constant it folds into the OPB and `after`
  is already single-variable — no `end`, no pol. Because `end`'s
  definition and the bridge lemma both live in the proof, the
  variable-duration encoding **chain-verifies** against `cake_pb_cp`
  (`scp_chain_cumulative_var_duration_sat`).

  **The proxy is signed when a start can precede time 0.** Its range must
  cover `s + l` in full, or `introduce_bits_of`'s redundancy goals are
  unprovable — so its lower bound is `min(0, lb(s_i) + lb(l_i))`, not a
  hard-coded `0`, and it carries a sign bit whenever that is negative.
  This was issue #553: mznc2023 `unison` parks its inactive tasks at
  `s = -1, l = 0`, and with a `0` lower bound the first `le` step's
  proofgoal `s + l ≥ 0` is simply false, so veripb rejected the proof
  there. Zero stays the lower bound otherwise, because `end ≥ 0` is then
  the one boundary pin that is a tautology.

  `introduce_bits_of` grew the signed path to match: the same
  construction shifted by `2^S`, with `¬sign` as the top bit of the
  unsigned sum `BinEnc + 2^S`, so after veripb's literal normalisation
  the emitted lines *are* the unsigned lines of the shifted form. It also
  now derives the form's own bound lines by `pol` over the operands' OPB
  bound rows before the top step, so the two top-step redundancy goals
  discharge by veripb's implication check for any operand shape. Leaning
  on unit propagation for those, as it used to, stalls whenever an
  operand's bit encoding overhangs the target's — a start in `[-17, -16]`
  spanning `[-32, 31]` against a proxy spanning `[-8, 7]`, say — which
  was a latent failure in the unsigned case too.

  **The proxy can also be degenerate.** The test above is on the
  operands being non-constant *IDs*, not on their bounds, so a task whose
  start and length are both variables that happen to be fixed still gets
  a proxy — and when they sum to zero that proxy spans `[0, 0]`, which
  has no bits at all. `introduce_bits_of` used to refuse such a target
  outright, which is issue #969: a `.scp` with `(S0 -1 -1)` and
  `(L0 1 1)` threw while writing the proof, and one such task among
  healthy ones threw for the whole constraint. It now returns the form's
  own two bound lines instead of running the construction, which is the
  right pair because `BinEnc(end)` is the empty sum: `end ≥ s + l` is
  `s + l ≤ 0` and `end ≤ s + l` is `s + l ≥ 0`. Both hold, and
  everything downstream — `materialise_after_sum`, the bridge lemma —
  still cancels, because a `[0, 0]` target forces every operand to be
  fixed and so unit propagation reaches the pins regardless. The lanes
  are `cumulative_test`'s `zero_width_end*` (whose lengths need the
  harness's `force_length_var`, since a singleton spec is otherwise
  posted as a constant and gets no proxy) and
  `cumulative_optional_test`'s two, plus the unit case in
  `introduce_bits_test`.

The `pin_contributor` / `pin_pushed` helpers in
`cumulative/cumulative.cc` package the (a)/(b) emission so the overflow
and both push inferences share one shape across all constant/variable
combinations.

**The before, after and active lemmas are hinted RUPs** (`start_flag_lemma`,
`active_flag_lemma`). Unhinted, each propagated over the whole live database,
and on generated RCPSP they were most of the checking time: hinting them,
together with Linear's bound pushes (#1466 measured the two commits together),
took pair 01 of the CPAIOR set from 33 s to 11 s. `before_{i,t}` cites a reason
literal on `s_i` that bounds it by `t` from above, turned into a bound on the
start's bits by its atom's definition, then the flag's own half `(s_i ≤ t) →
before`: two opposite bounds over one bit sum, which unit propagation refutes
alone (`veripb-facts.md`). An equality literal goes through its forward
definition and the order atom it sets. A literal the bits already imply needs
no line, and the flag's half conflicts by itself. `after_{i,t}` is the mirror
for a constant length. `active_{i,t}` cites the two lemmas just written and
its own half; for an optional task the reason must say present, as the very
literal the half conjoins. Anything else stays an unhinted RUP:

- a variable length, whose `after` is reified on `s_i + l_i`;
- a start that is a view or a constant;
- a bound the propagator took from its own earlier push in the same call,
  which the reason does not state.

The lookup creates nothing (`existing_defining_line`). An atom with no
definition yet is not one a reason literal can be relying on. The extra
disjuncts `pin_pushed` and `published_pin` carry count as reason literals,
negated, since the negated claim sets them.

### Where a variable length or height can actually be measured

All of the above is certified and fixture-tested, and until #633's
multi-mode reader landed **none of it had ever run on a benchmark
instance**. Nothing in the RCPSP collections to hand has a variable
anything: `examples/rcpsp` builds `std::vector<Integer>` durations and
demands from every one of them, so the constant path is the only path a
sweep ever took, and #748 and #749 shipped backed by fixtures alone.

Multi-mode RCPSP is where the case is native rather than contrived. An
activity chooses a mode; the mode fixes both how long it runs and what it
takes while it does; a shorter mode generally costs more of something.
So a duration and a demand are decisions, and they are *linked* decisions
--- which is the shape the guaranteed-energy accounting was written for.
`examples/rcpsp --mm` reads the PSPLIB `.mm` sets (`j10` through `j30`),
posting a mode variable per activity, an element constraint tying each
duration and demand to it, and one linear inequality per non-renewable
resource.

Two things to know before taking numbers from it.

**The non-renewable budgets are not decoration.** They are the only
reason the mode choice does not decompose into "give every activity its
shortest mode", and they are what make the instances hard. On
`examples/rcpsp/sample.mm`, raising the budget from 15 to 22 drops the
optimum from 10 to 6.

**The temporal network is no longer a difference network**, or not all of
it. A precedence is weighted by the predecessor's duration, so where that
duration is a decision the constraint is a three-term
`s_j - s_i - d_i >= 0` and not a difference constraint at all. `--variant`
still selects how the rest is posted --- the dummy source and sink, and
any activity whose modes agree on a duration, stay difference-shaped ---
but a multi-mode instance is not the clean `--variant` comparison a
single-mode one is.


## Inference 4 — the overload check, and the window-energy lemma

Time-tabling only ever looks at one time point at a time. The overload
check (Cloutier & Quimper, CP 2026, rule `(OC')`, strengthened by the
mandatory-part profile to their `(TTOC)`) looks at a *window*: if the
tasks that must run entirely inside `[a, b)` carry more energy than the
window can supply, the constraint is infeasible. It is conflict-only —
no bound moves — and it lives behind `CumulativeRules::overload` /
`::profile_overload`.

### What the propagator computes

For each pair `(a, b)` with `a` an earliest start time and `b` a latest
completion time, let `I(a, b)` be the tasks with `est ≥ a` and
`lct ≤ b`. The conflict condition is

```
    Σ_{i ∈ I(a,b)} p_i·h_i   +   F(a, b)   >   capacity · slots(a, b)
```

where `F(a, b)` is the mandatory-part load inside the window of the
tasks *not* in `I(a, b)`, and `slots(a, b)` counts the time points in
`[a, b)` that some task can occupy at all.

Two things make this quadratic rather than cubic. A task in `I(a, b)`
has its mandatory part inside the window too, so `F` is the window's
total mandatory load minus `I(a, b)`'s — both terms then accumulate as
`b` grows over the tasks sorted by `lct`. And `slots` comes from a
prefix count of the per-task windows, built once in `prepare()`.

`slots` rather than `b − a` because a time point no task can occupy
supplies nothing to the window's tasks — and has no `C_t` line to cite,
since `define_proof_model` writes one only where some task can be
active. Counting it would claim capacity the proof cannot produce.

### The window-energy lemma

The proof needs, for each `i ∈ I(a, b)`, a derived line saying task `i`
really does spend `p_i` time active inside the window:

```
    Σ_{t ∈ [a,b)} active_{i,t}  ≥  p_i .
```

That is `derive_window_energy` in
[`gcs/constraints/innards/window_energy.hh`](../gcs/constraints/innards/window_energy.hh),
and it is the reusable piece: issues #549 and #550 consume it, in its
clipped form (a task only partly inside the window), so it derives the
general bound rather than just the contained case.

Per time point `t`, three `pol` lines:

```
    before_{i,t} \/ [s_i ≥ t+1]                  @v[..][cb][f]  +  Def([s_i < t+1])   , saturate
    after_{i,t}  \/ ~[s_i ≥ t-p+1]               @v[..][ca][f]  +  Def([s_i ≥ t-p+1]) , saturate
    active_{i,t} \/ [s_i ≥ t+1] \/ ~[s_i ≥ t-p+1]        @v[..][cact][f]  +  the two above
```

The first two are order bridges of exactly the shape
`product_justify::add_order_bridge_hints` uses: a flag's `[f]` half and
an order literal's defining row share the `s_i` bits, which cancel, and
saturation turns what is left into a two-literal clause. The third adds
`active`'s `[f]` half — the AND-gate clause
`active \/ ¬before \/ ¬after` — whose `before` and `after` terms cancel
against the bridges, each pair contributing a constant to the degree.

Summing those over `t ∈ [a, b)` gives

```
    Σ active_{i,t}  +  Σ_{v ∈ (a, b]} [s_i ≥ v]  +  Σ_{u ∈ (a-p, b-p]} ~[s_i ≥ u]   ≥   b − a
```

and this is where the telescoping happens: every value in both ranges
contributes `[s_i ≥ w]` and its negation, which is a constant, so it
cancels inside the pol. What survives is `min(p, b−a)` literals at each
end, and each is resolved against the start bounds:

- `~[s_i ≥ u]` with `u ≤ lb(s_i)`: RUP `[s_i ≥ u]` under the reason —
  the terms cancel and the degree is unchanged;
- `[s_i ≥ v]` with `v > ub(s_i)`: RUP `[s_i < v]` under the reason —
  likewise;
- anything the bounds do not decide: push the literal itself onto the
  `pol` stack (VeriPB reads a bare literal as the trivial constraint
  `lit ≥ 0`), which cancels the term at the cost of one unit of the
  bound.

So a fully contained task yields exactly `p_i`, and a task hanging out
of the window yields its guaranteed overlap. `window_energy_bound()`
computes the same number without emitting anything, and the emitter
cross-checks against it: a disagreement would otherwise only show up as
a rejected proof much later.

### The conflict

One `pol`: every `C_t` for `t ∈ [a, b)` that exists, each contained
task's window-energy line scaled by its height, and — for `(TTOC)` —
the outside tasks' compulsory contributions via the existing
`pin_contributor`. Each contained task's `active` terms cancel exactly
against its terms in the capacity lines, and what is left is a
constraint with nothing but negative coefficients on the left and a
positive right hand side. The framework's wrapping RUP closes it.

### A variable duration, counted at what it guarantees

A task whose length is a decision variable is in the energy set too, and
counted at `lb(l)` — the duration it will run for whatever the search
does with the rest of it. `[start, start + lb(l))` is inside the real
execution interval, so activity established for the short one is
activity all the same, and `shape_of` and the telescoping are the
constant-length ones with `p = lb(l)`.

What changes is the `after` bridge, and only it. For a constant length
`after_{i,t}` is reified on the single variable `s ≥ t − l + 1` and the
bridge is a two-line `pol`; for a variable one it is reified on
`s + l ≥ t + 1`, and the bridge adds the length's own order literal to
cancel the `l` bits:

    pol( @…[ca][f] : ¬after → s + l ≤ t )
       + ( [s ≥ t−p+1] → s ≥ t−p+1 )
       + ( [l ≥ p]     → l ≥ p     )   s
    = after_t ∨ ¬[s ≥ t−p+1] ∨ ¬[l ≥ p]

which is the whole of the idea: `s ≥ t−p+1` and `l ≥ p` together give
`s + l ≥ t+1`. The saturation is what makes `¬[l ≥ p]` worth one unit
rather than whatever the length's encoding gave it, so a unit saying
`[l ≥ p]` cancels it outright.

Where that unit comes from is what decides whether the derivation is
reason-free. At the length's **declared** lower bound it is the boundary
pin `need_gevar` already wrote at the top of the proof — a model fact —
so the row is as reusable as a constant-length one. Above it the fact is
still permanent for the subtree but nothing has written it down, so
`derive_window_energy` emits a unit RUP under the reason (which is why
every variable length is in `reason_vars`). `derive_guarded_window_energy`
cannot do either, its rows outliving the node that wanted them: it keeps
`¬[l ≥ p]` as a **third guard**, one copy per time point summed, and the
citing `pol` discharges it alongside the two start guards. The length is
part of that cache's key for the same reason.

`window_energy::Task::length_variable` is the switch, and is set exactly
when `after` was reified the two-variable way. Everything else in
`window_energy.cc` is shared between the two kinds.

### A variable demand, and where it lands instead

A variable height changes nothing about what the lemma derives. It
changes what a *capacity row carries*: `C_t` holds the bit-linearised
`contrib` rather than `h·active`, so an activity bound has nothing to
cancel against until it is converted into contribution terms.

`guaranteed_contribution_row` is the conversion, and it is #686's line:

    Σ_k 2^k·cc_k  +  lb(h)·¬active_t  ≥  lb(h)

— "either the task is not active here, or it contributes at least
`lb(h)`". A citer emits one per time point of the energy row's *clipped*
window and adds the row itself at `lb(h)`. Each conversion line carries
`lb(h)·¬active_t` where the scaled row carries `lb(h)·active_t`, so the
activity cancels between them and what is left is

    Σ_{t∈[a,b)} contrib_t  ≥  lb(h)·bound

which is what cancels against `C_t`. Anything else the row carried — a
guarded row's guard literals — rides through at the same scale, so the
citer discharges them exactly as it would have.

The window has to be the row's own clipped one and not the requested
one, or the conversion lines do not cover the time points the row's sum
runs over and the cancellation is partial.

It is a RUP and not a `pol`, and the argument is in the lemma's own
header. **It has to go out under the reason**, though, and not merely to
record what it depends on: the unit saying the height reaches the bound
is itself reason-backed whenever the bound is not the declared one, so
it is a *clause* carrying the reason's negations rather than a unit. A
goal stated without the reason leaves those literals unassigned, the
clause does not propagate, and the hint is worth nothing — which is a
rejected proof, not a slow one. (That is the one thing the derived path
did not have to know, its conversion running at the root.)

`donor_view`'s conversion is the same call. There it happens *before*
the filter, rewriting the derived constraint's capacity rows, which is
why an all-variable-height donor's energy was counted long before a
posted constraint's was.

### Restrictions, and why they are only weakenings

The energy set takes a start — and a variable length — that is a plain
variable with an order encoding (the bridges need order literals; a
`{0,1}` domain is direct-only encoded, and a view's atoms would need
deview-mode arithmetic). A `{0,1}` *height* is fine: its atom resolves
to a bare literal rather than to a defining line, which costs the
conversion its hints and nothing else. The whole check is skipped when
the capacity is a variable: a `(b−a)·capacity` term would survive into
the conflict line for the wrapping RUP to dispose of over the capacity's
bits, which it cannot do in general.

The **elastic** rules — (TTHE-OC) and (KAOC) — used to decline a
variable height outright, since their knapsack item list and
term-dropping read heights off the capacity row's coefficients, which a
bit-linearised contribution is not. They now convert the row first; see
"Variable heights" in the overload ladder's section.

None of these lose soundness or solutions: a task the energy set will
not take still counts through `F(a, b)`, and a check not made is a
conflict found later.

## Derived Cumulatives: an implied constraint that adds nothing to the model

A presolver that spots an implied `Cumulative` — a strengthened capacity, a
lifted resource, a disjunctive clique — needs its propagator's inferences to be
justifiable, and the obvious way to do that is the wrong one. Writing the
implied constraint's rows into the OPB changes the statement being verified:
VeriPB would check the proof against a model containing an assertion nobody
proved, accept it, and mean nothing by it. The whole point of #541's plan is
that everything inferred enters as a *derivation*.

`install_derived_cumulative`
([`derived_cumulative.hh`](../gcs/constraints/cumulative/derived_cumulative.hh))
is the mechanism. A derived Cumulative covers a donor's tasks, with its own
heights and capacity, and creates no flags and no rows of its own: it pins the
donor's flags, and its per-time capacity rows are derived in the proof from the
donor's by a recipe the caller supplies.

A donor is usually a posted `Cumulative`. It can also be a Cumulative that an
installed constraint projects itself onto and publishes, which each axis of a
`Disjunctive2D` is (#973; see
[disjunctive-proof-logging.md](disjunctive-proof-logging.md)). The presolvers
find both through `cumulative_donors`. A row donor is named by a
`CumulativeDonorKey`, the constraint and its family of rows, since one
`Disjunctive2D` has two families. Its rows are looked up by `cap_<t>` label for
a posted `Cumulative`, and otherwise derived through that family.

### Reaching the donor

Two halves, both following the discipline #603 set for citing another
constraint's model output — the constraint *publishes* what is citable, and the
tracker says whether it is there:

| what | published as | resolved by |
|---|---|---|
| `Σ h_i·active_{i,t} ≤ C` for a time `t` | `ConstraintProofModelData<Cumulative>::capacity_row_role(t)` | `NamesAndIDsTracker::constraint_row_label` |
| the `before` / `after` / `active` flags for `(i, t)` | `...::before_flag_key(i, t)` and friends | `NamesAndIDsTracker::find_proof_flag` |

The flag half is new. A flag's name is a pure function of
`(ConstraintID, values, annotation)` — the same function
`create_proof_flag_values` applies — so the tracker can answer "did a flag go
out under this key?" exactly as it answers the question for rows. Holding the
returned `ProofFlag` is then the permission to cite its reification rows by
name, as the constraint that made it does; those rows live in the `v[...]`
namespace, which `claim_constraint_row_labels` deliberately leaves out of the
row-label set.

Reconstructing either name as a string would work and is what not to do: the
citer would be hard-coding another constraint's naming scheme, with nothing to
tell the constraint's author they had broken somebody.

The lookup also does the windowing check for free. The donor's flags exist only
over the windows it encoded, so a derived constraint whose tasks run longer asks
for a key that has no flag — and declines to install, rather than inventing one
and finding out at verification time. It asks at each window's two ends only:
a donor's window is one unbroken run of time points, so containing both ends is
containing all of it. Every other flag is looked up when something cites it,
through `CumulativeInputs::flag_owners`, which says whose flags a task's are
(#1130). Asking at every point named the donor's flags over the whole horizon at
install, 900,018 names for three tasks over `10⁵`, which is what #1111 had just
stopped the donor doing itself.

### Where the derivation happens

At `ProofLevel::Top`, which is what makes the rows survive backtracking, and
**when a row is first cited** (#1130): `CumulativeInputs::lazy_capacity_rows`
asks the recipe for the row at `t` the first time the propagator, or the
makespan bound, wants it, and remembers the answer. Deriving every row at
install instead wrote a proof linear in the horizon before any rule fired: 90 to
170 MB for three tasks over `10⁴`, where the donor alone writes 25 KB.

What still happens at install is the decision. The caller is told whether the
constraint could be set up at all, and that answer has to be known while not
installing the propagator is still an option — a recipe that declines once the
propagator has drawn inferences leaves nothing to decline. So the install asks
the recipe about **one time point per stretch**: the first point of each run of
time over which none of the constraint's task windows starts or ends. Within a
stretch the same tasks have flags. That makes `O(n)` rows at install, not
`O(horizon)`, and each is kept for the propagator to cite.

That is sound only if **a recipe's answer depends on `t` only through which of
the constraint's tasks can be running then**. Every recipe in the tree declines
only for want of a member's flag, a programme over the members present, or a row
donor's row where a member with a demand on it is running — and a donor has a
row wherever one of its tasks can be running, which that member is. The row
donors' other tasks change what is in a row, never whether a recipe declines,
which is as well: their windows would have to come from the state the presolver
sees, and a donor fixed its own in `prepare()`, before anything tightened. A
recipe that broke the rule would derive at the stretch's first point and decline
later, during search. That throws `UnexpectedException` rather than hand the
propagator nothing, and `derived_cumulative_test`'s `DeclineUnasked` fixture
pins it.

Not from an `install_initialiser`. That was originally forced: initialisers had
already run by the time a presolver was called, so one installed from there
never fired and the propagator spent the search citing rows that were never
written. #658 fixed that ordering, and the probing stays in the install for the
reason above.

### The recipe

```cpp
std::function<auto(ProofLogger &, const DerivedCumulativeRows &, Integer t)->std::optional<ProofLine>>
```

Called with the rows the row donors wrote at `t`, by donor, and returning the
derived one. It
has a `ProofLogger` and no `ProofModel`, so a recipe cannot write to the OPB
even by mistake. The two in `derived_cumulative_test` are the shapes to copy: a
one-line `pol` that copies the donor's row, and
[subset-sum strengthening](subset-sum-strengthening.md) over the row's own
terms, which takes its divisibility fast path and rounds a capacity of eight
down to six when every height is a multiple of three.

That second one is worth a note, because it is easy to expect the wrong thing
from it. Rounding the capacity down by integrality is **invisible to
time-tabling**: a load is a sum of heights, so it clears eight exactly when it
clears six. What it changes is the *energy* argument, where a window's supply is
the capacity times its width, and that is not a multiple of three. Seven
unit-length tasks of height three need 21 units in `[0, 3)`, which eight
supplies and six does not.

The real presolver built on that recipe is `CumulativeStrengthening` — see
[cumulative-strengthening.md](cumulative-strengthening.md), which turns the
invisibility above into an automated soundness tripwire rather than a caveat.

### Multi-donor

Issues #548 and #549 infer a Cumulative over tasks drawn from *several* donors,
each with its own flag copies for the same `(task, time)` semantics. Two things
make that work, and both are now here.

**The spec is per task.** `DerivedCumulativeTask` names the donor and the
position within it for each task separately, so a constraint whose members come
from different donors needs nothing special — `derived_cumulative_tasks_from`
builds the all-of-one-donor case, which is still the common one. `row_donors`
is separate from the tasks' donors, because a pairwise conflict is witnessed by
whichever resource cannot hold both tasks, and that need not be where either
task's flags are taken from. The recipe is handed the rows those donors wrote
for that time point, by donor, and may return nullopt to decline a time point it
cannot derive — which declines the whole constraint, since the propagator cites
a row at every time it covers. A decline has to be found at install, at the
stretch it falls in; see above.

**The bridge is one `pol`.** `recover_flag_bridge`
([`flag_bridge.hh`](../gcs/innards/proofs/flag_bridge.hh)) turns one donor's
flag into another's. A fully reified flag emits `g → ineq` under `[r]` and
`ineq → g` under `[f]`; adding one flag's `[r]` to another's `[f]` puts the two
inequalities in with opposite signs, so their terms cancel — every bit of every
variable they mention — and saturation leaves the two-literal clause. The
sketch this replaces assumed order literals and bit reasoning would be needed;
they are not.

`active ⇔ before ∧ after` needs one more step, since two `active` flags are
reified over *different* flags and so do not cancel against each other.
`recover_conjunction_flag_bridge` bridges the conjuncts first, after which each
appears with both signs and drops out. Three `pol`s per `(task, time, donor
pair)`.

What the derivation needs is not that the conditions match but that the
constants leave something behind: for `e ≤ p` and `e ≤ q` the sum has degree
`q − p + 1`, so it goes through exactly when the implication is true. Identical
conditions are the case this is for; a weaker target also works, a stronger one
correctly does not.

Two traps, both guarded. The halves are labelled from the flag's **full PB
rendering**, not `name_of`, whose plain-flag form is the bare stem — the
window-energy bridges get away with `name_of` only because `Cumulative`'s flags
are values-named. And a negated flag has no halves of its own, so bridging one
is refused rather than silently naming the positive flag's rows.

`recover_bridged_row` composes the bridges with the row itself, which is what
[#549's lifted cover cuts](inferred-cumulative.md) need: weaken a donor's row
down to the members of a cut, add each member's bridge as many times as its
coefficient, and the same inequality comes back over another donor's flags. The
result is pinned, since a bridge pointing the wrong way is otherwise a mistake
that only shows up thousands of lines later.

Proof size is the thing to watch: the bridges are O(tasks × times) lines per
extra donor. #548's are emitted at `Top`, where none of them ever dies, which is
[#666](https://github.com/ciaranm/glasgow-constraint-solver/issues/666). A recipe
that raises the level around its own working before bridging does not have that
problem --- `InferredCumulative`'s does, and only the row it hands back
survives.

### A constraint with no rows of its own runs the propagator itself (#973)

A derived Cumulative is how a *presolver* gets `Cumulative`'s reasoning over
someone else's rows. A *constraint* that implies a `Cumulative` does not need
it: `CumulativeInputs` was hoisted out of the propagator so that nothing about
it says where the flags and rows came from, and a constraint can fill one in
and install `propagate_cumulative` on it directly. `Disjunctive2D`'s
projection onto each axis
([`disjunctive-proof-logging.md`](disjunctive-proof-logging.md)) is the first
to, and it needed two things the posted constraint never did, both defaulting
to what a posted `Cumulative` does, so that its proofs are unchanged:

- **`capacity_row_family`**: where a row comes from when `capacity_lines` has
  none. The propagator asks the owner's line family (the same
  `publish_derived_line_family` a start-checkpoint `Cumulative` publishes for
  derived constraints to ask), so a row is derived the first time anything
  cites it and memoised. Deriving every row up front, as
  `install_derived_cumulative` does so that it can decline cleanly, would be the
  wrong trade for a row that cannot decline and costs `O(n^3)`.
- **`flag_key_positions`**: the position each task's flags are keyed under by
  the owner. The propagator asks the owner to define a flag before citing it,
  by `ConstraintProofModelData<Cumulative>::active_flag_key(position, t)`; a
  constraint running the propagator over a subset of its objects, or over two
  projections of them, keys its flags its own way.

What the flags *say* is stated once, in `per_time_before_says` and friends
(`propagate.hh`), which are no longer private to `cumulative.cc`: there are now
three places that define flags the propagator cites, and every one of them has
to mean exactly what its certificates assume.

## Optional tasks (issue #543)

The optional-task constructor gives each task a `{0, 1}` presence
variable, and an absent task consumes nothing. That is the *one*
sanctioned change to the OPB in the whole #541 plan, and it is a single
extra conjunct:

```
active_{i,t}  ⇔  before_{i,t} ∧ after_{i,t} ∧ (presences[i] = 1)
```

`C_t` keeps its shape. A `{0, 1}` variable is direct-only encoded as one
PB literal (`i[name][b0]`, with `= 0` its negation — see
[`variable-encodings.md`](variable-encodings.md)), so the three-way AND
costs one term in the same two reification halves, and nothing else in
the encoding has to know the task is optional.

A task posted with the *constant* 1 as its presence keeps the two-way
AND, and one posted with the constant 0 is dropped from the constraint
altogether. Only constants resolve away like this: a variable that
happens to be fixed when `prepare()` runs keeps its conjunct, because the
OPB has to say what it means without appealing to a domain the OPB does
not record. `cumulative_optional_test enumerate` asserts the degeneracy
by diffing the two forms' OPB constraint lines.

### Presence in reasons

Presence enters a reason as an explicit `presences[i] = 1` literal per
task known present, *not* by putting the variable in the `generic_reason`
scope. An undecided presence has no fact to record — a task not known
present is simply not in the profile, and staying out of it is monotone
as the domain shrinks — and `generic_reason` would otherwise contribute
the pair of trivial bounds `0 ≤ p ≤ 1`, which says nothing and costs an
order atom on a variable whose whole encoding is one literal.

### Presence falsification

The new inference is the mirror image of an lb-push: when an undecided
task has no start position left that fits under the profile, its presence
is 0. The proof is the lb-push chain run over the task's *whole* domain
with `present_j = 0` carried as an extra disjunct on every line, so each
step reads "either `j` starts later than this, or `j` is not here at
all". `ExtLits` generalises `emit_chain_step`'s single extension literal
to the (at most two) disjuncts this needs.

The last step drops the start-side disjunct. Its blocked time is at or
beyond `ub(s_j)` — that is what makes it the last, since the chain stops
when the running bound passes `ub(s_j)` — so `before_{j,t}` follows from
the task's own upper bound in the reason, and the proof never asks for an
order literal above the domain, which need not exist.

### Why the chain is load-bearing, and what a mutation can catch

The wrapping RUP (`ThenRUP::Yes`) cannot close on its own: the order
atoms `[s_j ≥ v]` for the interior of the domain are created lazily, and
it is the chain that creates them. The `EmitNothing` mutation is the
control for exactly this, and VeriPB rejects it.

What VeriPB will *not* reject is a mutation that merely shortens the
chain — omitting a step, or stopping one step early. This is worth
understanding, because it looks like a gap and is not one. Once the chain
has narrowed `s_j` far enough, the reason context extended with
`present_j = 1` is *contradictory*, and every subsequent RUP under it is
vacuously valid. A shortened chain is therefore still a sound (if
differently shaped) derivation, and VeriPB is right to accept it. This is
the same trap as #656's contradictory micro-model, one level in: there
the whole OPB was unsatisfiable, here it is the reason context.

So the mutations that bite are the ones producing a statement that is
*not* implied:

- `WrongTask` — carry a different optional task's presence literal
  through the chain. The pinned activity is then about a task nothing has
  cornered, and the pin fails to RUP.
- `ClaimOneTooFar` — fire on the twin instance where exactly one
  placement still fits. The conclusion is wrong rather than the route to
  it, the chain runs out of blocked times, and the wrapping RUP has
  nothing to close on. This is the plan's "bound + 1 must fail" check for
  this rule.

The general lesson for the rest of #541: for a *conflict-shaped* rule —
one whose content is "this assignment is impossible" — corrupting the
route is not a test, because the destination makes every route valid.
Corrupt the destination.

### Interaction with the overload check

The overload check (issue 01, above) is guarded the same way the profile
is, and it has to be: its energy set counts each contained task's
`length x height` as *guaranteed*, which an optional task's is not until
its presence is fixed to 1. Counting an undecided task's energy would
manufacture a conflict that is not there. So `propagate_cumulative`
filters the candidate list by the same `is_present`. That one is
load-bearing and cheap to check: remove it and the enumeration tests lose
solutions immediately, because two optional unit-height tasks over one
capacity-1 window carry enough combined "energy" to overload it when in
truth both may simply be absent.

The (TTOC) strengthening's pinned outside-the-window tasks are filtered
too, and that one is *not* checkable, which is worth knowing before
someone deletes it as untested. Pinning a task the arithmetic never
counted would be accepted by VeriPB, not rejected: by the point the pins
are emitted the reason context is contradictory, so every RUP under it is
vacuously valid --- the same phenomenon as the mutation finding below,
one rule over. The filter keeps the `pol`'s inputs matched to the
arithmetic that decided the conflict, and it has to be argued rather than
tested.

Both then need the presence literals in the reason, which they get for
free: `reason_with_presence()` carries every known-present task's
literal, and the energy set is a subset of the profile's tasks. The
eligibility resolved once in `prepare_cumulative_overload_check` is
unchanged --- it cannot know a runtime presence, so the filtering belongs
at the point of use.

Falsifying a presence *by* an energy argument, rather than by the
profile, is issue 09's extension and is not here.

### Deriving over a donor that is not all constants

Everything a derived constraint's recipe does is an argument about rows of the
form `Σ h_i·active_{i,t} ≤ C`, and a donor only writes those when its arguments
are constants. `CumulativeDonorView`
([`donor_view.hh`](../gcs/constraints/cumulative/donor_view.hh)) is what reduces
a donor to the part of itself that is, and the reduction is per **task**: one
task with a variable height no longer costs a whole donor its strengthening, it
costs that task its term.

A variable **length** is not a reduction at all, and the difference is worth
being clear about. No length appears in a capacity row, so the rows are the same
rows and a recipe reads them identically. What a variable length costs is the
`after` pin, and that is bought back rather than given up — see *A task whose
length is a variable*, below.

A variable **height** is a restriction, but a payable one — see *A task whose
height is a variable*, below. What is left as a genuine set-aside is a height
that cannot be argued about at all: a view, or one whose lower bound is zero.

`recover_constant_argument_row` does the proof half, and it is one `pol`:

- **A set-aside task** is weakened out of the row with `w`. For a constant
  height that is one `w` on its activity flag; for a variable height the row's
  terms for it are the bits of the linearised contribution, so every one of them
  goes, which is what
  `ConstraintProofModelData<Cumulative>::contribution_flag_key` is published for.
  How many bits there are is not published: ask for bit zero, one, two and so on
  until the tracker has none, the same "is it there?" question a citer asks of
  every other key.

  Only the variable-height half is a tripwire. Remove the constant-height `w` and
  every proof still verifies, because a recipe pins what it returns with an `ia`
  and dropping a non-negative term from the left of a `≤` is a valid implication
  — the pin weakens it away for free. It is written anyway so that the row a
  recipe argues over is the row it claims. **Do not delete it as untested.**

- **A variable capacity** is replaced by a number. The row has `− capacity` on
  its left, so the bits have to cancel against something, and the something is
  the *order literal* for the bound the capacity has now:
  `need_pol_item_defining_literal` hands back the definition of
  `[capacity ≥ b+1]`, whose bits cancel exactly and which leaves the atom behind
  with a coefficient of its own. Going through the literal rather than citing the
  capacity's OPB bound row is what lets this use the bound the capacity has *now*
  — a presolver reads a live `State`, and the declared bound is a weaker number
  the moment anything has tightened it.

  What is left is paid off in the same `pol`, by the unit line saying the atom is
  false, added as many times as its coefficient. That coefficient is
  `(everything the encoding could reach) − b`, worked out with
  `get_bits_encoding_coeffs` over the range `tracked_bounds` says the variable
  was encoded over — the same primitive the encoding is built with, rather than
  anything this file assumes about its shape. Get it wrong and the recipe's `ia`
  refuses the row immediately, which is what
  `cumulative_strengthening_var_capacity` checks.

  The unit line holds *permanently*: the bound it denies is the one the capacity
  had before the search started. So what comes back is an unconditional row, not
  one carrying a condition into every reason — which it has to be, since the
  propagator's `pol`s cancel against it term by term.

With nothing to do — the all-constant case, and so the common one — the row is
handed back untouched: no `pol`, no line, and a proof byte-identical to the one
written before any of this existed.

What stays declined is a capacity that is a **view**, whose bits are not the ones
the row mentions, so there is no order literal whose definition would cancel
them.

### A task whose length is a variable

Nothing in a capacity row mentions a length, so a derived constraint over such a
task derives exactly the row it would otherwise. What breaks is the pin.
`after_{i,t}` for a constant length is `s_i ≥ t − l + 1`, single-variable and
RUP-closable from the start's bounds; for a variable one it is reified on
`s_i + l_i ≥ t+1`, which no RUP reaches from the operands' bounds separately —
the VeriPB linear-combination limit.

`Cumulative` already solves that for itself, with a proof-only
`end = s_i + l_i` introduced by `ProofLogger::introduce_bits_of` and a
per-`(i, t)` bridge lemma `end ≥ t+1 → after`. Almost all of it was already
reachable by a citer:

- **The bridge lemmas need no publishing.** They go out at `ProofLevel::Top` for
  every `(i, t)` in the donor's window, unit propagation finds them, and a
  derived constraint's flag lookups have already established that its window is
  inside the donor's — `find_proof_flag` declines otherwise.
- **`materialise_after_sum` reads one line**, `end ≥ s + l`, plus two order
  literals any citer makes for itself. So the whole publication requirement is
  **one `ProofLine` per task**.

That line is a **third kind of citable thing**. A labelled OPB row is found by
`NamesAndIDsTracker::constraint_row_label` and a flag by `find_proof_flag`;
a line an install initialiser *derived* has no row to label and no reification to
key. `publish_derived_line` / `find_derived_line` is the pair for it, under a
role `ConstraintProofModelData<Cumulative>::end_lower_bound_role` publishes like
any other, and it hands back a line number because that is all there is to hand
back — per-solve state, exactly as `boundary_pin_line` already keeps.

It could not have been a getter on `Cumulative`. A presolver sees the constraint
`Problem` stored, and `create_propagators` installs a *clone*; the clone is what
ran the initialiser and the clone is what the tracker heard from. Everything a
citer reaches goes through the tracker keyed by `ConstraintID`, and this is no
exception.

What a citer then does:

- widen the task's length to an `IntegerVariableID` and window with `ub(l)`, as
  the donor did, or the flag lookups do not line up;
- ask `find_derived_line` for a task whose start *and* length both vary, and
  decline if it comes back empty. Empty means the donor had a constant somewhere
  after all, or the proof is being written with assertions on, which omits
  definitions. Either way there is no pin to be had.

`CumulativeDonorView` sets such a task aside when the answer is empty, and keeps
it otherwise. It asks "can this task load the resource at all?" *first*: a task
the donor gave no window — a zero height on this resource — published no proxy
either, and would otherwise be counted as set aside for the wrong reason.

The energy rules take such a task as well, at the duration it guarantees (see
"A variable duration, counted at what it guarantees" above), and the proxy is
not what they go through: the window-energy bridge cancels the length against
its own order literal rather than materialising the sum. The proxy is still what
the **pins** need, so a presolver running the energy rules gets both — the (TTOC)
profile term counts a variable-duration task's mandatory part through the proxy,
and the lemma counts its `lb(l)·h` through the bridge.
`cumulative_strengthening_var_length` is the profile case: four tasks of energy
six fill a window of four at the strengthened capacity exactly, and one
compulsory time point of a fifth, variable-duration task is the whole of the
overshoot.

The **makespan** bound is the one energy rule that still declines a variable
duration, and `install_derived_cumulative` re-checks rather than assuming: its
rows are built once at the root off a length that has to be a number.

**A tripwire.** No fixture in the tree catches the *wrong* line being published.
Publish `end ≤ s + l` in place of `end ≥ s + l` and every proof still verifies:
VeriPB's unit propagation reaches these `after` pins without the `pol` at all,
the reasons instantiating the lengths and an eq atom pinning the bits the
reification row wants. That the `pol` is load-bearing in general is pinned by
`cumulative`'s own `len_wide` case, which fails without it. What does catch a
broken citation here is the install declining, and nothing else.

### A task whose height is a variable

A variable height is the one that touches the rows. A donor's capacity row does
not contain `height × active` for such a task; it contains the bits of a
linearised contribution:

```
C_t :   Σ_{i const} h_i·active_{i,t}  +  Σ_{i var} Σ_k 2^k·cc_{i,t,k}   ≤   capacity
```

so a subset sum of the heights is not a subset sum of the row's coefficients,
and nothing a recipe says about that row is a statement about that task. What
takes it back is the row saying the contribution is *at least* the height, which
turns those bits into a coefficient on the activity flag again — at the height's
lower bound, which is the demand the task is guaranteed to make.

**The rows are citable, with cake's names.** `cake_pb_cp` already labels all
three halves of the contribution definition, as `@c[id][<i>_<t>_cge]`,
`[<i>_<t>_cle]` and `[<i>_<t>_cz]`, over the same terms and keyed by absolute
`(task, time)` exactly as the flags are. Ours went out unlabelled, which is what
made them uncitable; labelling them with cake's names is therefore a conformance
improvement rather than a divergence, and
`ConstraintProofModelData<Cumulative>::contribution_ge_row_role` and its two
siblings publish them.

**The conversion is one hinted RUP** per (variable-height task, time), with `L`
the height's lower bound. It is `guaranteed_contribution_row`, shared with the
posted constraint's energy set, which reaches it from the other side (see "A
variable demand, and where it lands instead"):

```
rup  Σ_k 2^k·cc_{i,t,k} + L·¬active_{i,t} >= L   :  @c[id][<i>_<t>_cge]  <the height's lower-bound line> ;
```

added to the capacity row with coefficient one, so the bits cancel exactly and
what is left on that task is `L·active_{i,t}`.

It closes for a reason, which is worth writing down because the alternative is
believing a pass rate. Negating the target forces `¬active` to zero — its
coefficient `L` exceeds the slack `L−1` — leaving
`{Σ2^k·cc_k ≤ L−1, Σ2^k·cc_k ≥ Σ2^j·hb_j, Σ2^j·hb_j ≥ L}` over two
power-of-two bit counters. Induct on the top bit `2^s`: if `L ≤ 2^s` the negated
target zeroes `cc_s`, the `cge` row then zeroes `hb_s`, and the same system
recurs one bit narrower; if `L > 2^s` the bound row forces `hb_s = 1`, `cge`
forces `cc_s = 1`, and it recurs with `L' = L − 2^s`. Every step is
single-constraint slack propagation, so any unit-propagation fixpoint finds it
whatever the order — which is also why the hint order does not matter, and why
the negated target does not need to be named in the hints.

Swept over several thousand `(L, ub(h), bit width)` shapes before being believed,
including contribution bits narrower than the height's, which is what happens
when the install-time upper bound is tighter than the declared one. The negative
controls fail: a target one stronger than justified is refused, and so is one
with the bound line withheld from the hints.

The `pol` this replaces is the `cge` row plus the bound, then a **saturate** to
cap the reification constant down to the degree, then a literal axiom
`(2^k − min(2^k, L))·cc_k ≥ 0` per bit to put the coefficients back. It works —
and needs less than it looks, since `ia`'s implication check performs the
saturate-and-restore itself, so `pol <cge> <lb> + ;` with an `ia` pin is enough.
It is three times the code and O(bits) more addends than the RUP.

**Which bound.** The one the height has *now*, through
`need_pol_item_defining_literal`, exactly as the capacity's reduction does and
for the same reason: the declared bound is a weaker number the moment anything
has tightened it, and a declared zero would give the conversion up altogether on
models that reach a height through an `Element` over a mode variable. The unit
saying the atom holds is what makes the resulting row unconditional, permanently,
the bound having been reached before the search started.

**What stays set aside** is a height that cannot be argued about at all: a
**view**, whose reification is emitted over its own bit vector so the height's
bound rows have nothing to cancel against — and which `bound_rows` cannot even be
asked about — or a lower bound of zero, which guarantees nothing.

**Converting is not always a gain**, which is the one thing here that is
arithmetic rather than proof. `kappa` is the largest subset sum of the heights
the capacity allows, so adding a task can only push it up: heights `{3, 3}` under
a capacity of eight give six, and converting a task at a guaranteed demand of two
gives `{3, 3, 2}`, whose largest subset sum at most eight is eight — no
strengthening where there used to be two units of one. Against that, the
converted task's energy joins the overload check. `CumulativeStrengthening`
therefore assesses the donor both ways and keeps the bigger reduction;
`CumulativeDonorView::with_converted_heights_set_aside` is the other candidate.
The two multi-donor presolvers need no such choice: a converted task can only add
a conflict edge or a column.

Unlike the end-proxy publication of the length half, this one has a tripwire. A
recipe pins what `recover_constant_argument_row` returns with an `ia`, whose
implication check is syntactic, so a conversion landing on the wrong row is
refused immediately — which is what `cumulative_strengthening_var_capacity`
already checks for the capacity half, and what two deliberate corruptions of the
conversion (claiming one more than the demand, and using `ub(h)` in place of
`lb(h)`) are caught by in all three presolvers' fixtures.

### Deriving over an optional donor

A *derived* Cumulative (issue 04) works over an optional donor, and the
striking thing is how little it takes. The rows are the argument, and an
optional task's presence is a conjunct *inside* its activity flag rather
than a term beside it, so `Σ h_i·active_{i,t} ≤ C` is the same row either
way. Every recipe built on one — subset sums, at-most-ones, coefficient
raising, cover cuts — reads it identically, and none of them changes at
all.

What does change is what the derived propagator may *say*. Pinning
`active_{i,t} = 1` now needs `presences[i] = 1` too, so
`DerivedCumulativeTask` carries the donor's presence argument and
`install_derived_cumulative` resolves it through
`cumulative_task_presence` — the same function `Cumulative::prepare`
resolves its own with, shared precisely so that the two cannot come to
different verdicts about which flags carry a literal. From there
`propagate_cumulative` is the code that already knew how to do this, and
`reason_with_presence()` supplies the literals.

The window-energy lemma then comes out right without being asked. Its
per-time step adds `active`'s `[f]` half, which for an optional task *is*
`active ∨ ¬before ∨ ¬after ∨ ¬p`, so summing the window's worth of them
gives

```
Σ_{t∈[a,b)} active_{i,t}  +  activity·¬p_i  ≥  activity
```

— the conditional form, for free. That leftover `activity·¬p` rides
through the consuming `pol`, which therefore does not reach a
contradiction on its own; the wrapping RUP disposes of it, because
`p_i = 1` is in the reason. Which is exactly why the rule may only speak
for tasks that are *known* present, and why both consumers filter on
`is_present` before counting anything.

At the root usually nothing is known present, so a presolver's energy
bound counts an optional task as absent. That is weaker, not wrong. What
it gives up is the conditional bound

```
capacity × window  ≥  Σ_i energy_i · p_i
```

which is an implied linear constraint over the presences rather than
anything a makespan variable's lower bound can hold, and so belongs with
the conditional-bounds follow-up below rather than here.

The multi-donor case is covered too (#1136), by keeping every bridge to
the one case that needs nothing new. `recover_conjunction_flag_bridge`
bridges `before` and `after` and adds one donor's forward half to the
other's reverse half. A presence conjunct is not bridged at all. When both
donors carry the same literal, it appears once with each sign and cancels,
as the shared terms of `recover_flag_bridge` do. So `InferredDisjunctive`
and `InferredCumulative` make a task's resolved presence part of its
identity, beside its start and length. Two appearances are then the same
task, and are ever bridged, only when they carry the same literal. The
same start optional on one donor and mandatory on another, or under two
different presences, is two tasks. Mixed arities, which would change the
degree arithmetic, never meet in a `pol`. An optional task's guaranteed
duration is zero, and that is what both presolvers rank and report
bounds by.

Variable arguments they *do* take, by the same route: each reduces the row
it is about to argue over before doing so --- `InferredDisjunctive` its
witness's, before recovering the pairwise at-most-one from it;
`InferredCumulative` each row of the lifting programme, before lifting
anything out of it. Both then weaken over the donor's **usable** positions
only, since a set-aside task's terms went out with the reduction and `w`
on a variable the constraint no longer mentions is refused.

A variable **height** they take by converting it, not by setting it aside:
its bits become `lb(h) x active` before anything is lifted or recovered,
so the task keeps a column in the matrix and an edge in the conflict
graph. Neither presolver has a choice to make about it --- a converted
task can only add one of those --- which is what separates them from
issue 06's, whose argument is a subset sum and can be made worse by one.

A variable duration they take too, and it costs them nothing but a choice
of bound. A window takes `ub(l)`, which is what the donor encoded its
flags over and so the only thing that finds them; an energy sum or a
ranking takes `lb(l)`, which is the work every solution has to contain.
Tasks are matched across donors by the length *variable*, since the same
variable is the same duration whatever its bounds come to, and two
different ones are not even where their bounds agree today.

`constraint_type()` is `cumulative_optional` for the optional form, so
the verified-encoding chain does not silently match it against
`cake_pb_cp`'s `cumulative` encoder, which would re-derive a strictly
weaker set of capacity rows. `cake_pb_cp` has had its own
`cumulative_optional` encoder since CakeML `930601d6` (#1417), which is ours.

## The height rule (#1239)

Every rule above moves a start, or a presence, or reports a conflict. Until
#1239 nothing lowered a variable height, not even to the capacity, so a height
domain wider than the resource was walked by search one value at a time: three
tasks on capacity 5 with one height in `[2, u]` took about 96 recursions per
value of `u`, 9.6 million at `u = 100,000`.

**The rule.** A task known present, whose length is at least 1, takes its
height at every point of its footprint `[s, s + lb(l))` wherever it starts. So

    h_j  <=  max over s in [lb(s_j), ub(s_j)] of  min over t in [s, s + lb(l_j)) of  room_j(t)

where `room_j(t) = ub(capacity) - (mand_load[t] - j's own mandatory load at t)`
is what everyone else leaves. With an empty profile that is the capacity, which
is all the issue asked for. With a profile it is whatever the roomiest
placement leaves, which is as much as time-tabling can say. It is computed by a
sliding minimum over `j`'s footprint, which stops as soon as some placement has
room for `ub(h_j)`. A task is skipped without a scan when `ub(h_j)` fits on
top of the largest mandatory load anywhere. The rule runs under
`CumulativeRules::time_table`, and is counted as the `time_table_height` row.

Two kinds of task are left alone. A task whose length may be zero takes nothing
anywhere. An optional task not yet known present may take any height at all if
it turns out absent. A bound that holds only if it is present is a conditional
bound, and as with the starts there is nowhere to keep one.

**The certificate is presence falsification's.** Counted at `bound + 1`, the
task has nowhere to start: every placement's footprint has a time with less
room than that. That is exactly the situation presence falsification argues
about, with the hypothetical height in the absence's place. The same lb chain
runs over the task's whole start domain. Each step's line reads "either `j`
starts later than this, or `h_j < bound + 1`". The last step carries only
`h_j < bound + 1`, for the same reason the presence chain's last step drops its
start disjunct.

One thing is new. The pushed task's pin counts its contribution at the
*hypothetical* height:

    contrib_j + (bound + 1) * Sum ext  >=  bound + 1

Its height bound comes from the negated `h_j < bound + 1` disjunct, not from
the reason's `lb(h_j)`. This is the same RUP as before, against a different
order literal on the same variable. `pin_pushed` takes it as an optional
argument. Only an upper bound moves, and the justification reads only lower bounds
live. That matters because a justification runs after its push has landed, so
anything it reads live sees the pushed domains. That shape has been a recurring
bug in this family.

**What a mutation can catch.** The rule is conflict-shaped, and the presence
section's lesson applies: corrupt the destination. `LowerHeightOneTooFar`
claims the bound one lower, where some placement still has room. The chain
then runs out of blocked times and the wrapping RUP has nothing to close on.
That lane rejects on the `profile` fixture under both arms.

The two route corruptions, `HeightEmitNothing` and `DropHeightContributor`,
are a different story. On the hand-made fixtures, unit propagation over the
start-checkpoint rows closes the conclusion with no chain at all. A task's own
checkpoint row caps its height directly, and the neighbours' rows relate the
starts. This is the same thing that retired the presence family's
`emit_nothing` lane at the encoding flip. A random search was needed to find
an instance where the chain is load-bearing. Over 303 random root firings, all
of whose honest proofs verified, `HeightEmitNothing` was rejected on 25 and
`DropHeightContributor` on 10. The `crowded` fixture in
`cumulative_height_test.cc` is one of the instances where both are rejected,
and both lanes run on it under both arms.

## Edge-finding, and the reason-free window-energy row

**A note on the issue numbers in this document.** #733 and #732 were
filed against `Disjunctive` --- "certified edge-finding for Disjunctive,
then Cumulative" and its not-first/not-last counterpart --- and were
closed by the *cumulative* PRs #743 and #745, which is why an earlier
version of this document credited two cumulative rules to disjunctive
issues. The disjunctive halves were done separately and later, as #751
and #752; where a rule here shares a certificate with one there, this
document says so and names both.

The rule (PR #743): at a window `[a, b)` with `Theta` the tasks contained in it,
`energy = sum p_i h_i` over `Theta` and `width` the window's occupiable slots, a
task `j` with one end inside the window and one outside is pushed away from it.
Writing `rest = energy - (capacity - h_j) * width` for the contained energy that
exceeds what could be there if `j` ran at full height throughout, a `j` starting
inside cannot start before `a + ceil(rest / h_j)`, and a `j` ending inside
cannot start after `b - p_j - ceil(rest / h_j)`.

**The certificate is the overload check's, emitted under the negated
conclusion.** Over the same window: the contained tasks' energy by the
window-energy lemma, plus what `j` must still occupy if the conclusion were
false, against the same `C_t` rows. That overflows the window, so the `pol` is
contradictory and the framework's wrapping RUP turns it into the push. One
window, no chain — which is what the follow-up below used to say could not be
done.

What makes it affordable is that the energy lines are made **reason-free**.
`derive_window_energy` resolves the order literals its sum leaves over against
the current bounds, which is good for exactly one inference.
`derive_guarded_window_energy` weakens them onto two guard literals instead,
along the order encoding's own monotonicity, giving

```
sum_{t in [a,b)} active_{i,t} + low_coeff·~[s_i ≥ low_guard] + bound·[s_i ≥ high_guard] ≥ bound
```

which holds for every value of `s_i`. That lives at `ProofLevel::Top` and is
cited by every later firing over the same window; a citing firing discharges
whichever guards its reason refutes and leaves the one the conclusion is about
standing. Measured over the Pack instances, a row is cited between 322 and 3455
times for each time it is derived, because a window is a pair of an earliest
start and a latest completion time and those repeat constantly.

Three things worth knowing before touching it.

- **The clipping is not a separate mechanism.** A guard the ladder cannot reach
  — because it sits the wrong side of a survivor — is discharged by that
  survivor's own literal axiom, at a unit of the bound each. That count *is* the
  difference between a contained task's whole `p_i` and a pushed task's clipped
  contribution.
- **Both guards must be stated against the clipped window.** A window can run
  past the last time a task could be active, and the lemma clips there. A guard
  outside that leaves survivors nothing can weaken onto, and on a task whose
  flags start after the window does it discharged the only survivor there was.
- **The propagator asks `window_energy_bound` for exactly the bounds the
  derivation will be given**, not for the state's. The row is a model fact; the
  state is the looser of the two in one direction and the tighter in the other,
  and either way the rule would then fire on energy the certificate does not
  establish. There is no mutation lane that can catch this, because citing a row
  at the wrong threshold usually yields a *stronger* row that verifies happily.

Testing is `cumulative_edge_finding_test`, whose fixtures are a window packed to
capacity by tasks with **empty mandatory parts** — without that, time-tabling
makes the same push and unit propagation closes the conclusion's RUP whatever
the derivation above it says, so the fixture measures nothing. Six mutation
lanes, all rejected.

### The scan, and what it costs (#742)

The inferences cost nothing measurable; finding them is the whole cost. Capping
firings at zero leaves the scan running in full with a search identical to the
rule being off, so the difference is the scan. On `data_pack/pack021`, 2,630,518
recursions either way:

| | cycles | instructions | |
|---|---|---|---|
| edge-finding off | 143.5G | 495.7G | |
| scan, nothing fires, before #742 | 221.2G | 781.2G | 1.54x |
| scan, nothing fires, now | 174.8G | 625.8G | 1.22x |

Over that run 805M windows were swept, 174M got past the per-window guards, and
each of those looked at about 19 of the instance's 23 tasks, 3.36G visits in all.
38% of the visits were to a task with both ends in the window or neither, 35%
failed detection, 24% found the task already where the push would put it, and
under 1% would have fired. The scan cost about 85 instructions a visit, in checked
`Integer` arithmetic, a `State` lookup for the already-held test, and a
division, deep inside a function long past the compiler's inlining budget.

All of those tests read the sweep's snapshot, so `EdgeFindingScan` makes them
up front, in a function of its own over a flat array, in plain arithmetic whose
range is checked once a call. The already-held test is asked of the snapshot,
as `rest <= h_j · (room the bound leaves)` rather than through `⌈rest / h_j⌉`:
bounds only tighten during a sweep, so what the snapshot holds the live bound
holds too, and the state is asked only for a task the snapshot cannot settle.
The propagator's loop body is unchanged and runs over the tasks that are left,
in the same order, so the search, the proofs and every rule counter are
unchanged. (`already_true` is carried per task left, not per window, so that a
window abandoned partway by a push that empties a domain counts what the old
scan counted before it stopped.)

Measured on `pack021` with the rule firing, at identical search and identical
counters: edge-finding 0.76x the cycles of before, TTEF 0.70x, the energetic
form 0.97x (its cost is the window-energy lemma per task per window, which the
filter cannot reach). Over `data_pack` and `data_bl` at 60 s, the 37 instances
that close under both versions close with identical recursion counts, and on
the 58 that time out the new scan gets through a geometric mean of 1.20x the
nodes (0.99x to 1.74x), with a better incumbent on two and a worse one on none.
Twenty-four proofs (four arms on six instances) are byte-identical, `.opb` and
`.pbp`.

The same sweep says the rule now pays even on the instances #742 was filed
over, where it used to be a loss: against the rule off, it closes 37 instances
to 35, and its incumbent is better on three and worse on none (main's scan
already got the same closures, and no worse incumbent). Turning it on by
default is a separate decision.

**Tried and not kept: masks over the task orders.** A task's being inside at
one end is `est >= a` XOR `lct <= b`, and both terms are prefixes of a fixed
order of the tasks, as is the set heavy enough to pass detection. Masks per
prefix length, built once a call, take the visits from 3.36G to 0.85G. But
building them costs three sorts and as many allocations a call, which on
instances of 20 to 30 tasks is more than the visits they save (+21% cycles per
recursion on a PSPLIB J60 instance), and on the larger ones they won by a few
percent where they won at all. What is left after them is almost entirely tasks
already held, which depend on the pair of task and window and are not a prefix
of anything; Vilim's Theta-Lambda tree, with the responsible set reported for
the certificate, is still the route to doing better than cubic.

## TTEF: the same certificate, with the profile added (#696)

Time-table extended edge-finding is to edge-finding what `(TTOC)` is to the
overload check. The tasks a window does not contain still put their
mandatory-part load into it, so `rest` is computed against

```
window_total = energy + (profile_within(a, b) - inside_mandatory)
```

with the pushed task's own mandatory load taken back out, since its clipped
energy already covers those time points and each time point has one `C_t` row
to cancel against. `CumulativeRules::time_table_edge_finding`, off by default.

**The certificate is edge-finding's, plus the pins `(TTOC)` already emits.**
Same window, same guarded rows, same `pol`; the profile term is the same
`pin_contributor` line per mandatory `(task, time)` pair that the overload check
uses. Nothing new was needed, which is the answer to the question #696 asked.

Two things are worth knowing.

- **The pins are read from the live bounds, not from the `mand_load` snapshot
  the sweep was set up from.** A mandatory part only grows as the sweep pushes
  bounds around, so the pins claim at least what the firing's arithmetic
  counted, and a `pol` carrying more energy than it needs closes just the same.
- **The pins are usually not load-bearing at all.** Without them the `pol`
  leaves the non-contained tasks' `active` terms uncancelled, and unit
  propagation assigns those from the reason's own bound literals — so the
  wrapping RUP closes anyway. Dropping *every* pin is rejected on only 13 of 248
  searched instances. They are emitted because those 13 exist, not because the
  common case needs them.

That second point is what makes the fixtures hard. A fixture has to make the
pins matter *and* land its push somewhere a solution actually sits — where the
push is merely valid rather than tight, "one too far" is valid too and VeriPB
verifies the corrupted proof. `cumulative_ttef_test --search` generates random
instances and keeps the ones satisfying both, `--describe` prints what one does,
and `--instance=` runs a mutation against a candidate; the two `sharp` fixtures
came out of that, and the two `profile_push` ones are hand-built to *explain*
the rule rather than to test it. Five mutation lanes, all rejected; two more
went with the flip (#943), having stopped discriminating once the checkpoint
rows could close what they corrupted.

`OmitCapacityLine` is not among them: it is accepted on every TTEF fixture
searched, for the same reason dropping the pins usually is.

**Measured, 175 instances at 60 s** (`data_bl`, `data_pack`, `data_la_x`), over
the 36 that every arm closed:

| arm | recursions | vs ef | propagations | vs ef |
|---|---|---|---|---|
| no edge-finding | 7,227,100 | 3.062x | 72,057,194 | 2.450x |
| edge-finding | 2,359,885 | 1.000x | 29,411,592 | 1.000x |
| TTEF | 1,768,271 | **0.749x** | 23,452,325 | 0.797x |
| energetic | 1,573,267 | **0.667x** | 21,566,293 | 0.733x |

TTEF has fewer recursions on 35 of the 36 and more on none. Do not read the
wall times from that sweep: the arms differ in per-node cost, and `data_la_x`
closes nothing at 60 s in any arm.

What it costs: over `data_bl`, 67.1M firings, of which **72.6% are ones
edge-finding would not make at all**, carrying **2.93 pins per firing** (most 21)
against 4.54 contained energy rows. So the pins roughly double a firing's proof
lines. They are also **15,037x reused** — 13,065 distinct `(task, time)` pairs
across 196M citations — so a guarded, cached pin in the shape of
`derive_guarded_window_energy` over `[t, t+1)` would amortise them away, exactly
as the contained rows already are. Not done: the guards of a one-time-point row
are fixed by `(task, time)` alone, which is why the reuse is so high.

`CumulativeRules::energetic_edge_finding` is the same rule with every task's
*guaranteed* energy in the window in place of contained-energy-plus-profile.
That is what `window_energy_bound` computes anyway, so it needs no pins at all,
and it is stronger. The row above is what it buys, and the propagation cost of
recomputing the sum per window is not paid for on this family, so it stays off
by default.

### Certifying it: the same certificate, a different set of rows (#755)

It is edge-finding's certificate with the cited rows swapped, and nothing else
changes: the same capacity lines over the window, the same closing pol, the
same negated-conclusion guard on the pushed task's row. What differs is which
rows go in.

| arm | rows cited | pins |
|---|---|---|
| edge-finding | one per contained task, guarded by the *window* | none |
| TTEF | the same, plus the profile term | 2.93 per firing |
| energetic | one per candidate, guarded by the task's *own bounds* | none |

The guards a non-contained task's row carries are exactly the start bounds
`guaranteed()` asked `window_energy_bound` about, so the row establishes
neither more nor less than the detection counted — which is the invariant that
keeps the propagator honest here, as it does everywhere else in this rule
family. Both guards are discharged by the reason, because the reason carries
every task's bounds whether or not the window contains it. That is why the
profile term's pins have no counterpart: a pin exists to say "this task is
*here*, at this time point", and a guarded energy row says the same thing about
a whole window in one line.

The bounds cited are the ones the sweep captured when it built its candidates,
not the live ones. An earlier push in the same sweep may have tightened them,
and a guard at a stale bound is one the reason still entails — and it is also
the bound the detection's arithmetic used, so the two cannot drift apart.

**What is left open, and it is the cache key.** A contained task's guards come
from the window, so its row is the same at every node and is cited over and
over. A non-contained task's come from bounds that move, so its row is derived
far more often than it is reused. Weakening those guards deliberately — buying
reuse at the price of a looser bound — is the experiment, and it is not made
here.

**Mutation lanes.** `drop_energetic` is the one this rule needs: it leaves out
the row of a task the window does *not* contain, which is the only energy plain
edge-finding would not have cited. `drop` removes a contained task's row and so
says nothing about what is new, which is why the two are separate lanes rather
than one. Both are rejected on the fixtures, along with `toofar` and
`capacity`.

## Not-first / not-last: the same certificate, different thresholds (PR #745)

A task that cannot start before every task the window contains has ended must
start after the earliest of those ends; and a task that cannot end after every
one of them has started must end before the latest of those starts. So the
thresholds are the contained set's own `min ect` and `max lst`, not a figure
computed from the leftover energy --- which is what makes this a different rule
rather than a weaker edge-finding.
`CumulativeRules::not_first_not_last`, off by default.

**The certificate is edge-finding's, unchanged.** Same window, same guarded
rows, same `pol`; what differs is the threshold and which guard carries the
negated conclusion, and `derive_guarded_window_energy` already takes both as
parameters. Nothing was added to the proof vocabulary, and the first proof
generated verified.

**What is new is which tasks it can speak about.** Where a task has one end
inside the window, edge-finding's threshold is the furthest an energy argument
over that window can reach --- `step = ceil(rest / h_j)` is exactly the largest
`v` for which `energy + h_j * minoverlap(a, b, est_j, v-1) > supply` --- so its
push subsumes this rule's and the live-bound test drops the duplicate. Measured
over `data_bl`, **every one of 6,316,773 firings is on a task that SPANS the
window**, which is the case the edge-finding section documents as one where
nothing can be said. A spanning task's guaranteed energy is a hump in its start:
it rises until the task is fully inside the window and falls after, so no
closed form pushes it, and restricting the start to one side of a threshold is
what makes the hump's *minimum* say something.

One wrinkle in the guards. A spanning task's lower bound is to the left of the
window, so the low guard cannot be `clipped_window_start`, which would not be
dischargeable. It is `min(lb(s_j), clipped_window_start(j, a))`: any guard at or
past the window's start already discharges every survivor the ladder has, so
where the bound is inside the window the window's own start does just as well
--- and being a fact about the window rather than about the search, the row it
derives is the one edge-finding already keeps, rather than one keyed on a bound
that moves.

**Measured, `data_bl` + `data_pack` at 60 s**, over the 37 instances every arm
closed:

| arm | recursions | vs baseline | propagations |
|---|---|---|---|
| edge-finding | 3,852,140 | 1.000x | 45,917,542 |
| + not-first / not-last | 3,846,036 | 0.998x | 45,847,449 |
| TTEF | 2,244,499 | 1.000x | 30,271,109 |
| + not-first / not-last | 2,238,267 | 0.997x | 30,071,983 |

It changes the search on 5 of 37 over edge-finding and 8 of 37 over TTEF, never
for the worse, and no arm disagrees about an optimum. But it fires in the
millions to buy that 0.3%, and at 60 s it **closes fewer instances than leaving
it off** (37 against 39, and 38 against 39 alongside TTEF) --- the scan costs
more than the pruning returns. Hence off by default, and hence the honest
summary: certifiable for nothing, and worth nearly nothing.

**What is certified here is a weakening of the published rule (#746).** The
conclusions are the published ones, and the propagator reproduces Schutt &
Wolf's (CP 2010) worked example number for number. Their *detection* condition,
and Kameugne et al.'s (CPAIOR 2018), take the pushed task's overlap at **one
end** of the negated conclusion's start range; this takes `window_energy_bound`
over the whole range, i.e. the minimum over both, because that is exactly what
`derive_guarded_window_energy` can derive and the certificate then cites. Where
each paper's setting makes the overlap monotone across that range the two
coincide; where it does not, they diverge --- 3535 published-only firings
against 7 of ours on one seed, so the two conditions are **incomparable**, each
firing where the other does not.

**The disjunctive side answered its own version of that question first.** #752
carried the same weakening onto `Disjunctive`, where it is worse --- every one
of our firings is also a published firing, and over #757's wider draw (20,000
random instances at each of four and five tasks) 38-41% of the published firings
are theirs alone --- and #757 found where the extra strength comes from there:
not a different lemma but a different **window**. The published unary argument
runs over `[ect_j, lct(Ω))`, whose left edge is *derived from the negated
conclusion* rather than carried by the reason, and a task is put inside it by a
pairwise ordering that #734's own refutation pol supplies as a two-literal
clause. That certificate is machine-checked, and was measured and then declined
(#760).

### #746, settled: the published argument is not a window-energy one

**Both papers are sound as printed, and neither carries a standing assumption
the transcription drops.** Suppose the not-first conclusion fails, so some
schedule has `s_i < ECT(Ω)`. Every task in `Ω` has `ect_j > s_i`, so its actual
end is after `s_i` --- which means any `j` with energy *before* `s_i` satisfies
`s_j < s_i < s_j + p_j` and so is **running at `s_i`**, beside `i`. The capacity
row at that one time point gives `Σ c_j ≤ C − c_i` over exactly those tasks, so
across the whole prefix `[est(Ω), s_i)` the set can use `C − c_i` per unit and
not `C`; over `[s_i, u)` with `u = min(ect_i, lct(Ω))` task `i` runs throughout,
so the same holds; and `[u, lct(Ω))` supplies the full `C`. All of `e_Ω` lies in
the window, so

```
e_Ω  ≤  (C − c_i)(u − est(Ω)) + C(lct(Ω) − u)
     =   C(lct(Ω) − est(Ω)) − c_i(u − est(Ω))
```

which is the negation of the published condition. Mirrored for not-last, where
the step reads: every `j` starts before `i` ends, so any `j` with energy after
`i`'s end is running at `i`'s last time unit --- the remark Schutt & Wolf make
when they motivate their pseudo-tasks.

**That step is contiguity plus `ECT(Ω)` at a single time point**, and it lowers
the capacity available to the set across a *prefix* of the window.
`derive_guarded_window_energy` cannot see it: it bounds, per task, how much of
*that task* must fall inside a window, and it is complete for that. So the
divergence is real, and closing it is a different lemma rather than different
thresholds.

Checked as well as argued, in `~/claude/tmp/nfnl-746/`: every `(i, Ω)` pair on
8,874 tiny CuSPs, each conclusion tested against the **complete** solution set.
~4,800 published firings, none removing a solution --- including the ~2,000 that
depend on the unclamped end. Two further numbers shape the work item:

- **~95% of the divergence is the unclamped end** and ~5% the endpoint choice,
  so sub-windowing alone was never going to close it;
- but **97% of published firings are derivable over *some* window anyway**
  (622/642 not-first, 564/578 not-last, usually not the paper's own) --- #757's
  derived-window mechanism. The residue is reachable by no window and no task
  set at all.

### And what the gap is worth

`CumulativeRules::not_first_not_last_published` fires the published condition
verbatim, so the difference can be priced the way #757 priced its own. Over `data_bl` + `data_pack` at 60 s, the same 37 instances:

| arm | vs the detection we certify | better | worse |
|---|---|---|---|
| published, over edge-finding | 0.991x summed, 0.999x median | 23 of 37 | 0 |
| published, over TTEF | 0.999x summed, 1.000x median | 13 of 37 | 3 |

The largest instance carries **46%** of the summed saving; without it the ratio
is 0.995x. So the published detection is genuinely stronger here --- it never
loses on top of edge-finding, where our own rule changes the search on 5
instances and it changes 23 --- and it is worth **under 1% of the search**,
which is what #757 concluded on the other encoding by a different route. Neither
detection pays for its own sweep: at 60 s the published arm closes 38 instances
against plain edge-finding's 39.

**That is the paper claim, now on both encodings.** Where a rule certifies a
weaker detection than the literature states, the gap is priced rather than
confessed: 0.6% of the search on `Disjunctive`, under 1% here. (Both figures
are for the detection asked over the window sweep's sets. Asked over every
set it can use, it is worth far more on both encodings; see "Which Ω: every
one", below, and `disjunctive-proof-logging.md`.)

### Certifying the published condition, by contiguity (#746)

The measurement above is a reason to leave the switch off by default, not a
reason to leave it unprovable, so the certificate is built. It is not the
window-energy lemma's --- §"#746, settled" above is the proof that it cannot
be --- and what it is instead is the contiguity argument written down there,
turned into rows.

Over the contained set's own window `[est(Ω), lct(Ω))`, and for not-first:

```
active_{k,u}  ⟹  active_{k,v}        for k ∈ Ω and u ≤ v < ECT(Ω)
```

because `before` is monotone in the model and `after_{k,v}` follows from the
reason's `s_k ≥ est_k` and `l_k ≥ p_k`, `ect_k` reaching `ECT(Ω)` by definition
of `Ω`. So Ω's whole load over the prefix is capped by its load at one time
point, and if the pushed task is running *there* the capacity row at that point
caps the prefix at `C − c_j` rather than `C`. Summed over the window that is
exactly the published inequality.

The pushed task is running at `v` when `s_j ≤ v` — the negated conclusion,
which reaches `ECT(Ω) − 1` — and `s_j + l_j ≥ v + 1`, which the reason reaches
at `ect_j`. Both hold at `v = ECT(Ω) − 1` exactly when `ect_j ≥ ECT(Ω)`, and
then **one pol does the whole rule**. Where `ect_j < ECT(Ω)` no fixed time
point works: the meeting point is `s_j` itself, a variable. The derivation
becomes a **chain**, walking the bound up `p_j` at a time in the way the
time-table push already does, each rung weakened by its own conclusion and
deposited under the reason for the next rung's unit propagation. Every rung
charges the window at least what the detection counted --- rung `i` caps
`[est(Ω), min(r_i + p_j, lct(Ω)))` and `r_i ≥ lb(s_j)` --- so the first already
suffices and the rest only carry the bound the rest of the way. The chain stops
at the target or at a running bound the reason already contradicts, whichever
comes first; walking past the pushed task's own domain was a real bug the
`--random` lane found.

Not-last is the same sentence backwards: Ω's activity is monotone *down* from
`LST(Ω)`, the suffix rather than the prefix is capped, and it is the pushed
task's own upper bound rather than its lower one that puts it beside them.

**Backwards, one half of the row comes from the other end (#778).** Forwards,
both halves of `active_{k,v}` come from the reason: `before_{k,v}` from
`s_k ≤ u ≤ v`, and `after_{k,v}` from `s_k + l_k ≥ ect_k > v`, which is what the
`materialise_after_sum` pin and the initialiser's `end ≥ t+1 → after` bridge
lemma are for. Backwards there is no such reason: `v ≥ LST(Ω) ≥ lst_k` supplies
`before_{k,v}` and nothing supplies `after_{k,v}` except `after_{k,u}` itself,
`u ≥ v` and the task still running at the later time. Whether unit propagation
sees that depends on what `after` is reified on. A constant length puts it on
`s_k` alone --- `s_k ≥ u − p_k + 1` against `s_k ≤ v − p_k` is a bound conflict
the bits close --- but a **mode fixes a duration**, and then it is reified on the
sum `s_k + l_k`, where `≥ u + 1` and `≤ v` are each satisfiable term by term,
neither propagates anything, and the row's RUP has nothing to close on. So the
rung says it instead, with `recover_flag_bridge` on the two `after` flags: one
`pol` adding `after_{k,u}`'s `[r]` half to `after_{k,v}`'s `[f]` half, in which
the whole sum cancels and saturation leaves the two-literal clause. It goes out
only when both the start and the length vary, which is exactly when the
reification is two-variable --- the same condition `materialise_after_sum`
guards on, and the one under which the `end` proxy exists at all.

This is why the rule verified everywhere it had been run and rejected on
multi-mode instances: every fixture and every lane gave `Cumulative` constant
lengths, and the certificate is *a different derivation* over a variable one
rather than a wider one. `cumulative_published_nfnl_test`'s `variable_length`
fixture and its `--random-var` lane are what a variable duration is now run
against.

Everything is stated in **activity** space rather than in the bit-linearised
contribution space the capacity rows use, because contiguity is a statement
about activity. A variable-height task's capacity term is converted back with
the same `guaranteed_contribution` line `energy_contribution` would have used to
convert the other way, so the line count is the same either way.

**What the mutation lanes say, and what they cannot.** `emit_nothing` is
rejected on 171 of 238 firing instances, so the derivation is load-bearing;
`drop_pin`, `drop` and `toofar` all bite. Dropping the *contiguity rows* does
not, in either a one-row or an every-row form, on any of ~1,700 instances: the
detection's own margin absorbs `lb(h_k)` units per row, and what the pol no
longer reaches the wrapping RUP finishes. `cumulative_mutations.hh` records
that as deliberately absent rather than shipping a lane that always passes. The
rows stay because without them the pol's arithmetic cannot reach the published
threshold at all, and a proof whose pol stops short of its own claim is not a
certificate of the published rule however VeriPB finishes it.

Testing is `cumulative_nfnl_test`, whose fixtures were searched the same way
TTEF's were and against the same two conditions --- the rule must move a bound
that time-tabling, the overload check, edge-finding and TTEF together do not,
and the bound must be one a solution sits on. Its mutation harness differs in
one way from the other two, and deliberately: it does **not** insist the root
was reached. A push corrupted one step too far can empty a domain outright,
leaving no root to report, and the proof of that emptying is exactly the
corrupted step. Where a mutation is a no-op the root *is* reached and veripb
accepts, which fails the lane, so the verdict is veripb's either way.

`PushOneTooFar` had to be wired into this rule's own pushes. Until it was, the
lane was corrupting an edge-finding firing on the same instance and reporting a
rejection that said nothing about not-first / not-last.

### Which Ω: every one

The published condition is stated for **any** set `Ω` of tasks other than the
pushed one. The detection above asked it only of the window sweep's sets: a
window's whole contents, with a task the window contains skipped. That is
#1247's and #1249's restriction on the unary side, and it costs the same
here.
- **How often.** On 3,000 random instances, a brute force over every `Ω`
  finds a push missed at 22 of the 2,109 roots that are not refuted outright.
  10 are on a task inside `Ω`'s window, and 13 need a proper subset of every
  window holding `Ω`.
- **What it costs in search.** Over every `Ω`, the search on `data_bl` +
  `data_pack` takes about 12% fewer recursions (below).

**The complete family.** What an `Ω` claims depends only on its energy, its
`est` and `lct`, and its `ECT` (for not-first) or `LST` (for not-last). So a
firing `Ω` lies inside
`{k ≠ j : est_k ≥ est(Ω), lct_k ≤ lct(Ω), ect_k ≥ ECT(Ω)}`, which has the
same three figures and at least the energy, so it fires too. Every set worth
asking about is therefore fixed by three thresholds: an `est` floor `E`, an
`lct` ceiling `L` and an `ect` floor `F`. That is one more than on the unary
side, where the window the negated conclusion derives does not depend on
`est(Ω)`. Here the window is `[est(Ω), lct(Ω))`, so it does, and a sweep over
all three is quartic.

**The sweep.** The condition is linear in `E`:

```
max over E of  e(E) + (C − h_j) E   >   C·L − h_j·min(ect_j, L)
```

So for each `F` and each `L` the left side is a running maximum over the
`est` floors, kept per distinct height (one slope each), and asking it of a
task is constant time. That is `O(H·n³)` for `H` distinct heights. Details:
- **The pushed task's own energy.** A task meeting the floors and the ceiling
  is left out of the set. Its energy counts only for `E` at or below its own
  `est`, so the maximum is split there.
- **Empty sets.** Floors above every member's `est` leave the set empty, and
  an empty set's figure can be anything, so the maxima stop at the last floor
  with a member.
- **The strongest push.** The `ect` floors are taken from the top, so the
  first that fires for a task is the furthest it can be pushed.
- **A prefilter.** A firing needs `e(E) > (C − h_j)(L − E)`, the set already
  overfilling what the resource leaves beside `j`. Asked once at the tallest
  task in play, this rules a whole step out for everyone.
- **Arithmetic.** The sweep works in plain arithmetic, with times taken from
  the earliest `est`, under a bound checked once in `Integer`: the total energy
  plus twice the capacity times the horizon. A model past it throws
  `IntegerOverflow`, at a narrower limit than the other rules'
  ([`integer-ranges.md`](integer-ranges.md); `integer_ranges_test` pins it).
- **Not-last** is the same code run on the tasks reflected in time
  (`est' = −lct`, `ect' = −lst`), where its condition reads as not-first's
  does.
- **At a firing.** The set is rebuilt and its own `est`, `lct` and `ECT` are
  asked the condition again before the certificate is written. The floors are
  no tighter than those figures, so the condition holds over the set itself.

**The certificate does not change.** It already argued over a given `Ω` and
its own window, and it holds with the pushed task inside that window. The
window loop keeps only the window-energy detection.

**Measured.**
- **Roots.** On 13,000 random instances the roots are identical to a naive
  all-thresholds sweep's. The brute force finds no missed push except 6
  involving a start of domain `{0, 1}`, which every window rule leaves out
  because it has no order literals to cite.
- **Proofs.** On the 83 instances whose root changed, enumeration proofs
  verify and the solution counts match the rules-off run.
- **Search, on `data_bl` + `data_pack` at 60 s.** The same 35 instances close
  as with the window-sweep version.
  - Over those 35, **0.883x the summed recursions and 0.903x the median**,
    better on 30 and worse on none.
  - Wall time is 1.34x that version's, and 0.95x the window-energy
    detection's.
  - On `Bl2001`, 8.6G `instructions:u` against 7.0G, for 3% fewer
    recursions.

The naive quartic sweep reaches the same search at 15x the cost per node and
closes 28. So the published detection over every `Ω` is worth about a tenth
of the search, where over the window sweep's sets it was worth under 1%. It
is still off by default, with `not_first_not_last`.

**Tests.** `cumulative_published_nfnl_test.cc` adds four bound fixtures. In
each the push is one that everything else certified (time-tabling, the
overload check, edge-finding and TTEF) does not make, and each fails against
the window-sweep version:
- `contained` and `contained_mirror`, a task inside `Ω`'s window;
- `subset` and `subset_mirror`, a proper subset.

All four are also among the enumeration fixtures.

## The overload ladder: one certificate, a tighter line per time point (#550)

`(TTOC)` charges a window `capacity x width` in bulk and subtracts the profile.
Two published rules improve on the same comparison by capping what each
*individual* time point supplies:

* **(TTHE-OC)**, the time-table horizontally elastic overload check (Kameugne,
  Fetgo Betmbe, Noulamo & Tayou Djamegni, C&OR 172 (2024); the formulation used
  here is Cloutier & Quimper's equivalent one, CP 2026 SS2.2.5). A time point no
  task can reach with more than its own tasks' heights does not supply the whole
  capacity: resource nobody can use is not available.
  `CumulativeRules::elastic_overload`.
* **(KAOC)**, the knapsack-augmented overload check (Cloutier & Quimper, CP
  2026). The tasks that could run at a time point have integer heights, so what
  they can between them consume is the largest *subset sum* of those heights
  fitting under what the profile leaves --- not that figure itself.
  `CumulativeRules::knapsack_overload`, which implies the rule above and
  dominates it.

### The three rungs are one comparison

Charge the window each contained task's energy less whatever its compulsory part
already accounts for, and supply it one time point at a time:

    required = e_Theta - sum_i h_i * |comp_i ^ window|
    supplied = sum over t in [a, b) of A_t

With `A_t = capacity - f(I, t)` this **is** `(TTOC)`: each contained task's
compulsory load comes off the required side and goes back on as the supply the
profile removes, and the two rearrange into `e + F > C(b-a)` term for term. Cap
`A_t` by the optional heights at `t` and it is (TTHE-OC); cap it by the largest
total they can reach and it is (KAOC). Nothing else changes --- so this is one
certificate with a tighter line at some time points, not three certificates.

### The certificate

Per time point, a line saying what the contained tasks can take there:

* where the optional heights **exceed** what the profile leaves, start from the
  capacity row `C_t`, pin every compulsory contribution off it
  (`pin_contributor`, which `(TTOC)` already uses) and `weaken` away every term
  that is not a contained task's optional one. What is left is a statement over
  exactly the heights the knapsack reasons about, with right hand side
  `capacity - f(I, t)`. For (KAOC), put it through
  `derive_subset_sum_strengthening` (#544);
* where they **do not**, the capacity row is not the binding fact and citing it
  would supply the window with resource nobody can take. The binding fact is
  each task's own literal axiom, and their sum is the whole cap --- no capacity
  row, no pins, and nothing for the knapsack to improve on, since the entire set
  already fits.

Against those, each contained task's `derive_window_energy` line scaled by its
height, over the task's **own** `[est, lct)` rather than over the window, with
its compulsory times weakened back out --- those charged the availability side,
and counting them twice would leave the pol open.

`weaken` is what makes the item set exact. VeriPB's `w` drops a term and lowers
the degree by its coefficient, which is precisely "remove this from the left of
a `<=`"; without it the knapsack would run over the wrong coefficients and the
cap would be too weak to fire.

### Strengthen only where the conflict needs it

The dynamic programme costs a layer of proof flags per reachable partial sum, at
every time point it is applied to. The certificate sorts the time points by what
the cap buys, applies it biggest-gain first, and stops as soon as the comparison
tips; the marker comment records `strengthened=k/w`. This falls out of the
per-time-point shape rather than needing machinery, and it means a conflict the
elastic cap alone can carry pays nothing for the knapsack at all --- which is
what the `ttheoc` marker means.

### Measured, `data_bl` + `data_pack` at 60 s, over the 36 instances every arm closed

| arm | recursions | vs baseline | propagations | closed |
|---|---|---|---|---|
| time-tabling + `(OC')` + `(TTOC)` | 7,227,100 | 1.000x | 72,057,194 | 38 / 95 |
| + (TTHE-OC) | 5,008,908 | 0.693x | 51,145,525 | 36 / 95 |
| + (KAOC) | 2,832,478 | 0.392x | 29,227,548 | 48 / 95 |

Fewer recursions on 30 of 36 and more on none, and no arm disagrees about an
optimum. **The knapsack cap is what pays**: it more than halves the search and
closes ten more instances at the same wall time. **The elastic cap alone does
not**: 0.693x of the search, but it closes *fewer* instances than leaving it off,
because its per-time-point scan costs more than the pruning returns --- the same
verdict not-first / not-last got, and for the same reason. (#1126 has since taken
most of that scan away; "Where the sweep's time went" below has both rungs
against today's default rules.)

And on top of the edge-finding family, which is the question that decides
whether it is worth having at all --- over the 39 instances both arms closed:

| arm | recursions | vs TTEF | propagations | closed | wall |
|---|---|---|---|---|---|
| TTEF | 7,250,390 | 1.000x | 74,388,179 | 39 / 95 | 98.2 s |
| + (KAOC) | 2,342,923 | 0.323x | 29,856,904 | 49 / 95 | 76.0 s |

Fewer recursions on 26 of 39 and more on none, ten more instances closed, and
**faster in wall time as well** --- so the rule pays for its own O(n^2 * horizon)
scan and then some. It is not subsumed by the energetic family: edge-finding and
TTEF move bounds from a window's total energy, and this refutes windows where
the *shape* of the heights is what does not fit, which no amount of aggregate
energy reasoning sees.

Soundness: 600 generated instances enumerated exhaustively at sizes 8 and 10,
zero solution-count differences against the rules off.

### What the fixtures could not catch

Both bugs found in this rule were the same mistake --- a quantity the check
computed that the certificate never derived --- and **every fixture verified
through both of them**. 11 of 60 proofs on generated instances did not.

* The elastic cap was computed and not derived (above). Every published fixture
  has every task able to run at every time point, so none of them ever reaches
  the branch where the cap binds.
* The energy lines ran over the window rather than over the task, leaving a
  negative coefficient on every `(task, time)` the task cannot reach. Unit
  propagation finishes that from the reason's bound literals often enough to
  hide it, and all four fixtures have every task spanning the whole window, so
  the residue was zero there anyway.

Both are now cross-checked in the justification, which adds up what the pol
actually charges and throws if it disagrees with what the rule fired on. The two
figures come from opposite sides of the propagator --- the incremental
per-time-point arrays against the lines as they are emitted --- so agreeing is
worth something.

The general lesson is the one #696 recorded from the other side: a fixture built
to *demonstrate* a rule is symmetric and generous, and the asymmetric cases are
exactly where a certificate and a check drift apart. Generated instances are not
an optional extra here.

### Mutations

`claim_one_better` (claim one better than the largest reachable total),
`strengthen_one_fewer` and `capacity` are rejected on all three fixtures, so the
integrality argument is load-bearing on both of the strengthening's paths --- the
divisibility one `cloutier_ex2` takes and the layered programme `dp_path` takes.

There is no lane for the compulsory-time weakening. Leaving it out is a real
corruption and VeriPB accepts it anyway: the terms it would have cancelled are
the ones unit propagation assigns from the reason's own bound literals, the same
way `(TTOC)`'s pins are droppable on 235 of 248 instances. The step stays, since
it is what makes the pol itself contradictory rather than only close, but nothing
can test it.

### Variable heights

A variable height is counted at its lower bound, as the energy set counts it,
and that is the item's coefficient. The capacity row does not carry `h·active`
for such a task, though; it carries the bits of the linearised contribution. So
the availability line treats those bits, not a flag, according to the task's
role at `t`:

* **pinned** (compulsory): `pin_contributor` already pins the contribution, not
  the flag, so nothing changes;
* **an item** (contained and reachable): one `guaranteed_contribution` line,
  `Σ 2^k·cc_k + lb(h)·¬active ≥ lb(h)`, under the reason. Added to the row, the
  bits cancel and what is left is `lb(h)·active`, the term the knapsack reads.
  This is the conversion `donor_view` does for a derived constraint and the
  energy set does for its rows (#686, #689), in the other direction;
* **anything else**: each contribution bit is weakened away, where a
  constant-height task has its flag weakened.

The detection needed nothing: it already read heights through `lb(h)`, and the
gate that declined a variable height was the only thing between it and the
certificate. Both steps are load-bearing, and the arithmetic cross-check below
catches neither, since it counts what the rule charges, not what the lines say.
Leaving the conversion out is rejected on `varh_cloutier_ex2` (Example 2 with
every height a variable over `[2, 3]`) and `varh_convert`. Leaving a non-item's
bits in is rejected on `varh_weaken_root`, the only one of 12,000 random
instances with variable heights to show it at the root (1,566 of the 12,000
were refuted there by some overload rung). The seven-task fixture is kept for
that reason. An
enumeration over a smaller one, `varh_weaken`, meets the same corruption only on
some seeds.

### Restrictions

A capacity above 4096 falls back to the elastic cap, since the bitset is
`capacity + 1` bits at every time point (scheduling capacities are nothing like
that --- Cloutier & Quimper report `C <= 122` across their benchmarks).

Propagation keeps a flat array plus the incremental bitset (their Algorithm 3
shift-or) per time point, where Cloutier & Quimper's doubly linked Profile
collapses the runs where the profile is constant, so it is `O(n^2 * horizon)` in
the worst case rather than their `O(Cn^2)`. What is missing is propagation
performance, not proof content.

### Where the sweep's time went (#1126)

#1126 asked how much of the rungs' time was the per-time arrays, before building
the Profile to shrink them. Probed with cycle counters around each part, on
twelve PSPLIB multi-mode `j10`/`j20` instances with (KAOC) on, serial and pinned:

| part | share of all cycles |
|---|---|
| allocating the arrays | 0.1% |
| resetting them for each window start | 1.2% |
| a task joining the window (height, shift-or) | 9.4% |
| **the check: what `[a, b)` supplies, summed afresh** | **39.8%** |

The arrays were not the cost. The check was: every time the window's right edge
advanced, it walked all of `[a, b)` (18.5 time points on average) to sum what
each supplies, and built and sorted a vector of per-point gains, even though
almost no window fires. The Profile would have shrunk that walk only to the
runs it crosses, 8.3 on average.

So the walk is gone instead. What the window supplies is kept as a running
total, updated by each join at the time points the joining task covers: every
time point a contained task is optional at lies inside `[a, b)`, and every other
one supplies nothing, so the total is exactly the sum the walk computed. The
check compares against it, and only a window that fires walks its time points,
to choose which to strengthen. The comparison, the strengthened set and the
certificate are the ones before, so search is identical and the proofs are
byte for byte the same (thirteen runs of each rung, ten multi-mode and three
`data_bl`, each checked by VeriPB).

Measured at 60 s with proofs off, instructions and cycles over the instances
both builds closed, where the search is identical:

| family | rung | instructions | cycles |
|---|---|---|---|
| multi-mode `j10` + `j20` (1,090) | (TTHE-OC) | 0.725x | 0.774x |
| | (KAOC) | 0.592x | 0.601x |
| `data_bl` + `data_pack` (95) | (TTHE-OC) | 0.631x | 0.680x |
| | (KAOC) | 0.588x | 0.598x |

which turns the comparison with the default rules, over the instances every arm
closed:

| family | default | + (TTHE-OC) | + (KAOC), before | + (KAOC) | closed: default, (KAOC) |
|---|---|---|---|---|---|
| multi-mode, 995 | 623 s | 810 s | 981 s | **583 s** | 1,006, **1,009** |
| `data_bl` + `data_pack`, 39 | 114 s | 109 s | 186 s | **103 s** | 39, **41** |

(seconds of cycles at the fixed 2.3 GHz). (KAOC) is now cheaper than not
running it, on both families, and closes more. (TTHE-OC) on its own still does
not pay on the multi-mode family, where it barely moves the search.

Two things in the code are there for the default rules rather than for these.
The state lives in an `ElasticSupply` that exists only when a rung is on, and
the firing block is a lambda of its own: with it inline, GCC compiled the window
loop about 1% worse with every rung off, which never reaches it. Kept out of
line, the default rules come out at 0.992x instructions on the multi-mode family
and 0.984x on the single-mode one.

What a Profile would still buy is in the joins: a join writes every time point
the task is optional at, about eight on these instances, where the Profile would
touch the runs.

## The start-checkpoint encoding, beside the time-indexed one (#780)

The OPB above is `O(n x horizon)` and is paid unconditionally, before
search, whether or not anything cites it. There is another encoding of
the same constraint that is `O(n^2)` and free of the horizon: check the
capacity only at the time points that are the *start of some task*.

```
before_{i,j} <-> s_i <= s_j
after_{i,j}  <-> s_i + l_i >= s_j + 1
active_{i,j} <-> before_{i,j} /\ after_{i,j}   [ /\ present_i ]

C^start_j :  Sum_i h_i * active_{i,j}  <=  capacity
```

It says the same thing, because the load profile is a step function
that only rises at the start of a task which could occupy the resource:
a time point over capacity is dominated by the last such start at or
before it, so checking every start checks every peak. Lengths, heights
and the capacity are all non-negative already, so a checkpoint with
nothing active is *satisfied* rather than merely vacuous.

`innards::CumulativeEncoding` selects which is written (an innards type,
for tests, since #1238), and since #943 only one
of them ships. `StartCheckpoint` writes the checkpoints *instead* of the
per-time family, and is the default --- it arrived once the recovery
did, since before that an unconverted inference would have had no
per-time row left to cite, and it is now how a converted rule is held to
having really been converted. `TimeIndexed` is the per-time family
alone; it is not shipped and is kept for one test-only job, since
`BothRecovering` --- which writes the checkpoints beside it and adds the
eager differential --- needs those rows as ground truth. `Both`, which
wrote both blocks without the differential and changed no inference and
no certificate, was retired with the flip. See "How the old encoding was
turned off", below.

### Two details that are easy to get wrong

**The diagonal.** `before_{j,j}` is a tautology and `after_{j,j}`
reduces to `l_j >= 1`, so what is left of `active_{j,j}` is that
conjunct and the presence. Both have to stay conjuncts: a bare `h_j` on
the row charges a task for a resource it never takes when its length
turns out to be zero or it turns out to be absent. Where *neither* says
anything --- a constant length, which is at least 1 for a task that can
raise the profile, and no presence --- the term genuinely is
unconditional and goes on the row as itself, with no flag minted. That
is what a nullopt from `pair_active_flag_key` means on a diagonal, and
it is a different thing from what it means off one.

**Which tasks get a checkpoint.** Sufficiency needs one at every task
that can have positive height *and* positive duration, which is exactly
`_active_tasks`. A checkpoint at an absent or zero-length task is
harmless --- its start is still *some* time point, and the capacity
holds at every time point --- it simply does not count towards
sufficiency.

### What running both arms checks, and what it cannot

Written while there were three arms beside the bare lane. There is one now:
`add_cumulative_test_with_recovery` gives a lane a `_recovering` twin under
`GCS_CUMULATIVE_ENCODING=both-recovering` in its own working directory, and a
bare lane is the shipped encoding. What follows is about the `both` arm that no
longer exists; the **trap** in it is general and still live, and the reasoning
about what a second arm can and cannot check is why the `_recovering` one was
kept.

One trap, since it cost a round of vacuous lanes here: the encoding **cannot**
be set with `set_tests_properties(... PROPERTIES ENVIRONMENT ...)` at
registration. The runtime-cap block further down `gcs/CMakeLists.txt` sets
`ENVIRONMENT` on every test in the directory, and that *replaces* the property
rather than adding to it, so anything set earlier is dropped and the twin
silently runs the arm it was meant to be twinning against. Record the lane and
`set_property(TEST ... APPEND PROPERTY ENVIRONMENT ...)` after that block,
which is what the linear and disjunctive lanes already do. Nothing caught this
except a mutation lane that must fail starting to pass. The twin's value is
*soundness*: veripb's `solx` rule propagates the logged assignment and
then requires every constraint in the database to be satisfied, so a
checkpoint row that says too much is a solution veripb refuses, on any
enumeration lane. It also checks that every new flag is UP-derivable
from a full assignment, which the same rule demands.

It cannot check *sufficiency* --- that the checkpoints imply the
per-time rows --- because nothing derives from them. (Under
`BothRecovering`, where something does, see the whole-proof lane below.) That
gap is not theoretical, and the asymmetry is sharp. Four deliberate corruptions of
the encoding, run against `cumulative_constraint`,
`cumulative_optional_constraint_enumerate`, `cumulative_overload` and
`derived_cumulative`:

| corruption | direction | caught |
|---|---|---|
| diagonal as a bare constant | row too strong | 4 of 4 |
| off-diagonal `active` without the presence conjunct | row too strong | 2 of 4 |
| `after_{i,j}` off by one, task counted one tick long | row too strong | 4 of 4 |
| `after_{i,j}` off by one, task counted one tick short | row too **weak** | **0 of 4** |

Anything that makes a checkpoint row weaker is invisible until an
inference tries to derive something from it. Sufficiency gets its first
real test when the time-table overflow contradiction moves over.

### What having both arms costs

More model is more for unit propagation to reach, so a certificate step
that was load-bearing against the per-time family alone need not be
against the two together. Three mutation lanes ---
`cumulative_published_nfnl_mutation_drop`,
`cumulative_optional_mutation_wrong_task` and
`cumulative_optional_mutation_emit_nothing` --- write corrupted proofs
that veripb rejects under `TimeIndexed` and *accepts* under `Both`. In
the published not-first / not-last case the checkpoints put back enough
for the wrapping RUP to close without the dropped contiguity row; in
the presence-falsification cases they relate the falsified task's start
to every other task's directly, which is enough to close without the
chain. Those three are registered bare rather than twinned. Every other
mutation lane still discriminates under both arms.

The general form of the hazard is worth stating plainly: while both
encodings stand, an honest certificate developed under `Both` has been
checked more weakly than one developed under `TimeIndexed`. The five
`scp_chain_cumulative*` cases were a partial hedge, since they verified
the solver's proof against *cake's* OPB, which then had no checkpoint
rows in it at all --- but that also meant they gave the new encoding no
coverage of its own, until cake learned it (see "The flip, and what it
cost").

### Recovering `C_t` from the checkpoints

The derivation below has been run against real OPBs, with **every `cap_t` row
deleted from the model**, for `n = 3` to `6` and at every time point the
encoding writes a row for. That deletion is the point: nothing in it can lean
on a row the encoding is meant to lose. `tmp/issue780-recovery/` outside the
repo holds the generator that produced those first proofs, and was the
executable spec for the C++ below.

Fix a time point `t` and let the *candidates* be the tasks with flags at `t`
(their possible-active windows differ, so this is not every task; a task with
no flag at `t` is not in `C_t` and takes no part). Write `cb_i`, `ca_i`,
`cact_i` for the per-time flags and `sb`, `sa`, `sact` for the pairwise ones.

**The argument.** Let `j` be the candidate with the largest start among those
that have started by `t`. Every candidate `i` active at `t` has `s_i <= t <=
s_j`, so `sb_{i,j}`; and `s_i + l_i >= t + 1 >= s_j + 1`, so `sa_{i,j}`; so
`sact_{i,j}`. `C^start_j` then caps exactly the load at `t`. Note `j` need not
itself be *active* at `t` --- only started --- which is what keeps the case
split over "started by `t`" rather than over the active set, and it is why the
walk below never has to know which tasks are running.

**The steps.** Reason-free, at `Top`, all of them:

| step | shape | count | cacheable on |
|---|---|---|---|
| totality `sb_{i,j} \/ sb_{j,i}` | one `pol`: the two `[f]` halves, starts cancelling, divide by 2, saturate | `m(m-1)/2` | nothing, time-free |
| transitivity | one `pol`: two `[r]` halves and one `[f]`, all three starts cancelling | `m(m-1)(m-2)` | nothing, time-free |
| `ca_{i,t} /\ cb_{j,t} -> sa_{i,j}` | one `pol`: `ca[r] + cb[r] + sa[f]`, saturate at degree 1 | `m(m-1)` | `t` |
| `e_{i,j} <-> (~cb_{i,t} \/ sb_{i,j})` | two `red` | `m(m-1)` | `t` |
| `e_{i,j} /\ sb_{j,k} -> e_{i,k}` | one `rup`, on transitivity | `m(m-1)(m-2)` | `t` |
| `N_k`, `W_{j,k}` | two `red` each | `O(m^2)` | `t` |
| the scan `A_k` | one `cases` per step | `m` | `t` |
| `W_j -> C_t` | `rup` per pair, then one `pol` on `C^start_j` | `O(m^2)` | `t` |

`W_{j,k}` says "`j` has started by `t` and is the latest to have done so among
the first `k+1` candidates"; `N_k` says none of the first `k+1` has started.
`A_k : \/_{j<=k} W_{j,k} \/ N_k` is carried up the scan one candidate at a
time. `A_0` is a `rup`, and each later step is one `cases` line over `A_k`'s
literals, each branch closing by unit propagation. (Each step used to be one
`rup` per live `W` plus one for `N`, resolved together by a single `pol`.) The
finish is then one `cases` line over `A_{m-1}`'s literals,
with the per-case clauses as its lemmas, and the target row comes out from
behind the fully reified `F_t` the cases were routed through --- the issue's
guard-relativized rendering of a case split whose target is a row rather than
a clause. (It used to resolve `A_{m-1}` against the per-case clauses by
`pol`.)

**In the solver.** `recover_cumulative_capacity_row`
(`gcs/constraints/cumulative/checkpoint_recovery.cc`) uses this derivation
as its fallback since #1254, the chain below doing most of the work. The scan is
keyed on `t` alone and reason-free at `Top`, with the order facts cached
across time points and the recovered rows cached across citers. Two things
it does that the hand-written version did not have to:

- **A lone task's case comes out unguarded.** With one candidate there is no
  pairwise term to pin, so the case's `pol` produces the target row with no
  `~W_j` on it, and the scan then has nothing to cancel against. The guard
  goes on as a literal axiom, which costs nothing where the arithmetic already
  produced it --- saturation flattens the coefficient either way.
- **The clause has to be a `pol` and not a `rup`.** The guarded row and the
  target's reverse half conflict by *arithmetic*, not by unit propagation:
  `sum ~cact_i >= 2` and `sum cact_i >= 3` over four literals each have slack,
  so nothing propagates and a `rup` stalls. Adding them is what finds it.

**Measured**, lines per time point, at every non-trivial `t`:

| `m` | 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| lines | 74 | 153 | 280 | 467 |

That is `~2m^3`, against #780's estimate of `4-5 m^2`. Half of it --- the
transitivity pool --- is time-free and shared by every point; the other half,
the `e`-lifting rups, is per point because `e` mentions `cb_{i,t}`. Emitting
only the triples the scan actually resolves against would take a constant
factor off it. Even unoptimised the cost argument holds with room to spare: at
`n = 6` over the 60 points a complete refutation cites, this is under 30k lines
against a 6.7M-line proof.

**Two things hold the solver's version to what the hand-written one showed.**
`cumulative_overload_mutation_recover_wrong` recovers a row from the
neighbouring task's checkpoint and requires veripb to reject it. That used to
take the implication check, when the finish was a weighted `pol` that happily
summed a wrong case into a wrong row. Now that the finishes are `cases` lines
stating the row they recover, the wrong case is rejected at the finish, under
either encoding. The lane runs on F2 rather than `sharp`, where unit
propagation recovers every row without the cases and a wrong one goes unread. And `cumulative_checkpoint_recovery_leak_check` cuts
the proof at the marker the recovery emits and rechecks the prefix against an
OPB with every per-time capacity row stripped out --- the only thing that says
the recovery is not quietly closing one of its rups against the very row it
claims to be deriving. Both fail loudly if the recovery stops running at all,
rather than passing vacuously.

### Recovering `C_t` from `C_{t-1}`: the chain (#1254)

The scan above is cubic per time point, and in practice it costs more than
its table suggests: on `pack001` under `--infer-cumulative`, the 60 points
the derived cuts cite took about 7,200 lines each. That was 76% of a
568,680-line proof, and 42 s of VeriPB against 0.38 s under the time-indexed
test arm. Something that cites many points, as the makespan bound cites every
point of its window, pays that per point.

**The argument.** Split on which candidate, if any, starts at **exactly**
`t`:
- **Nobody does.** Then every task active at `t` was active at `t - 1`, so
  the load at `t` is at most the load at `t - 1`, which `C_{t-1}` bounds.
- **`j` does.** Then every task active at `t` is active when `j` starts,
  so `C^start_j` bounds the load at `t`. This is the scan's case for `j`.
  "Starts at `t`" is stronger than "latest to have started by `t`", so it
  needs none of the order facts: no totality, no transitivity, no `e`, no
  champions.

What is left is quadratic in the candidates, given `C_{t-1}`.

**The steps.** Reason-free, at `Top`:

| step | shape | count |
|---|---|---|
| `starts_at_i <-> cb_{i,t} /\ ~cb_{i,t-1}` | two `red` | `m` |
| `ca_{i,t} -> ca_{i,t-1}` | one `pol`, a flag bridge | `m` |
| `~cact_{i,t} \/ cact_{i,t-1} \/ starts_at_i` | one `pol`: `cact_{i,t}[r]`, `starts_at_i[f]`, the bridge halved, `cact_{i,t-1}[f]` | `m` |
| no-start: `C_{t-1}` + the above at `h_i` + `F_t`'s reverse half | one `pol`, unsaturated | 1 |
| `~cb_{i,t} \/ cb_{j,t-1} \/ sb_{i,j}`, `~ca_{i,t} \/ ~cb_{j,t} \/ sa_{i,j}` | one `pol` each | `2m(m-1)` |
| `~starts_at_j \/ ~cact_{i,t} \/ sact_{i,j}` | one `pol`: the two above, `sact[f]`, `cact[r]`, `starts_at_j[r]` | `m(m-1)` |
| case `j`: `C^start_j` + pins + `F_t`'s reverse half | one `pol`, as the scan's | `m` |
| finish: `F_t`, by cases on which `starts_at_j` holds | one `cases` | 1 |

Some details:
- **Where `j`'s window opens at `t`.** There is no `cb_{j,t-1}`. Its declared
  lower bound says it cannot start earlier, through the order literal
  `s_j >= t`'s defining row in the first `pol`, and the boundary pin closes
  that literal in the pin. A start with no such pin, such as a view, declines
  the step, and that point goes to the scan.
- **The pins are `pol`s, not `rup`s.** That made a large difference.
  Expressed as `rup`s, the same proof checked in 3.8 s. As `pol`s it checks
  in 0.64 s. A `rup`'s unit propagation runs over a database that grows
  with every time point, where a `pol` is arithmetic over the lines it names.
  The only `rup` a chain step still writes is the no-start pin for a task
  whose window opens at `t`, which is one of `cact`'s own conjuncts and
  happens once per task.
- **The finish is a `cases` line** over the `starts_at_j`. Each case closes
  on its own clause, and with no starter the no-start line is left with the
  target alone against its degree. It used to be a weighted `pol`, each case
  at `starts_at_j`'s coefficient in the no-start line and divided by `C + 1`
  at the base of a chain, which needed a constant capacity that is not
  negative.

**Where it runs.** `recover_cumulative_capacity_row` chains up from the
nearest point below `t` that is already recovered, or at which no task can be
active (the base). It looks at most as many points below as there are
candidates, which is roughly where a run of quadratic steps costs what one
cubic scan does. Otherwise it scans.

A longer reach measured faster on Pack_d, because the scan's lines are mostly
`rup`s. With a reach of `m^2`, `pack_d/pack030` checks in 9.4 s against
14.5 s, and its 18 scans disappear. It was not taken: every extra step
recovers a row that nothing cites, and those rows in the database were enough
to let two other rules' mutation fixtures (`cumulative_nfnl_mutation_drop`,
`cumulative_ttef_mutation_drop`) close their corrupted derivations by unit
propagation. Turning the scan's own `rup`s into `pol`s would be the better
fix for the scan's cost. Every row a chain passes through is
cached. The recovering arm asks for every row in order, so everything after
the first point chains. The rules ask for what they cite, which is usually a
window's worth of consecutive points.

**Measured on `pack001`**, the issue's command
(`--infer-cumulative --deadline 20 --prove`):

| | main | the chain |
|---|---|---|
| lines | 568,680 | 155,277 |
| of which recovery | 432,684 | 88,512 |
| VeriPB | 42.3 s | **0.64 s** |

**Measured on Pack and Pack_d.** Each instance's certified bound `B` was
refuted at `B - 1` with `--infer-cumulative --prove`, with VeriPB limited to
an hour:

| collection | main | the chain |
|---|---|---|
| Pack, 55 instances | 52 verify, 36,338 s in all; 3 time out | all 55 verify, 119 s in all, at most 6 s |
| Pack_d, 50 instances | none: 39 time out, 11 proofs over 6 GB (up to 17 GB) | all 50 verify, median 51 s, at most 222 s, at most 2.15 GB |

On the 52 Pack instances both verify, the median speedup is 261x. The
slowest Pack_d check is back near August's figure from before #943, 146 s.

All 60 points chain (3 of them bases), none scans. Lines per step are
about `4m^2`, 1,600 at `m = 21`, which is mostly the three `pol`s per pair.
The rest of the proof is the presolver's own lifted-cover replay. The
time-indexed arm, which recovers nothing, still has the smallest proof
(83,982 lines).

**Tests.**
- **`cumulative_overload_mutation_chain_drop_previous`** leaves `C_{t-1}`
  out of the no-start case.
- **`cumulative_overload_mutation_chain_started_by`** guards each case on
  "started by `t`" rather than "starts at `t`".

Both are rejected. Both run under the shipped encoding, where the overload
certificate cites recovered rows and the model has no per-time row. Under
`both-recovering` the second one verifies, its weakened pins closing by unit
propagation against the very rows being recovered. That is the leak the leak
check exists for, so the recovering arm is the wrong place for it.
`recover_wrong_checkpoint` has a lane under the shipped encoding too, now
that the finishes reject it themselves.

Across the suite, the recovery takes every path: 10,565 chain steps, 896
bases, 524 scans (the inferred-cumulative, strengthening, optional,
energetic and MiniZinc lanes among them), and 205 declines for a view start.

### Citing the recovered row: the time-table overflow contradiction

`propagate_cumulative` has one accessor, `capacity_row(t)`, for the row saying
the load at `t` is within the capacity. It returns the recovered row where the
recovery is on and can speak about the constraint, and the model's own row
otherwise. The fallback is unreachable now that the recovery speaks about every
shape, but the two still live side by side: the model row is what the differential
arm checks each recovery against, and it is what a `TimeIndexed` or `Both` run
cites.

The whole time-table family goes through it: the overflow contradiction and
both bound pushes. On two tasks that must overlap and do not fit, the
refutation cites a per-time capacity row **once** under `Both` and **not at
all** under `BothRecovering` --- and the whole proof then verifies against an
OPB with every `cap_t` row deleted.

That is the `whole` mode of the leak-check lanes, and it is the first thing in
this project to check *sufficiency* rather than soundness. Everything before it
asked whether the checkpoint rows say too much, which solution checking
answers; nothing asked whether they say enough, because nothing derived
anything from them.

The mode is deliberately narrow: it refuses any model whose proof still cites a
per-time row, so a model can only go in it once every rule it fires has moved
over. Two went in with the time-table family --- the minimal two-task overflow,
and four tasks with four different durations, which fires both bound pushes and
exercises the weakening path where the candidate set changes from one time point
to the next --- and the third, three tasks whose mandatory parts are all empty so
that the overload check is what refutes them, joined them when that check moved
across (below).

**Transitivity is load-bearing**, which #780 predicted and this confirms:
dropping the transitivity pols makes the `e`-lifting rups fail, and with them
the whole scan. The cyclic tournament is real, and no amount of pairwise
reasoning gets past it.

**The differential.** The last line of the derivation is a syntactic
implication check (`ia`) of the model's own `cap_t` row against the recovered
line. It is what catches a recovery that derived the *wrong* row rather than an
invalid one: citing `C^start_{j+1}` where the case wanted `C^start_j` still
produces a valid line, and the implication check is what rejects it. Both that
corruption and a recovered row claimed one tighter than `cap_t` are caught
there; only dropping transitivity fails earlier, as an invalid rup.

### Citing the recovered row: the overload check's window

The overload check's `(OC)`/`(TTOC)` certificate opens by summing a capacity row
at *every time point of the window* before the contained tasks' energy cancels
against it. Moving it over is the same one-line change as the time-table
family's --- it reads `capacity_row(t)` instead of `capacity_lines` --- but it is
the first citer that wants a row at more than one point, and so the first place
the recovery is asked for many rows at once.

Two things make that cheaper than the per-point cost suggests. The rows are
keyed on `t` alone and cached for the constraint, so overlapping windows share
them: three firings on `cumulative_overload_enum_f1_twin` over `[2,7)`, `[1,6)`
and `[1,5)` are fourteen row citations across six distinct time points, and only
the first citation of each point pays anything. And the rows live at
`ProofLevel::Top`, so backtracking does not lose them and a window re-derived at
another node pays nothing either.

The cancellation is unaffected by which of the two produced the row, because a
recovered row is the *same inequality* as the model's: the encoding writes
`Sum_i h_i * cact_{i,t} <= capacity` over the tasks with a flag at `t`, and the
recovery's target is built over exactly that candidate set, from exactly those
flags. Where the model writes no row at all --- no task can be active at `t` ---
the recovery returns nullopt on the same condition, so the two agree on the
empty case too.

`checkpoint_recovery_overload.scp` is `whole` from here, and a fourth case,
`checkpoint_recovery_ttoc.scp`, goes in beside it for the other arm. That one is
built so that `(OC)` alone cannot refute it: capacity 3 over `[0,4)`, contained
tasks carrying `6 + 6 = 12` against a supply of `12`, and a task the window does
not contain whose mandatory part `[3,4)` at height 2 is what tips it to `14 >
12`. So it fires `(TTOC)` and nothing weaker, and it passes `whole` --- the
profile-strengthened certificate, too, stands with every `cap_t` row deleted.

All four registered cases are now `whole`, which says something narrower than it
looks: the *default* rule set --- time-tabling, the overload check, and its
`(TTOC)` strengthening --- is fully converted, and a default-rules model's whole
refutation now stands with every `cap_t` row deleted. It does not say the
time-indexed block can go.

The three overload mutation lanes (`energy`, `capacity`, `window`) are twinned
onto the recovering arm at the same time, having been checked one at a time to
still fail there. `capacity` is the one that matters for this step: it omits a
row from the window supply, which is now a *recovered* row rather than a model
one, so without the twin the recovering arm would have no negative test over the
path this moved.

### How the old encoding was turned off

This section is history now --- the per-time block is written by nothing the
solver ships --- but the mechanism is the reusable part, and the failure modes it
had are the reason to read it before building anything like it again.

The `whole` mode above reconstructs the end state: solve with both blocks in the
model, then delete the `cap_t` rows from the finished OPB and re-check. It ran out
of road as soon as the default rule set was converted, because its vehicle is an
`.scp` model through `glasgow_scp_solver`, which builds a plain `Cumulative` ---
and every citer that remained was behind a `CumulativeRules` field that is off by
default. No `.scp` model can fire those rules, so none could be registered to mark
them outstanding.

`CumulativeEncoding::StartCheckpoint` replaced it by doing the obvious thing
instead: **never emit the per-time block at all**. A rule that still read
`capacity_lines` found nothing there, its pol lost the supply it was counting on,
and veripb rejected. Nobody had to enumerate where the old rows were read from ---
the arm asked the question everywhere at once, which is the check a careful reader
would do by hand over every access to the old constraint IDs, done mechanically
and without the reader having to be exhaustive.

Better than strip-and-recheck on every axis that mattered: the end state itself
rather than a reconstruction, no post-processing and no `.scp` vehicle so it
reached every C++ test lane and therefore every rule including the off-by-default
ones, and it failed loudly --- those lanes verify inline, so the harness throws
`UnexpectedException{"veripb verification failed"}` the moment a pol comes up short
of supply, with the offending proof line named.

Run against the bare cumulative lanes it reported the remaining work exactly. It
began at 11 genuine failures; `cumulative_kaoc` came off when the availability
lines moved, and `cumulative_edge_finding`, `cumulative_ttef`,
`cumulative_energetic{,_random}` and `cumulative_nfnl` came off together when
edge-finding's window rows did. `cumulative_published_nfnl` and its random twin
followed, and `derived_cumulative` with the presolver lanes that reach it went
last.

**Converting every rule was only half of it.** When the arm was built,
`capacity_row` still fell back to the model row for a Cumulative the recovery
could not speak about --- a variable length, height or capacity, or an optional
task --- and **149 of the 440 proofs** the cumulative test binaries write carried
`cap_` rows because of it, concentrated in `cumulative_overload_test` (83 of 115)
and `cumulative_optional_test` (18 of 35). Every one of those shapes was then
brought in, and the count went **149 -> 121 -> 95 -> 10 -> 0**. See "Every shape,
and what each one took" below.

Two things about the fallback, both of which mattered more than they looked:

- **It was the arm's one way to go quietly vacuous.** A lane all of whose fixtures
  fell back would pass while checking nothing new. So the four leak-check models
  are registered a second time in `no-block` mode, which asserts that the OPB
  contains *no* `cap_` row and does contain `scap_` ones. That assertion outlived
  the arm: it is now the tripwire on the shipped encoder, since an encoder that
  started writing both blocks again would otherwise leave every lane passing.
- **It was itself a per-constraint encoding choice**, which is what the one-encoding
  rule forbids. It is gone: `prepare()` rejects the shapes the recovery cannot
  speak about --- no active task returns false, a view-valued height throws --- and
  `install()` only reaches `define_proof_model` when `prepare()` returned true, so
  the fallback was unreachable before it was deleted.
  `cumulative_shape_supports_checkpoint_recovery` remains the one statement of
  where the recovery can speak, shared with the recovery's own guard so the two
  cannot drift, and the encoder now throws rather than falling back if it is ever
  handed a shape that fails it.

### Citing the recovered row: the elastic and knapsack availability lines

`(TTHE-OC)` and `(KAOC)` cap what a window supplies one time point at a time,
which is why their certificate sums a *line per time point* rather than one bulk
supply term. Each of those lines is built from the capacity row at `t`, with
every compulsory contribution pinned off it and every term that is not a
contained task's optional one weakened away, and then --- where the conflict
needs it --- put through the subset-sum strengthening.

So unlike the overload check, which sums rows straight into one pol, this uses
the row as the *base of a per-point sub-derivation*. That turns out not to
matter: a recovered row is the same inequality as the model's, over the same
candidates at `t` and the same activity flags, so the pins land on the same terms
and the weakenings remove the same ones. The change is the same one-line swap.

Two things about the loop are worth writing down, because both are easy to get
wrong in the direction of "tidier but different".

**The row lookup is also the "does the encoding say anything about `t`" test**,
and it has to stay above the horizontally elastic branch even though that branch
does not use the row. Moving it below --- which is tempting, since under the
recovery *asking is what derives the row*, and a point that takes the elastic
branch has then paid for a row it never cites --- would let a time point with no
row take that branch, where today it is skipped outright. That changes what
`pol_supply` accumulates. The cost of leaving it where it is is bounded: rows are
cached per time point for the whole constraint. It was not worth changing
behaviour on a branch no fixture currently reaches.

**`pol_supply` is cross-checked against what the detection computed**, and
throws a `ProofError` if they disagree. That is the backstop that makes the
paragraph above a matter of tidiness rather than of soundness --- but it is a
backstop, not a reason to lean on it.

All nine `cumulative_kaoc_mutation_*` lanes still discriminate under the
start-checkpoint arm and are registered there. `capacity` is the one that earns
it: it omits a row from a per-time availability line, which on that arm is a
recovered row, so it is the negative test over exactly the path this moved.

**A coverage gap this turned up, which predated it.** `(TTHE-OC)` --- the
elastic cap with *no* time point strengthened --- was never fired by any lane in
the suite, under any encoding: sweeping every cumulative test binary for the
rule label found `oc`, `ttoc` and `kaoc` and never `ttheoc`. The certificate
code is shared, and the non-strengthened per-point branch is exercised whenever a
`kaoc` firing leaves some points unstrengthened, so this was a gap in *detection*
coverage rather than in the certificate's. `cumulative_kaoc_test`'s
`elastic_edges` (#550) now fires it at the root, where (TTOC) does not: two
edge points reachable by one unit-height task each supply one unit rather than
two.

### Citing the recovered row: edge-finding's window rows

The smallest change of the lot, and the one that bought the most. Edge-finding's
certificate opens exactly as the overload check's does --- a capacity row summed
at every time point of the window, against which the contained tasks' guarded
energy cancels --- so it is the same one-line swap, and it moved five lanes at
once: `cumulative_edge_finding`, `cumulative_ttef`, `cumulative_energetic` and
its random twin, and `cumulative_nfnl`. The last of those is not an accident:
our not-first / not-last is certified by edge-finding's certificate unchanged,
so converting one converted both. (The *published* detection is not, and is
still outstanding --- it has its own citer.)

Worth recording, because the handoff for this step said otherwise:
`window_energy::WindowRows` has nothing to do with it. That structure's
`std::function<Integer -> ProofLine>` hands back a *task's activity* rows, for a
caller minting its own, and Disjunctive is its only user. Edge-finding's capacity
supply is a plain loop over `capacity_lines` like every other citer, and wants
the same treatment as the rest.

**Four mutation lanes stopped discriminating**, checked one at a time:
`cumulative_ttef_mutation_{pin,mirror_pin}`,
`cumulative_nfnl_mutation_roomy_drop` and
`cumulative_energetic_mutation_mirror_drop_energetic`. All four drop a single row
or pin, and with the per-time block gone the checkpoint rows relate the starts
directly --- enough for the wrapping RUP to close without what was dropped, so
veripb accepts the corrupted proof. They were kept while there was a second
encoding for them to say something about, and **deleted with the flip**, along
with three more of the same kind; see "The flip, and what it cost". The forward
`drop_energetic` lane, which is the one #755 cares about, does still discriminate
and survives.

That is the same hazard the `Both` arm has, arriving now in a place worth
noticing: the arm that best checks *sufficiency* is also the arm that most
weakens the mutation lanes, because both effects come from having more in the
database for unit propagation to reach. Neither arm dominates the other, which is
why every lane is registered on the arms it still discriminates under, one at a
time, on evidence.

### Citing the recovered row: published not-first / not-last

The last of the propagator's citers, and the only one that scales the row: its
`capacity_at` helper adds the capacity line at `t` with a coefficient, and
converts the contained set's and the pushed task's variable-height contributions
back into activity so that contiguity has something to cancel against. Scaling
a recovered row is the same as scaling the model's, so again the swap is one
line. `cumulative_published_nfnl` and its random twin come off the bar, and all
eight of its fixtures run checkpoint-only.

Five of its six mutation lanes still discriminate on the arm and are registered
there, `drop_pin` --- the one aimed at what #746 added --- among them.
`cumulative_published_nfnl_mutation_drop` does not, which is not news: it was
already off the `Both` arm for exactly this reason, since dropping a contiguity
row is something the checkpoint rows put back.

### The one place the arm does not fail loudly

Worth knowing before relying on it, and it took a confusing failure to notice.

`inferred_cumulative_presolver` under the start-checkpoint arm does not fail
veripb --- its proof verifies. It fails its own assertion, with *"posted 0 cuts
with a coefficient above one, not the one the fixture is about"*. The cause is
`derived_cumulative.cc`, which looks its donors' per-time rows up by label; under
this arm a donor wrote none, so the derivation **declines**. Declining is a
supported outcome there and not rare --- "a cut spanning several donors reaches
time points one of them wrote no row for" --- so the constraint is simply not
installed, and propagation quietly weakens.

So for step 9's citers the arm's blunt-and-total property does not hold: the leak
is soft. What notices is a lane asserting what got posted, and a lane without
such an assertion would pass while silently losing propagation strength. Two
consequences. First, `derived_cumulative`, `inferred_cumulative_presolver` and
`cumulative_strengthening_presolver` passing must not be read as evidence until
step 9 moves that lookup onto the recovery like every other citer. Second, this
is a good argument for those lanes keeping assertions about what they infer, and
not only about whether the proof checks.

### Citing the recovered row: derived Cumulatives, and how a constraint asks another

The last citer, and the only one outside `cumulative.cc`. A derived Cumulative
adds nothing to the OPB; it establishes its own per-time rows inside the proof,
from its donors', by a recipe. It found those donors' rows by *label* --- and
under the start-checkpoint encoding a donor has none, so the recipe declined and
the whole derived constraint was never installed.

**Why this one needed a mechanism and the others did not.** Every citer so far
was inside the donor's own propagator, where `capacity_row(t)` closes over the
constraint's `CumulativeInputs` and recovery cache. A derived Cumulative is set
up by a presolver, which reaches its donors as `ConstraintID`s and a
`CumulativeDonorView`, and has no route to either. So the donor has to be able
to *publish* the ability to derive a row, and the consumer to ask for one by
constraint identity.

`NamesAndIDsTracker::publish_derived_line_family` /
`find_or_derive_line_in_family` are that: a constraint registers a deriver for an
integer-indexed family of lines, a consumer asks for member `t`, and the tracker
memoises. Cumulative publishes one from an install initialiser --- the earliest
point with a logger, and before presolvers run (#658) --- over a copy of its
inputs sharing the same `CheckpointRecoveryCache`, so a row derived through the
family and one derived by the propagator are the same row, paid for once.
`derived_cumulative.cc` tries the label first, since where it exists it costs
nothing and a derivation is `O(n^3)` lines.

**What kind of state this is, since it was worth getting right.** Not
"constraint data preserved across `clone()`", which is for posted arguments;
not backtrackable state either. It is the constraint's own mutable,
non-backtrackable, **per-install** state, made reachable from outside the
propagator by constraint identity. Per-install is load-bearing rather than
incidental: everything in it is a position in *one particular proof file*, so
hanging it off the `Cumulative` object and carrying it across `clone()` --- the
first design tried here --- would have promoted it to per-*Problem*, and under
parallel search two threads would then share one memo and cite one proof's line
numbers in another's. Install runs once per `create_propagators`, so per-install
is per-solve is per-proof, and both parallel search and an LNS restart with a
fresh proof get fresh state by construction.

The publication carries one invariant nothing checks: **whatever the deriver
emits must live at `ProofLevel::Top`.** The memo hands the same line number out
for the rest of the proof, and a line emitted lower is deleted on backtracking,
after which the memo is a dangling reference.

**A known wart, recorded rather than fixed.** This is the third variation on "a
per-solve, constraint-keyed memo of proof lines" in the tracker, beside
`publish_derived_line` and `boundary_pin_line`, and each arrived for one caller.
The tracker is meant to provide general facilities rather than a drawer of
specific ones. #780's step 10 wants a fourth --- the same thing for *flags*
rather than lines --- and the deliberate decision is to let that one arrive
before generalising, on the grounds that three examples are what tells you what
the fourth needs.

**What it costs, which is the real trade.** A derived Cumulative resolves a row
for every time point in its window up front, so that it can decline cleanly
rather than install a propagator whose inferences it cannot justify. Each
recovery is `~2m^3` lines against the per-time block's `O(n)` rows per point, so
on a wide horizon the derivations can cost more lines than the block they
replace. Two things bound it: the donor's cache is shared with its own
propagation, so points it cites anyway are paid once, and the window is the
derived constraint's rather than the donor's horizon. A third used to: a donor
with a variable height or an optional task did not qualify for the recovery,
kept its block and was found by label as before. That escape is gone now the
recovery speaks about every shape, so a derived Cumulative pays the derivation
wherever its donors do. (Derived Cumulatives take constant heights only in any
case, so what changed for them in practice is optional and variable-length
donors.) Making the resolution lazy would avoid paying for points never cited,
but would cost the clean decline, which is deliberate.

### What it costs in lines

The checkpoint block is `6n(n-1) + n` lines --- six per ordered pair
(three flags at two reification halves each) and one row per task ---
and is flat in the horizon. Measured through `fzn-glasgow --prove`:

| | time-indexed | with checkpoints | delta |
|---|---|---|---|
| `n = 6`, `H = 50` | 2,086 lines | 2,272 | +186 |
| `n = 6`, `H = 800` | 33,314 lines | 33,500 | +186 |
| `n = 3`, `S = 9`, `D = 100` | 2,079 lines / 261 KB | 2,118 | +39 |
| `n = 3`, `S = 9`, `D = 10000` | 190,179 lines / **25 MB** | 190,218 | +39 |

The last row is the case for the whole exercise: 25 MB of per-time
block, emitted unconditionally, next to 39 lines that say the same
thing.

One correction to how that reads, from the long-task measurements below: the
25 MB is *not* the per-time capacity rows. It is the per-`(i, t)` flag family,
which those 39 lines do not replace and which `StartCheckpoint` does not touch.
The capacity rows are about 9% of such a file. The exercise is still the right
one; the line it deletes is not the line that makes the file big.

### Every shape, and what each one took

The recovery was written for constant lengths, heights and capacity and no
optional tasks, and the other four shapes were listed as "known extensions,
none of them done". Doing them moved the fallback fraction from 149 of 440
proofs to none. What they actually cost is worth recording, because the
ordering of easy and hard was not the one the list implied.

**Optional tasks, and variable lengths: the same one change, on the diagonal.**
The scheduling argument never needed a task to be mandatory or its length
fixed. `cact_{i,t}` carries the presence conjunct and so does `sact_{i,j}`, so
"every candidate active at `t` has `sb` and `sa`, hence `sact`" holds as
written, and the pins that say so stay RUP because the presence is the same atom
on both sides. `sa_{i,j}` already reified on `s_i + l_i` directly when the
length varied.

What differs is the **diagonal**. With a constant length and no presence the
encoder mints no `sact_{j,j}` --- before is a tautology, after reduces to
`length >= 1` --- and folds `j`'s height into the checkpoint row's right hand
side, which is why the recovery puts it back with a literal axiom rather than
cancelling it. Give `j` a presence or a variable length and the flag exists,
the height is on the row like everyone else's, and it has to be cancelled like
everyone else's. So: pin the diagonal where the flag is there, axiomatise it
where it is not. That one change is both shapes.

*A pol that looked necessary is not.* The obvious next move is a diagonal
counterpart to the `ca /\ cb -> sa` pol, with `sact_{j,j}` standing in for the
`sa_{j,j}` the encoder never mints, on the grounds that getting `l_j >= 1` out
of `s_j <= t` and `s_j + l_j >= t+1` is arithmetic and a rup asked to do
arithmetic stalls. Written and measured, it changes nothing: the pin closes on
its own, because unlike the off-diagonal fact this one is about a *single*
task's variables, so `l_j <= 0` pushes `s_j` past `t` and propagation has its
contradiction. The off-diagonal pol really is load-bearing --- deleting it fails
five lanes --- which is what makes the difference between them a fact rather
than a guess.

**A variable height: the one that needed an argument.** A constant height is a
coefficient on an activity flag, and the pin cancels it off the checkpoint row
and leaves the same coefficient on `~cact` --- which *is* the load term the
target's reverse half then cancels against, so the conversion and the arithmetic
are one act. A variable height is a coefficient on neither flag: the checkpoint
row carries the pair's bit-linearised contribution `scc_{i,j,k}` and the target
carries the per-time one `cc_{i,t,k}`. The conversion is between two bit sums,
`~cact` stops being the load, and it becomes a guard residue --- and a residue
left on a case clause is a literal the scan cannot resolve away, which comes out
as a recovered row weaker than the one asked for. That is how the first attempt
failed, and the differential arm said so precisely.

So the swap needs

    Sum_k 2^k cc_{i,t,k}  <=  Sum_k 2^k scc_{i,j,k}

with **no** `cact` guard, and that holds either side of `cact` for two different
reasons: active at `t`, and both sides are `h_i`; not active, and the left is
zero while the right is a sum of non-negative terms. Two reasons is a case
split, and a case split whose target is a row rather than a clause gets
relativized on a flag of its own --- the same technique, and the same reason for
it, as the target row itself. The active case is the per-time `cle` row and the
pair's `scge` row with `h_i` cancelling between them, the pair row's guard
discharged by the pin; the inactive case is the `czero` row plus literal axioms
for the right hand side; resolving the two leaves the goal holding under `w`
alone, and it comes out from behind its flag exactly as the target does. The
flagless diagonal is the same shape with `h_j` itself on the right and the
height's non-negativity for the inactive case.

**A variable capacity: nearly free, and this document said otherwise.** An
earlier note here held that `degree = total - capacity` was "the degree the
derivation saturates at" and that the guard coefficients were computed against
it, so a capacity carried as a bit sum would have no single constant degree.
Neither half is true. `degree` was only ever the test for the trivial case, and
the capacity needs no handling of its own, because it **cancels between the
checkpoint row and the target's own reverse half** exactly as the load does ---
one carrying `+capacity`, the other `-capacity`. All it took was carrying the
row in the encoder's own two forms, and giving up the trivial-case shortcut,
which asks "does the most the candidates can take fit in what the resource
supplies" and has no single number to ask that of. Skipping the shortcut costs a
longer derivation on a row that happens to be slack, and nothing else.

The wrong note is worth keeping in mind rather than just deleting: the argument
was about *scheduling* and never mentioned the capacity's constancy, and
guessing that PB arithmetic would be the obstacle --- without following the
constant through the code to see what it actually reached --- produced a
confident note pointing at the wrong thing.

**How each was checked.** Not by the suite going green, which it did after every
one of them, but by breaking the new step and counting what noticed:

| change | sabotage | lanes that failed |
|---|---|---|
| optional tasks | diagonal falls back to the axiom always | 3, all `_recovering` |
| variable lengths | the same, with lengths now in | 14, `_recovering` and `_startcheckpoint` |
| variable heights | cite the pair `zero` row, not the per-time one | 7 |
| variable capacity | off-by-one in the variable form of the row | 5 |

The `_recovering` arm is what catches these. A recovery that is *invalid* fails
where it is emitted; one that is valid but derives the *wrong row* emits a
perfectly good line, and only the implication check against the row the model
still carries beside it notices. The optional-task sabotage is the sharpest
illustration: the `_startcheckpoint` lanes stayed green right through it.

### What `StartCheckpoint` saves, and why it is the encoding that ships

That table is the cost of *adding* the checkpoint block. The question the
default flip asks is a different one --- what does `StartCheckpoint` save,
against `TimeIndexed`, on the same model.

> **All of the model measurements below were taken while the per-`(i, t)` flags
> were still OPB rows, and step 10 has since moved them into the proof. They are
> kept because the reasoning is what led to step 10 and the failure mode is worth
> recognising --- but for what the encoding costs *now*, skip to "After step 10:
> no crossover left". The proof measurements still stand.**

**Read the next three subsections together, and note which regime each is in.**
The first two sweep instances whose tasks are short, and find no saving until
the horizon reaches about `6n^2`. That is a real result about that family, and
it is *not* the family this encoding exists for --- which is a handful of tasks
of very long duration, exactly the instances nobody could write an OPB for, and
so exactly the instances no test or example covered. The third measures that
regime, and the answer there differs in direction and, far more importantly, in
what it implicates.

#### Short tasks: no saving until `H ~= 6n^2` (superseded)

Measured, the answer in this family is **nothing, until the horizon reaches
about `6n^2`**.

Swept with `examples/cumulative --variant`, one generated instance per row,
counting OPB lines:

| | `H = n` | `H = 2n` | `H = 4n` | `H = 8n` |
|---|---|---|---|---|
| `n = 5` | 268 / 384 (1.43x) | 423 / 534 (1.26x) | 733 / 834 (1.14x) | 1,353 / 1,434 (1.06x) |
| `n = 10` | 809 / 1,345 (1.66x) | 1,419 / 1,945 (1.37x) | 2,639 / 3,145 (1.19x) | 5,079 / 5,545 (1.09x) |
| `n = 20` | 2,803 / 5,079 (1.81x) | 5,223 / 7,479 (1.43x) | 10,063 / 12,279 (1.22x) | 19,743 / 21,879 (1.11x) |
| `n = 40` | 10,415 / 19,771 (1.90x) | 20,055 / 29,371 (1.46x) | 39,335 / 48,571 (1.23x) | 77,895 / 86,971 (1.12x) |

(time-indexed / start-checkpoint, and the ratio.) Every entry is above one,
and the ratio falls towards one as the horizon grows rather than crossing it.
Pushing the horizon far past anything a real instance would carry finds the
crossing exactly where the arithmetic says it is:

| | `H` | time-indexed | start-checkpoint | delta | `6n^2` |
|---|---|---|---|---|---|
| `n = 10` | 400 | 24,599 | 24,745 | +146 | 600 |
| `n = 10` | 600 | 36,799 | 36,745 | **-54** | 600 |
| `n = 20` | 2,400 | 290,783 | 290,679 | **-104** | 2,400 |

**The reason is that the arm does not remove the `O(n x horizon)` part.**
Decomposing one model by row kind (`n = 20`, `H = 40`) says it plainly:

| | time-indexed | start-checkpoint |
|---|---|---|
| `cb` / `ca` / `cact` rows (per `(i, t)`) | 3,396 / 3,396 / 1,742 | 3,396 / 3,396 / 1,698 |
| `cap_<t>` rows | 44 | **0** |
| `sb` / `sa` / `sact` rows (per `(i, j)`) | 0 | 1,520 / 1,520 / 780 |
| `scap_<j>` rows | 0 | 20 |

The per-`(i, t)` flag family is untouched, and it is where essentially all of
the `O(n x horizon)` lines live: three fully reified flags per task and time
point, at two reification halves each, is `6nH` rows against the block's `H`
capacity rows. `StartCheckpoint` drops those `H` rows and adds `6n(n-1) + n`,
so

    lines(StartCheckpoint) - lines(TimeIndexed)  ~=  6n^2 - H

which is why the delta above is flat in `H` at a fixed `n`, and why the
crossing sits at `H ~= 6n^2` --- for `n = 40`, a horizon of about 9,600. No
scheduling instance looks like that: `H` is normally a small multiple of `n`,
which is the left-hand column of the first table, where the arm is *worst*.

So **flipping the default would have made every model in this family larger**, by
up to 1.9x at `H = n`. The obstacle was never anything about the capacity rows
--- those were converted --- it was the per-`(i, t)` flags still being model
objects, which step 10 then fixed. Minting them lazily, under the
same keys and labels, is the step that removes the `6nH` term and makes the
encoding horizon-free in fact rather than only in its capacity rows.

Every instance in that sweep has task lengths drawn from `1 .. 4`, which is the
bias to hold on to: short tasks are what was solvable under the time-indexed
encoding, and so the only thing anything in this repository measured, and they
are not what #780 was opened for. `--max-length` and `--max-start` exist on
`examples/cumulative` so that the other family can be reached at all.

#### The proof, in that same family

The OPB is the smaller half of the question, and the answer on the other half
is worse. The encoding is proof-only --- at every point in the sweep below the
two arms report *identical* recursions, failures and propagations, as they
must --- so the whole difference in proof size is proof-logging cost:

| | `H = n` | `H = 2n` | `H = 4n` |
|---|---|---|---|
| `n = 5` | 3,827 / 5,275 (1.38x) | 6,947 / 9,109 (1.31x) | 7,627 / 9,789 (1.28x) |
| `n = 10` | 14,335 / 29,280 (2.04x) | 15,749 / 35,853 (2.28x) | 17,989 / 38,093 (2.12x) |
| `n = 20` | 3,265 / 206,019 (**63x**) | 367,991 / 683,552 (1.86x) | 377,151 / 692,712 (1.84x) |

(time-indexed / start-checkpoint `.pbp` lines.) This is the `~2m^3` per time
point from the table above, showing up at the scale of a whole solve for the
first time. The cache is per *install* --- one `CheckpointRecoveryCache` made
in `install_propagators` and shared by every citer for the rest of the solve
--- so a point is recovered once, not once per firing, and this is already the
amortised figure. What it amortises over is the number of *distinct time
points cited*, which grows with `H`, so the recovery bill grows about as
`H * n^3` while the model saving grows as `H - 6n^2`.

The `n = 20`, `H = n` cell is the shape of the problem in one instance rather
than a freak. That instance is infeasible and refuted at the root in a single
propagation: time-indexed cites one model capacity row and writes 3,265 lines;
start-checkpoint has to *derive* that row first, and writes 206,019. Nothing is
wrong there --- it is `2m^3` at `m = 20`, plus the time-free transitivity pool,
for a proof that needed one row. It is a reminder that the recovery's cost is
paid per cited point regardless of how much proof the search itself generates,
so the ratio is worst exactly where the solver does best.

The doc's original cost argument --- "at `n = 6` over the 60 points a complete
refutation cites, this is under 30k lines against a 6.7M-line proof" --- holds
at `n = 6` and does not survive `n = 10`. `2m^3` is not negligible against a
real proof once `m` is into double figures.

#### The same thing on real instances

Both tables above are generated instances from `examples/cumulative`, so the
conclusion is worth a second opinion from a model nobody wrote for this
measurement. `GCS_CUMULATIVE_ENCODING` applies to any binary, so `examples/rcpsp`
needs no changes:

| `--size` / `--seed` / `--horizon` | OPB | `.pbp` |
|---|---|---|
| 8 / 0 / auto | 1,026 -> 1,597 (1.56x) | 2,044 -> 6,383 (3.12x) |
| 10 / 0 / auto | 1,462 -> 2,304 (1.58x) | 1,610 -> 5,020 (3.12x) |
| 12 / 3 / auto | 932 -> 1,528 (1.64x) | 3,549 -> 9,951 (2.80x) |
| 14 / 0 / auto | 2,660 -> 4,113 (1.55x) | 226,985 -> 282,243 (1.24x) |
| 10 / 0 / 60 | 5,862 -> 6,624 (1.13x) | 6,322 -> 18,709 (2.96x) |
| 10 / 0 / 120 | 12,462 -> 13,104 (1.05x) | 12,622 -> 25,009 (1.98x) |

Worse than the generated instances on both counts, and for a reason the
generated ones cannot show: an RCPSP has *one Cumulative per resource*, so the
`6n^2` is paid per constraint while the horizon they would each save is shared.
Several small Cumulatives over a long horizon is the case the checkpoint
encoding handles least well, and it is also the common one. Even at `H = 12n`
the model is still 1.05x larger and the proof twice the size.

#### Long tasks: the regime this encoding exists for

The instances above are short-tasked because those are the ones that were
solvable under the time-indexed encoding, which is a selection every measurement
in this repository inherited. #780 was opened for the opposite case: a few tasks
of very long duration, where the per-time block is linear in the duration and
nobody could write the OPB at all, let alone compare anything.

`--max-length` draws the lengths from a wider range and `--max-start` keeps the
start domain small, which is what separates "expensive to encode" from
"expensive to solve": a task of duration `D` has a possible-active window of
about `D` however few start times it can take, so the per-time block is linear
in `D` while the search stays trivial. Three tasks, nine possible starts,
`--seed 7`:

| `D` | time-indexed | start-checkpoint | ratio |
|---|---|---|---|
| 100 | 1,027 | 980 | 0.954 |
| 1,000 | 8,725 | 7,976 | 0.914 |
| 10,000 | 85,663 (8.3 MB) | 77,894 (7.8 MB) | 0.909 |
| 100,000 | 854,945 (86 MB) | 776,984 (81 MB) | 0.909 |
| 1,000,000 | 8,547,916 (**881 MB**) | 7,768,028 (**831 MB**) | 0.909 |

**So the encoding is directionally right here and the sweep above does not
generalise to it** --- `H` is enormous against `6n^2 = 54`, and start-checkpoint
wins. And it wins by 9%. An 881 MB file becomes an 831 MB file. Whatever made
the first unwritable makes the second unwritable.

The row-kind decomposition says why, at `D = 10,000`:

| | time-indexed | start-checkpoint |
|---|---|---|
| `cb` / `ca` / `cact`, per `(i, t)` | 51,892 / 51,892 / 33,754 | 51,892 / 51,892 / 25,946 |
| `cap_<t>` | 7,808 | **0** |
| the entire checkpoint block (`sb`, `sa`, `sact`, `scap_`) | 0 | **66** |

Counting *defining lines* rather than mentions: of the 77,894 lines
`StartCheckpoint` writes, **77,838 are per-`(i, t)` flag definitions and 56 are
everything else** --- the whole checkpoint block, the makespan bounds, the lot.
The flags are **99.9% of the file**.

That is the number to carry. The per-time capacity rows that `StartCheckpoint`
removes are the 9%; the per-`(i, t)` flags it leaves behind are the 99.9%. In
general the saving is

    (H - 6n^2) / (6nH + H)  ~=  1/(6n)   for large H

so it is bounded by about `1/(6n)` however long the tasks get, and it *shrinks*
as tasks are added. The horizon-freedom the encoding was designed for is real
and is entirely in the 56 lines; none of it has been collected yet, because the
`6nH` term was never in the capacity rows.

**What step 10 is worth, then, is not a marginal flip.** Minting the per-`(i, t)`
flags lazily takes the 77,838 out of the model and leaves them to be created in
the proof only for the `(i, t)` pairs something actually reasons about --- a
number bounded by search effort rather than by the horizon. Projected on the
table above, the 831 MB OPB becomes a few kilobytes. That is the whole of #780's
motivating case, and it is one step away.

(The proof, in this regime, is not the constraint: at `D = 10,000` these solves
write 42 lines under `TimeIndexed` and 115 under `StartCheckpoint`. The `~2m^3`
recovery cost is paid per *cited* time point, and an easy instance cites almost
none. The 2x proof ratios in the short-task family come from search-heavy
instances, and neither figure generalises to the other regime.)

### Step 10: the flags move into the proof

`define_proof_model` names the per-`(i, t)` flags and stops; the install
initialiser emits their two reification halves as `red` steps and registers the
lines, and citers reach them through `reification_half`, which hides which kind
of definition it got (`ProofLine` is already the variant of a line number and a
label, so nothing at a call site changes type). What each flag *says* is stated
once, in three functions both paths call --- a drifting second copy would make a
flag mean one thing to the encoder and another to everything citing it.

Same instances as the long-task table above:

| `D` | time-indexed | start-checkpoint |
|---|---|---|
| 1,000 | 8,725 lines (832K) | **56 lines** (8.0K) |
| 10,000 | 85,663 lines (8.3M) | **56 lines** (8.0K) |
| 100,000 | 854,945 lines (86M) | **56 lines** (12K) |
| 1,000,000 | 8,547,916 lines (**881 MB**) | **56 lines** (12K) |

Fifty-six lines, flat in the duration. The OPB is horizon-free in fact now, and
not only in its capacity rows.

**What it does not yet do is remove the cost --- only move it.** The definitions
go out eagerly, one per `(i, t)` over each task's window, so at `D = 100,000` the
proof goes from 42 lines to 777,043 (86 MB): the same 86 MB, moved out of a file
that has to be held and parsed whole and into one that is streamed and checked
incrementally. Better, and not the point.

The point is emitting a definition only for the `(i, t)` pairs something
actually reasons about, which is bounded by search effort rather than by the
horizon. Two things stand in the way, in this order:

1. **The bridge-lemma loop**, in the same install initialiser. It emits
   `end >= t+1 -> after` per `(i, t)` and cites every `after` flag, so it forces
   every one of them into existence however lazy everything else becomes.
2. ~~A variable height's contribution rows~~ --- **done**, see below.

Misses are loud rather than silent, which is worth knowing before doing (1): a
flag whose definition never went out is a free variable, so a `pol` citing a
half finds no such line and a `rup` over it stalls. Neither can pass quietly.

**The names went the same way later (#1111).** Once the definitions were on
demand, what was left per `(i, t)` was the *name*: an index, two map entries and
an entry in the variables map, for three flags per task per time point and a
bit's worth more for a variable height. At a horizon of `2^20` that was 36
seconds of proofs-on model building and a 710 MB `.varmap`, against 0.04
seconds with proofs off and a 20 KB proof. Now `define_proof_model` publishes
the family instead (`NamesAndIDsTracker::publish_flag_family`, a predicate
saying which keys this constraint would have named), and `find_proof_flag` names
a key in it on first lookup, under the same name. So every citer, whether the
propagator, a derived constraint or a presolver, finds the flag exactly as
before. The same horizon now takes 0.06 seconds and an 11 KB `.varmap`.

Two things came with it. A task's flags are read through `cumulative_flag`,
which falls back to the lookup where the inputs hold no vector (the
time-indexed arms and derived constraints still do), and
`window_energy::Task` takes accessors rather than whole rows. The lemma then
names and defines only the time points it telescopes over, where it used to
define a task's whole window first, and proofs got a few hundred lines shorter.
And each install caches what it has looked up (`CumulativeFlagCache`), because
building a name to find a flag cost 2% to 9% of a proofs-on RCPSP solve.
Cached, proofs-on is 0.85x `main`'s instructions over six j30 and data_bl
instances, with the search identical, and `cumulative_wide_horizon_test` fails
on `main` with 900,009 names where it now sees 9.

Derived constraints are still eager: `install_derived_cumulative` looks up
every donor flag over each task's window, which now names them, and it derives
every per-time capacity row too, a much larger cost.

#### A variable height, once the flags are out of the model

The three rows per `(i, t)` and three per pair that linearise `contrib = h *
active` are what forced the gate above: they are OPB rows *half-reified on the
activity flag*, so that flag had to be a model object for them to exist. Out of
the model they are not needed at all, because bit by bit the product **is** a
conjunction:

| | |
|---|---|
| `cc_{i,t,k}` | `<-> cact_{i,t} /\ bit_k(h_i)` --- in the proof |
| `scc_{i,j,k}` | `<-> sact_{i,j} /\ bit_k(h_i)` --- in the model |

If the task is active its contribution is its height, so bit for bit; if it is
not, every bit is zero. Each is then a two-way reification of a fresh flag over
literals that already exist --- the same primitive the activity flag uses --- at
two rows per bit where the linearisation took three per pair.

**That deletes the case split.** The swap the recovery does for a variable
height needs `Sum cc <= Sum scc` with no `cact` guard on it, and under the
three-row form that took a case split relativized on its own flag, because
`cle`'s guard left a residue the scan could not resolve away. Over conjunctions
it is one `rup` per bit,

    ~w \/ ~cc_{i,t,k} \/ scc_{i,j,k}

which closes by unit propagation alone: `cc` gives `cact` and the height bit,
the pin turns `cact` into `sact` under `w`, and `sact` with that same bit is
`scc`. Summed at `2^k` those come to `Sum scc - Sum cc + S.~w >= 0` --- guarded
by `w` and nothing else, which is exactly where a constant height's pin leaves
`~cact`. On a flagless diagonal there is no pair bit and `~cc_{j,t,k} \/
bit_k(h_j)` does the same job, unguarded.

`cge` is still what the energy rules and `donor_view` ask for, so it is derived
from those definitions rather than asserted: `~cact \/ ~bit_b(h) \/ cc_b` per
bit, summed at `2^b`, is that row with `S` as its guard coefficient.
`NamesAndIDsTracker::constraint_row` is the row-side counterpart of
`reification_half` --- "how do I cite this", label or derived line alike.

**No proof in the cumulative binaries carries per-`(i, t)` flags in its OPB any
more**: 0 of 266, where gating variable heights out left 82. The long-task table
above holds with variable heights included.

The one shape left out is a height whose *bits* cannot be cited --- a view,
which has no bits of its own, or a declared lower bound below zero, which puts a
sign bit in and shifts every weight. That keeps the three-row form and makes the
recovery decline; `prepare()` decides it once for the whole constraint, a
mixture not being available.

#### After step 10: no crossover left

With the per-`(i, t)` flags out of the model the whole picture changes, and the
two subsections above are superseded on the model side. Re-taken on the same
instances, OPB lines, time-indexed against start-checkpoint:

| | `H = n` | `H = 2n` | `H = 4n` | `H = 8n` |
|---|---|---|---|---|
| `n = 5` | 268 / 150 (0.56) | 423 / 150 (0.35) | 733 / 150 (0.20) | 1,353 / 150 (0.11) |
| `n = 10` | 809 / 595 (0.74) | 1,419 / 595 (0.42) | 2,639 / 595 (0.23) | 5,079 / 595 (0.12) |
| `n = 20` | 2,803 / 2,385 (0.85) | 5,223 / 2,385 (0.46) | 10,063 / 2,385 (0.24) | 19,743 / 2,385 (0.12) |
| `n = 40` | 10,415 / 9,565 (0.92) | 20,055 / 9,565 (0.48) | 39,335 / 9,565 (0.24) | 77,895 / 9,565 (0.12) |

**Smaller at every point, and the start-checkpoint column is constant in `H`**,
which is what an `O(n^2)` encoding is supposed to look like and what it never
looked like while the flags were still model objects. The `6n^2 - H` arithmetic
above was correct about the encoding as it then stood, and it was measuring a
term that belonged to neither encoding's capacity rows.

On the long-task instances both halves are now flat:

| `D` | time-indexed opb / pbp | start-checkpoint opb / pbp |
|---|---|---|
| 1,000 | 8,725 / 42 | 56 / 133 |
| 10,000 | 85,663 / 42 | 56 / 133 |
| 100,000 | 854,945 / 42 | 56 / 133 |
| 1,000,000 | 8,547,916 (881 MB) / 42 | **56 / 133** |

**What has not changed is the proof on search-heavy instances.** Where rules
fire at nearly every time point the ratio is what it was --- 1.36 at `n = 5`,
2.36 at `n = 10`, 1.87 at `n = 20` --- because those proofs are dominated by
the recovery's `~2m^3` per cited point and never were dominated by flag
definitions. That is the one cost the encoding still carries, and the one open
question for the flip.

### The flip, and what it cost (2026-09-12)

`StartCheckpoint` is now the only OPB encoding Cumulative ships. The decision
that settled it was not a ratio: **there must be exactly one encoding per
constraint**, because two would mean `cake_pb_cp` had to reproduce our
per-constraint choice exactly, and a disagreement between the two models shows up
as a rejected proof rather than as an error. With one encoding mandatory, the
question stops being "when should each be used" and becomes "which one survives",
and the two directions are not close.

**Dropping `TimeIndexed` costs a bounded factor on one family.** Over 125
instances from four collections, comparing each encoding's own block:

| collection | instances | OPB bytes sc/ti |
|---|---|---|
| multi-mode j10 | 40 | 0.226x |
| multi-mode j20 | 20 | 0.231x |
| `data_ksd15_d` | 25 | 0.055x |
| `data_bl` | 40 | **1.233x** |

`data_bl` is the only one that pays, at 1.233x in aggregate and 1.668x on its
worst instance --- and 3 of its 40 instances still prefer the new block. The job
shops and `data_la_x`, measured separately, are 0.028x and 0.062x.

**Dropping `StartCheckpoint` instead forfeits what the encoding is for**: at a
duration of 10^6 the time-indexed block is 8,547,916 lines / 881 MB against 56
lines / 12 KB, and linear in the duration. That model is not merely large.

**Rows is the wrong thing to count, and this is the trap worth recording.**
Start-checkpoint's rows are longer --- 7.91 terms each against the time-indexed
block's 4.85 on `data_bl` --- so the row-count crossover and the byte-count
crossover are different points, and between them the smaller model in rows is the
bigger file. A row-count criterion picks the larger model on 31 of those 125
instances. **A term count picks wrong once**, on an instance whose byte ratio is
0.9955, because bytes per term is 20.3 to 24.3 across both encodings and all four
collections. If a per-constraint rule is ever wanted again, count terms.

**The regime where start-checkpoint should lose badly may not be reachable.**
`6n(n-1) + n` against `6 x SUM_i w_i + H` says the ratio grows like `n/H`, so many
tasks over a short horizon is the worst case. A grid at `n` = 14-40 against
`H` = 6-12 shows ratios climbing to 6.4x --- and **every one of those instances is
refuted at the root, 0 solutions, at any capacity up to 500**;
`examples/cumulative` cannot produce a feasible one there. So there is no measured
feasible case where start-checkpoint loses by more than `data_bl`'s 1.668x, and
the grid figures above 2x describe models nobody can post. A plausible reason,
offered as reasoning and not measurement: a feasible Cumulative needs `H` at
least the total work over the capacity, which puts `H` above `n` unless the
resource is so wide that Cumulative barely constrains anything.

**What it cost in the tree.** 121 ctest lanes, because most of them existed only
to run a second encoding: the `_checkpoint` arm (59), the `_startcheckpoint` arm
(55, which a bare lane now is), and seven mutation lanes. The seven are the
interesting loss --- each drops a row or a pin that the checkpoint rows put back
by relating the starts directly, so veripb accepts the corruption and the lane
asserts nothing. Read honestly that is each of those certificate steps saying it
is no longer load-bearing, unit propagation over the richer model closing what
the step used to supply. **Whether the certificates should therefore drop those
steps is an open question and is not answered anywhere yet.**

`BothRecovering` survives as the one test-only arm, and with it the time-indexed
emitter. It is the only thing that catches a recovery which is *valid but derives
the wrong row*: such a recovery emits a line veripb accepts, and only the
implication check against the model's own row rejects it. The optional-task
sabotage at step 12 left every start-checkpoint lane green and was caught here.

**cake derives it (2026-09-19).** `cake_pb_cp` replaced its time-indexed
`cumulative` encoder with a start-checkpoint one (CakePB-dev `a402078`), under our
names: `sb` / `sa` / `sact` / `scc` for the flags and `scap_<i>` for the rows. The
`scp_chain_cumulative*` cases, pinned to `TimeIndexed` from the flip until then,
check the shipped encoding against cake's again, and a sixth
(`cumulative_mixed_sat`) covers a variable capacity, a negative start and both
kinds of inactive task, which none of the five reached. Renaming any of those flags
or rows is now a cross-tool break, and `TimeIndexed`'s names (`cb` / `ca` /
`cact` / `cc`, `cap_<t>`) are internal to this tree.

It was checked beyond the six lanes when cake landed, by a one-off randomised
differential over small instances mixing constant and variable lengths, heights
and capacity, negative starts, and zero-length and zero-height tasks: each had to
pass the full chain, verify a solution count equal to a brute-force count of the
semantics, and give a Cumulative block matching cake's label for label, with larger
instances checked on the rows alone. Nothing failed that was cake's. Two
differences remain, neither specific to this encoding:

- **A reification half the domains already imply gets a 0 coefficient on its flag
  from cake and a 1 from us.** Both rows are tautologies, and `reification_shape`
  clamps the same way for every reified row we write; cake's `less_equal_iff`
  writes a 0 there too.
- **cake writes `@c[id][cap_ge0]` and `@c[id][h_<i>_ge0]` when the capacity or a
  height may be negative, which we do not.** We
  reject a negative capacity or height when the constraint is posted instead, so
  over every model we accept they are tautologies.

Since CakeML `930601d6` (#1417) cake also encodes `cumulative_optional`, as we do:
the same block with `[p_i = 1]` a further conjunct of each `sact` flag. The
`cumulative_optional_*` chain cases cover it.

**The one cost the encoding still carries** is the recovery's `~2m^3` lines per
cited time point, which shows as 1.36x at `n = 5`, 2.36 at `n = 10` and 1.87 at
`n = 20` on search-heavy short-task instances and not at all on long ones, the
bill being per *cited* point and an easy instance citing almost none. Emitting
only the transitivity triples the scan resolves against would take a constant
factor off it; the `m^3` is structural.

`examples/cumulative --variant` is how to re-take any of this. `--tasks` and
`--horizon` move `n` and `H`; `--max-length` and `--max-start` reach the long-task
family and keep it solvable while doing so. The search is identical across arms,
so any difference is the encoding's.

## Open follow-ups
- **Cloutier & Quimper's Profile.** The doubly linked list over time points,
  which collapses the runs where the profile is constant and takes the sweep
  from `O(n^2 * horizon)` to `O(Cn^2)`. Propagation performance only; the
  certificate is unchanged. Since #1126's running total, what it would shrink
  is the joins alone, not the check (see "Where the sweep's time went"), and
  #1126 was closed without it.
- **Guarded pins for the profile term.** TTEF's pins are reason-backed and
  re-derived per firing, at 2.93 lines' worth per firing and 15,037x repetition.
  A one-time-point `derive_guarded_window_energy` row is keyed by `(task, time)`
  alone, so it would cache the way the contained rows do --- and the same row
  would amortise `(TTOC)`'s pins, which the merged overload check also
  re-derives every firing.
- **The energetic form's cache key.** `energetic_edge_finding` is certified now
  (#755) and needs no pins, since every task's contribution is a guarded
  window-energy row. What is still unresolved is the cache key: a contained
  task's guards come from the window, a non-contained one's from its current
  bounds, so the latter repeat far less. Weakening the guards deliberately, to
  buy reuse at the price of a looser bound, is the experiment.
- **Edge-finding's scan (#742).** The rule is certified and its inferences cost
  nothing measurable, but the window x task sweep that finds them is O(n^3).
  The constant factors are taken (see [the scan](#the-scan-and-what-it-costs-742)),
  leaving about 1.2x at identical search; better than that needs Vilim's
  Theta-Lambda tree, made to report the set it used. Whether the rule should
  now be on by default is a separate question. Propagation performance, not
  proof logging.
- **Guarded contribution rows.** A variable-height task's conversion is
  reason-backed and re-derived per firing, one line per time point of the
  window — the same shape as TTEF's pins above, and amenable to the same
  answer. At the height's *declared* lower bound the line is a model fact
  (`cge` plus the boundary pin) and could live at `ProofLevel::Top` and be
  cached; taking the live bound instead is what makes it reason-backed, for the
  same reason the length does. Whether the declared bound is worth having is a
  measurement nobody has made.
- ~~**The elastic family over variable heights.**~~ Done (#550): the
  availability line converts each item's contribution bits back to
  `lb(h)·active` and weakens away everyone else's. See "Variable heights" in
  the overload ladder's section.
- **Conditional bounds for optional tasks.** An undecided task's start
  bounds are never pruned, because there is no conditional-bounds store
  and an unconditional prune would be unsound if the task turns out
  absent. The propagation that is being left on the table is real:
  "if present, `j` cannot start before `b`" is derivable by exactly the
  chain above, stopped early.
The current scaffolding (`_before_flags`, `_after_flags`,
`_active_flags`, `_contrib_flags`, `_end`, `_capacity_lines`) is
enough for time-table-strength reasoning over variable `d`/`r`/`b` and not
much more. Variable durations and variable heights both chain-verify
against `cake_pb_cp`; the only remaining divergence is the start/size bit
*variable* encoding (#358), which is orthogonal.

<!-- vim: set tw=72 spell spelllang=en : -->
