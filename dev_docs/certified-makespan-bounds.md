# Certified makespan lower bounds from a `Cumulative`'s energy

A `Cumulative` of capacity `C` over tasks with lengths `d_i` and heights `h_i`
says the schedule cannot be short. The tasks need `Σ_i d_i h_i` units of a
resource supplying `C` per time step, so no schedule can finish before their
ratio. That is Sidorov's `L`, the number
[`InferredCumulative`](inferred-cumulative.md) and
[`InferredDisjunctive`](inferred-disjunctive.md) report as
`largest_capacity_bound`, and for a lifted cut it can beat anything the donor's
own row gives.

Reporting it and proving it are different things. What a proof contained before
this was the derived constraint's per-time rows and whatever its propagator
happened to say at the nodes the search reached; the ratio argument appeared
nowhere. `gcs/constraints/innards/makespan_energy.hh` makes it, and the
constraint infers the bound at the root, so a `.pbp` now contains the number as
well as the run that used it.

## The argument

Let `M` be the makespan and suppose `M ≤ μ`. Then:

- each counted task has a start range: its own bounds, with the upper bound
  tightened to `μ − b` where the model has a link row `M − start ≥ b` for it
  (`start_bounds_within`);
- [the window-energy lemma](cumulative-proof-logging.md) gives each task the
  least overlap that range forces with `[lo, μ)`, where `lo` is the earliest
  time any of the derived constraint's tasks can be running. A task the range
  keeps wholly inside the window gets `Σ_{t ∈ [lo, μ)} active_{i,t} ≥ d_i`;
  one that could still start late gets only what it must run inside the
  window, possibly nothing;
- summing those weighted by `h_i`, against the constraint's capacity rows summed
  over the same window, cancels every activity term and leaves a line with
  nothing but negative coefficients against a positive right-hand side — a
  contradiction exactly when the guaranteed energies exceed
  `C · |rows in the window|`;
- the wrapping RUP concludes `M ≥ μ + 1`.

Every task being confined to `[lo, μ)` is the special case where each counted
task's start range ends by `μ − d_i`, through its link or its own domain. So a
missing link costs a task its deadline's confinement, not its place in the sum:
an unlinked task still counts whatever overlap its own start bounds force, and
the bound may or may not weaken. With no linked task at all the energies do not
depend on `M`, so a refuted `μ` refutes the root itself, and on a feasible model
nothing is certified.

`makespan_energy_bound` wants the largest refuted `μ` between what the model
already implies (`lb(M)`, and `lb(s) + b` over the linked tasks) and the smaller
of `ub(M)` and the end of the last task window. A refuted `μ` has a supply below
the tasks' whole energy `Σ h_i d_i`, and supply never falls as `μ` grows, so a
binary search finds the last `μ` that could be refuted. From there it walks
down, summing every counted task's energy at each, and returns the first `μ`
refuted. That is `O(n)` per candidate walked, with proofs on or off, and an
unused end to the horizon adds only to the binary search. Until #1267 it walked
every candidate up to `ub(M)`. `derive_makespan_bound`
emits the argument for the bound found, per counted task in turn: for a linked
task its own domain does not already confine, one confinement `pol` (next
section); then the task's window-energy lemma, under the negated conclusion,
skipping a task the lemma gives nothing. Then one `pol` sums the capacity rows
and `h_i ×` each energy line. The constraint then infers `M ≥ μ + 1` with that
as its `JustifyExplicitly`, from an initialiser, so it fires once at the root.

### Two places the bound is not `L`

**It can be larger.** `L` divides by `μ`, assuming the tasks may start at time
zero. The derivation divides by the number of time points it has a capacity row
for, which starts at the earliest time any task can be running — so a set of
tasks that precedences keep away from the origin gets a better bound, and every
time point before that window is a unit of supply the resource never had to
provide.

**It can be smaller,** or absent. The bound speaks only about tasks with a
constant length and a start that is a plain variable. The window-energy lemma
itself has counted a variable length at the duration it guarantees since #689
(see `prepare_cumulative_overload_check`), but this argument builds its rows
once at the root off a length that has to be a number, so a variable-duration
task takes part in everything else the derived constraint does and stays out of
the makespan argument (`install_derived_cumulative`). A height is always a
number by then: a donor's variable height reaches the derived constraint as the
demand it guarantees, `lb(h)`, and only that much of it is counted. A task the
bound cannot speak about carries none of the energy `L` counted. And a window
narrow enough to exclude a task's whole duration gets only the part that fits —
which is why the search only takes bounds above what the model already implies
rather than above the makespan variable's declared lower bound. That
distinction is not cosmetic: initialisers run before anything has propagated,
so the makespan's own lower bound is still its declared one at that point, and
without it the search settles for a window too narrow to hold every task.
Sound, and a weaker number than the constraint deserves.

## The deadline is a `pol`, not a RUP

The step that makes this an argument about the makespan rather than about the
tasks' own domains is `start_i ≤ μ - b`. It follows from the model's
`makespan - start_i ≥ b` (usually `b = d_i`) and the negated conclusion
`M ≤ μ`, and it is **not** reverse unit propagation: a checker will not carry a
bound from one variable's bits to another's across a linear row, whatever the
two order literals say. That is the same wall
[`VeriPB` RUP limits](../dev_docs/README.md) put in front of every
cross-variable linear inference, and the answer is the same — a cutting planes
step.

Adding the model's row to the two order literals' own definitions cancels both
variables' bits exactly:

```
    bits(s) + K₁·¬[s ≥ v]                      ≥ v        (definition of [s ≥ v])
    bits(M) - bits(s)                          ≥ b        (the model's row)
   -bits(M) + K₂·[M ≥ μ+1]                     ≥ -μ       (definition of [M ≥ μ+1])
   -------------------------------------------------------
             K₁·¬[s ≥ v] + K₂·[M ≥ μ+1]        ≥ v + b - μ
```

and with `v = μ - b + 1` the right-hand side is exactly one, so saturating lands
on the clause `¬[s ≥ v] ∨ [M ≥ μ+1]`. The lemma's own RUPs then resolve against
it one order literal at a time, which they can, because that reasoning stays
inside a single variable's bits.

So a makespan is not a kind of variable — it is a variable a model has put rows
around. `find_makespan_links`
([`gcs/presolvers/innards/makespan_links.hh`](../gcs/presolvers/innards/makespan_links.hh))
goes looking for them rather than taking them on trust, so naming a variable
that is not a makespan gives a weaker bound instead of a rejected proof. It
matches the linear family's two-term unconditional rows over plain variables,
which is what a scheduling model's makespan rows are and what MiniZinc's
`int_lin_le` flattens them to. A comparison spelling (`start + length ≤
makespan`, or the `start ≤ makespan - length` the FlatZinc reader recovers from a
two-term `int_lin_le`) says the same thing over an offset view, whose bits would
not cancel against the plain variable's directly. It is matched too: the
derivation cites such a row in deview mode, substituting each view's bits
through its link axiom before the cancellation. A negated view bounds the wrong
side, and is not matched.

## Testing it

`derived_cumulative_test.cc` has the mechanism: three tasks of length two on a
unary resource, which must run one after another, so no schedule finishes before
six — and the model's rows say only that the makespan is at least two. Over
`[0, 5)` the tasks need six units and the resource supplies five, a margin of
exactly one, which is what makes the mutations below bite.

Three of them, all refused by VeriPB:

- **`ClaimHigherBound`**, the signature test: claim one more than the energy
  supports. A derivation with slack in it verifies whatever it concludes, and
  only a refused `+1` says the honest number is the one the arithmetic reaches.

  Two shapes, because neither works everywhere. Where a wider window would have
  another capacity row in it, the argument moves to that window and comes up
  exactly one unit of supply short. Where it would not — the honest window
  already reaching the last row — widening changes nothing, so instead the
  honest window keeps its honest contradiction and only the *conclusion* moves:
  the `pol` then contradicts under `[M ≤ bound-1]` while the wrapping RUP
  asserts under `[M ≤ bound]`, which is one order literal short of firing.
- **`OmitCapacityRow`**: count the window one row short. The omitted row's
  activity terms then have nothing to cancel against and survive with a
  *positive* sign, so the line reached is `Σ_i h_i a_{i,t} ≥ k` rather than a
  contradiction.
- **`ForgetTheDeadline`**: derive the tasks' window energy without the negated
  conclusion in its context, so the end-of-window literals are claimed without
  the deadline that gives them.

A fourth was tried and dropped, and the reason is worth keeping: **deriving a
task's energy over a window *narrower* than the rows cover is not catchable.**
Its leftovers survive negatively, so the line stays contradictory and VeriPB
rightly accepts a derivation that is merely longer than it needed to be. Only
corruptions that make the sum come up *short* can be refused.

### When the `+1` is a test at all

Two conditions, and both bite on real instances.

**The horizon has to be at least the bound.** Below it the honest derivation is
a refutation rather than an inference, and every claim follows from a
contradiction.

**The instance has to be feasible at the bound** — which is to say the bound has
to be the optimum. Anywhere else, "the makespan is at least one more" is *true*,
and a checker that finds a way to agree has found nothing wrong: the run is
refuting an infeasible instance either way, and the derivation's sound half
(the `pol` still says the tasks cannot be active outside their windows) is
enough to let unit propagation get there. That is not a defect in the mutation,
it is what a mutation means — a corruption you cannot distinguish from the truth
is not a corruption.

So the discipline lives in two places. The margin-of-one fixture above is where
it is *made* to bite, and the artefact below runs it per instance and requires a
refusal only on the instances the bound closes.

## The RCPSP artefact

`examples/rcpsp --dzn` reads the MiniZinc `.dzn` flavour the Pack and Pack_d
collections use; `--infer-disjunctive` and `--infer-cumulative` run the two
stages, and `--infer-makespan-bound` (on by default) has them derive their
bounds rather than only report them. `--mutate-makespan-bound` claims one more,
for the discipline above.

The certificate for a bound `B` is the decision variant at `B - 1`: the
derivation refutes it at the root, so the proof is the bound's certificate and
nothing else. Before that, the same question with the bound switched off, which
must *not* close at the root — or something else in the model is doing the work
and the instance says nothing about the bound.

A bound at or below the critical path is reported and skipped: `--deadline`
never takes the horizon below the critical path, so the question those runs
would ask is not the one they look like.

See `~/claude/tmp/rcpsp-bounds-672/` for the sweep, which runs every instance in
both collections through all three stages, verifies each honest proof, records
each `+1`, and checks every bound against a makespan somebody has actually
achieved.

Rerun on 2026-08-11 against `main` at `83b31a5e` (issue #708), and again the
same day with the visited-cover rule removed (issue #726), both with VeriPB
3.0.2. The numbers below are the second run's.

**The proof sizes and checking times in this section were measured before
#943**, which made start-checkpoint the only encoding `Cumulative` writes, and
they have not been re-measured since. Every row a derived cut cites from a
posted `Cumulative` donor is now recovered from that donor's checkpoint block in
the proof (a `Disjunctive2D` projection donor's come from its comparator network
instead). At first that made these certificates much larger and much slower to
check: on `pack001`, #943 alone took VeriPB from 0.79 s to 28.4 s (#1254). The
recovery chain (#1290) brought them back down, though only the
`--infer-cumulative` stage has been re-measured, and not as the sweep below
was run: refuting each instance's certified bound at `B - 1` now verifies in
119 s in all over Pack's 55 instances, and in at most 222 s on Pack_d's 50. See
"Recovering `C_t` from `C_{t-1}`: the chain (#1254)" in
[`cumulative-proof-logging.md`](cumulative-proof-logging.md).

Over both collections in all three stages — 330 runs, no failures — **106 of the
110 instances get a certified bound**, 105 of them beating the critical path, and
**43 are closed**: the bound equals the best makespan anybody found, so no search
is needed at all. Every bound verifies, refuses its own `+1`, and sits at or
below a schedule that exists.

Against the #708 run, which is the same code but for that rule: nine more
instances closed, and **none is now short of Sidorov's `L`** where nine were.
The one instance that moved the wrong way is `pack_d/pack045`, whose certified
bound went from 2042 to nothing. It is not a certification regression so much as
a different cut being posted: its `L` is 2216 either way, its critical path is
2712, so the bound was dominated and unusable before and is absent now. The
rows on which the derivation does not reach the `L` its cuts carry are otherwise
*the same twelve* in both runs.

This is the first run in which Pack_d's two lifted stages were executed at all;
before, that collection had only its capacity-one stage, and five of the largest
apparent shortfalls against Sidorov's `L` were that gap rather than an inference
one.

The comparison baseline is his **CP 2026** artefact — `scheduling.csv` for
best-known makespans and `scheduling-cuts.csv` for `L`, out of Zenodo
`10.5281/zenodo.18663551`. He has a corrigendum in preparation with corrected
figures of his own, so any side-by-side against a *later* set of his numbers is a
separate exercise and should say which of his runs it used.

The paper's §5.1 claims "no less than twelve", and the two numbers are **not
measuring the same thing**, so do not put them side by side without saying so.
His twelve counts instances whose *unrounded* elastic lower bound improves on
the previously known lower bound; his own closure test, run over the same
artefact, gives twenty, and taking the ceiling of the bound — which is the
integral quantity a solver could actually use — gives thirty-six. Ours counts
instances whose certified bound *equals the best known makespan*. Forty-three
against thirty-six is the comparison closest to like-for-like; see
`~/claude/tmp/sidorov-548/RESUME.md` for the reproduction of all four numbers.

The largest bound is 3614. The median `.pbp` is 77 MB and the largest 4.7 GB
(`pack_d/pack025`, both stages), which `veripb` checks in 146 s — the slowest
check in the sweep. The whole 275-proof set verifies in 3877 s of checker time,
but that figure was measured at lower parallelism than the #708 run's 4058 s
(three and six jobs against sixteen, because the larger proofs made sixteen
concurrent checks exhaust memory), so the two are **not** comparable and neither
is evidence about checking speed. Proof size is, and it barely moved: 135 GB
across all 330 rows against 138 GB.

**No instance falls short of Sidorov's `L`**, where nine did before #726 and
twenty-three before multi-resource lifting and Pack_d's lifted stages. Fourteen
now exceed it. The nine were not an inference gap in the lifting at all: they
were the visited-cover rule discarding covers that lift to strictly stronger
cuts, and every one recovered when it went.

Twelve rows still certify less than the `L` their own cuts carry, and they are
the same twelve as before: `pack/pack003` and `pack_d/pack003` and `pack_d/pack055`
on the disjunctive stage, `pack_d/pack002` reaching 212 of 230, and
`pack_d/pack033`, `035`, `045` and `053` certifying nothing of a four-figure `L`
on the lifted stages. That is where the next certification work is, and it is a
different question from the one #726 answered.

The rerun also settles two questions that were open defaults:

- **The lifting-call budget never binds on Pack or Pack_d.**
  `_max_lifting_calls` defaults to 20000; over the runs that solve any lifting
  subproblem at all, the most any instance uses is **3361**, and the ninetieth
  percentile is 3111. (Before #726 removed the visited-cover rule those were
  1159 and 877; lifting every cover costs about five times the subproblems, and
  still does not approach the budget.) So the budgeted direction of issue #703 —
  spending the budget on covers Sidorov's early stop would have abandoned —
  costs nothing on these collections, because the budget is not what stops us.
  It is not true of every collection: measured on 2026-10-04, 25 of the la_x
  instances, all with between 300 and 675 tasks, exhaust the 20,000 calls, and
  on PSPLib the lifting programmes' own state budget binds and changes the cuts
  posted on 47 of the 477 J90 instances and 55 of the 562 J120 instances that
  finished in #1255's 14-way re-sweep (its table, from an earlier sweep,
  has 566 J120 finished).
- **Two-member cliques are not worth posting here.** With
  `with_minimum_clique_size(2)`, over Pack in both disjunctive-bearing stages and
  Pack_d in the capacity-one stage (165 runs), the posted set changes on nine of
  them — one clique becomes five, three or four members become eleven or twelve —
  and **the certified bound changes on none**. Exactly one `L` improves, and it
  is `pack_d/pack003`, from 7 to 210 against a critical path of 406, so even the
  improved value says nothing the model does not already imply. Issue #707's
  default of three stands, measured rather than assumed. Not run, and so not
  claimed: the arm over Pack_d's `both` stage.

Hinting the replay's RUPs (#681) is visible directly: over the 143 Pack rows
present in both the old and new sweeps, at the same parallelism, checker time
falls from **772 s to 94 s — 8.2x** — and the slowest single check falls from
45 s to 2.4 s, inside the six-to-fourteen range that change predicted. Proof
*size* went the other way, 3.5 GB to 5.0 GB over the same rows, which is
multi-resource lifting posting more inference rather than the replay costing
anything.

Note the makespan rows have to be there to be cited: `--variant=global` puts the
whole temporal network into one `DifferenceConstraints` propagator, so there is
no per-task row to sum and the bound falls back to whatever the tasks' own
domains give, which on a feasible model is nothing.
