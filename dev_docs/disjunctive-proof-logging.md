# Proof logging for `Disjunctive`

This document explains how the `Disjunctive` propagator's proofs are
backed by VeriPB. The propagator runs time-table consistency
specialised to `h_i = 1`, `capacity = 1`
(see [`cumulative-proof-logging.md`](cumulative-proof-logging.md) for
the general time-table proof machinery) plus **detectable
precedences**, and behind flags an **overload check** (#730, #737–#741),
**edge-finding** (#751), **not-first / not-last** (#752) and the
**set-based form of detectable precedences** (#754).

**The declarative OPB encoding is the same whatever the rules say**, and
it is purely pairwise: no per-(task, time) rows, no proof-only variables,
no prefix emitted before search. What differs between the rules is the
*justification*, and that splits in two.

The pairwise rules — every `h = 1`, `c = 1` time-table inference, and
detectable precedences — do not use a time index at all: each is a
statement about one **pair** of tasks, justified directly against the
encoding's own reified rows. That is what #495 measured and what the
rewrite bought (a previous design bridged to cumulative-style
time-indexed flags at `O(n × horizon)` cost *in the model*, before
search, whether or not anything used them).

The energetic rules cannot be pairwise — a *set* of tasks blocks an
interval — so they re-encode time **inside the proof**, per firing: an
activity flag per (task, time) minted by `red` over order literals the
encoding already has, and the pairwise separation rows folded into a
per-time at-most-one. The distinction that matters is not
"time-indexed or not" but **where the time index lives**: in the model
and paid for unconditionally, or in the proof and paid for only by the
firings that want it. The OPB is genuinely untouched, which is the
interesting part.

For the constraint itself — semantics, propagator, the strict / non-strict
flag — read `gcs/constraints/disjunctive/disjunctive.{hh,cc}`.

## Where these rules can actually be measured

Every one of the energetic rules is off by default and justified by a
measurement, and until #633's job-shop reader landed there was nowhere
to take one from a real instance. **No RCPSP collection in circulation
has a capacity-one resource at all**: the smallest capacity across
`data_bl`, `data_pack`, `data_pack_d` and `data_ksd15_d` is three, the
MiniZinc Challenge `rcpsp*` instances run 5 to 22, and `la_x` is the
Lawrence job-shop set with its capacities deliberately *raised* to two
or three. So `--unary disjunctive` posts no `Disjunctive` whatever on
any of them, and neither `--dzn` nor `--file` can express the machine
the generator makes — `Instance::machine_tasks` is only ever filled in
by `generate()`. Every disjunctive figure quoted in this document was
therefore taken on **generated** instances.

`examples/rcpsp --jss` reads a job shop in the standard OR-Library
layout, which is that family: all unary machines, and what the unary
scheduling literature reports on. No modelling is involved — a machine
*is* a renewable resource of capacity one, an operation demands one unit
of the machine it runs on and none of any other, and a job is a chain of
precedences — so the reader is the whole of the support and the model
file has no job-shop case in it. `--unary disjunctive` then posts one
`Disjunctive` per machine, and the default `--unary cumulative` posts
the capacity-one `Cumulative` saying the same thing, which is the
control arm.

`examples/rcpsp --fjs` reads a *flexible* job shop (the normalised
layout of the SchedulingLab/fjsp-instances collection: Brandimarte,
Hurink, Barnes and others) as a multi-mode instance whose modes are the
machines an operation may run on. With `--modes optional --unary
disjunctive` that is one *optional* `Disjunctive` per machine, an
operation's task on a machine present exactly when that machine is
chosen (`EqualsIff` on the mode variable), which is the instance family
for the presence rules; `--modes optional` without `--unary disjunctive`
gives the capacity-one optional `Cumulative` instead. `--modes optional`
works on the PSPLIB multi-mode sets too.

Two cautions for anyone taking numbers from it. The two globals do
**not** search alike at their defaults — `Cumulative` has the overload
check on and `Disjunctive` does not, while `Disjunctive` has detectable
precedences and `Cumulative` has no such rule — so a
`Disjunctive`-against-`Cumulative` row has to say which rules were on.
And the greedy horizon is loose on a job shop (about 1.6× the optimum on
`la01`), which inflates every start variable's domain and so every
proof; `--horizon` overrides it where a tighter one is known.

## The declarative OPB encoding

`define_proof_model` emits exactly one shape: for every unordered pair
of participating tasks `(i, j)`,

```
before_{i,j}  <->  s_i + l_i <= s_j     (i finishes at-or-before j starts)
before_{j,i}  <->  s_j + l_j <= s_i
before_{i,j}  v   before_{j,i}          (one of them must finish first)
```

That's the whole OPB contribution, and it is also all the proof
scaffolding there is. It directly mirrors the constraint's spec: "for
every pair, one task finishes before the other starts". A human
reading the OPB recognises the disjunctive constraint without knowing
how Glasgow's propagator works, and the encoding matches `cake_pb_cp`
(flags `x[id][i_j][bf]`, halves `[r]`/`[f]`, clauses
`@c[id][i_jsepal1]`), so the proofs chain-verify.

For a constant duration the flag's inequality folds to
`s_i − s_j ≤ −l_i`; for a variable duration the `l_i` term stays on
the left-hand side. Non-strict mode adds a reified `l_i ≤ 0` escape
flag (`x[id][i][zw]`) per variable-duration task to the separation
clause — a zero-length task does not constrain. Optional tasks add
their presence literals to the same clause, and nothing else (see
below).

## The pairwise justification vocabulary

Every justification is built from one pol shape over a before flag's
`[r]` half (`flag → s_a + l_a ≤ s_b`, i.e. in normalised form
`M·¬flag + s_b − s_a − l_a ≥ 0`): add one **bound-literal definition
row** per integer operand, and the integer terms cancel exactly,
leaving a clause over the flag's negation and the residual order
literals. `emit_before_pol(a, b, cond_a, cond_b)` in
`disjunctive.cc` packages this:

```
pol  @x[id][a_b][bf][r]        M·¬bf + s_b − s_a − l_a ≥ 0
  +  rowa of [s_a ≥ lo]        s_a + lo·¬[s_a ≥ lo] ≥ lo
  +  rowa of [l_a ≥ llo]       l_a + llo·¬[l_a ≥ llo] ≥ llo    (variable duration)
  +  rowb of [s_b < hi+1]      −s_b + c·[s_b ≥ hi+1] ≥ −hi
  s
  =  ¬bf ∨ ¬[s_a ≥ lo] ∨ ¬[l_a ≥ llo] ∨ [s_b ≥ hi+1]   (degree lo + llo − hi)
```

The rows are obtained through
`NamesAndIDsTracker::need_pol_item_defining_literal`, which mints the
order-literal atoms on demand (the reason materialisation uses the
same atoms, so the residuals are exactly the literals the closing
reason-wrapped RUP assumes). Three details matter:

- **The pol is load-bearing.** Bare RUP is *not* sufficient in
  general: when the ordering margin is smaller than the residual
  bit-encoding range above a bound, unit propagation cannot transfer
  a bound row's cap into the reification row's slack (VeriPB's
  cross-variable linear-deduction limit). The pol does the linear
  combination explicitly; the closing RUP then only has to
  unit-propagate single-literal steps.
- **Bit-mapped literals add nothing.** When a bound literal maps
  directly onto a single encoding bit (a one-bit domain, or a
  threshold aligned with the top bit), the tracker returns the
  literal itself rather than a definition row. There is nothing to
  add in that case: the operand's raw term in the `[r]` row already
  normalises to exactly that residual literal (and the bit alignment
  bounds the remaining low-bit residual by the bound's slack).
  Adding the literal *axiom* instead would cancel the term outright
  and lose the bound — this is why `emit_before_pol` dispatches on
  the `variant<ProofLine, XLiteral>` and skips the `XLiteral` arm,
  rather than calling `PolBuilder::add_for_literal`.
- **The pushed variable's bounds are captured, not re-read.** By the
  time a `JustifyExplicitly` callback runs, the inference has already
  landed in the state, so `state.bounds()` on the pushed variable
  would return the *post-push* bound, which the reason does not
  support. Bounds of the other operands (blockers, durations) are
  unchanged by the inference and may be read at justification time.

Statically-true bound literals (a root bound, or a threshold past the
encoding maximum) degrade gracefully: `need_gevar` emits trivial
halves and pins the boundary atom at `ProofLevel::Top`, so the same
uniform pol works at domain edges and on domain-wiping pushes.

## The inferences

- **Mandatory-overflow contradiction.** Two tasks `i`, `j` whose
  mandatory parts overlap at some time. Then neither can finish
  before the other starts: `lb(s_i) + lb(l_i) > ub(s_j)` and
  vice versa, so two pols (one per direction) force both before
  flags false under the reason, and the separation clause unit-fails
  in the framework's closing reason-wrapped RUP. Two pols, no `t`.

- **lb-push.** The propagator scans for the smallest fitting start
  `new_lb` for task `j`; the justification is a chain with **one
  dichotomy step per blocker** (not per blocked time — a step
  advances past a blocker's whole mandatory part, however long).
  At running bound `B` (established by the reason for the first
  step, by the previous step's deposit after), the window
  `[B, B + lb(l_j))` reaches into blocker `k`'s mandatory part
  `[lst_k, eet_k)`:

  - *left branch*: `before_{j,k}` would need
    `s_j ≤ ub(s_k) − lb(l_j) < B` — refuted by a pol citing the
    running bound, `lb(l_j)`, and `ub(s_k)`;
  - *right branch*: `before_{k,j}` gives
    `s_j ≥ lb(s_k) + lb(l_k) = eet_k` — folded onto the target order
    literal's definition row (`bf_{k,j} → [s_j ≥ target]`).

  Intermediate steps deposit `[s_j ≥ target]` under the reason (one
  RUP line) so the next step's left branch can unit-propagate from
  it. Targets are clipped to `new_lb`: the chain reads current
  bounds, which may be tighter than the profile the propagator
  scanned (mandatory parts only grow within a pass), and the final
  step must land exactly on the inferred literal, which the
  framework's closing RUP concludes. Cost: two pols plus at most one
  deposit per blocker.

- **ub-push.** The mirror image: at running bound `U`,
  `before_{k,j}` would put `s_j ≥ eet_k > U` (refuted), and
  `before_{j,k}` caps `s_j ≤ lst_k − lb(l_j)` (folded onto the
  target). Steps drop the bound to
  `max(lst_k − lb(l_j), new_ub)` per blocker.

Blocker selection is greedy (deepest mandatory end for an lb-push,
leftmost mandatory start for a ub-push); every non-fitting start is
blocked, so a blocker always exists while the chain has ground to
cover, and each step strictly advances.

- **Detectable precedences** (issue #731, step 2 of #729). The
  precedence `k ≪ j` is *detectable* when `j` cannot finish before
  `k` starts on bounds alone, `lb(s_j) + lb(l_j) > ub(s_k)`. Then
  `before_{j,k}` is false, the separation clause forces
  `before_{k,j}`, and reading that both ways round gives

  ```
  s_j ≥ lb(s_k) + lb(l_k)      pushing the successor up
  s_k ≤ ub(s_j) − lb(l_k)      pushing the predecessor down
  ```

  Each detected precedence justifies its own push, so a push cites
  only the *best* detected predecessor (latest earliest-end) or
  successor (earliest latest-start): no set, and no chain. Vilím's
  O(n log n) form keeps the detected predecessors in a Θ-tree and
  pushes to the whole set's earliest completion time, which is
  stronger and needs an energy argument (see the follow-ups).

  **The proof is exactly one step of the push chain above**, with
  `final = true` and no deposit: one pol refuting the reverse
  precedence from the running bound, one folding the surviving
  precedence onto the target order literal. Nothing new was needed
  for it, which is the point — the detection condition
  `lb(s_j) + lb(l_j) > ub(s_k)` is *precisely* the condition under
  which the refuting pol's degree comes out positive, and it is also
  the condition a chain step's blocker satisfies. Where the two rules
  differ is only in what the propagator has to notice: a chain step's
  blocker is found by scanning the profile, so it must have a
  non-empty mandatory part, while the pol arithmetic never cared
  whether it did. A detected predecessor with an empty mandatory part
  is invisible to time-tabling and prunes here.

  Two guards, both inherited from the pushes above: a task with no
  guaranteed duration is skipped (there is no positive `lb(l)` to pin
  its zero-length escape false with), and so is a task whose start is
  already fixed. The second loses nothing: a precedence detected
  between a fixed task and an unfixed one is the same precedence read
  the other way round, so it pushes the unfixed one and fails there
  if it must, and two fixed tasks that collide both have mandatory
  parts, which is the overflow contradiction.

  Each push writes one `%` comment naming the pair and the direction,
  which is what lets a test count what fired rather than only that the
  rule compiled. It is also the only thing this rule adds to a proof
  beyond its two pols: a 2 GB RCPSP proof over a unary machine carried
  982,065 of them, about 2% of the file, alongside the per-node
  comments every proof already writes.

### Rule selection, and what always runs

`DisjunctiveRules` switches time-tabling's pushes and detectable
precedences on and off independently (both default on). It selects
propagation strength only: same solutions, same OPB. Presence
falsification reads time-tabling's own placement scan, so it is under
`time_table` with the pushes.

The **mandatory-overlap contradiction is not switchable**. At an
all-fixed leaf every task's mandatory part is its whole active
interval, so that scan is what makes the propagator a *checker*; a
selection that stopped it running would not be weaker propagation but
a solver reporting assignments that violate the constraint.
`disjunctive_precedences_test` enumerates its fixture under
`{time_table = false}` for exactly this reason — the extra solutions
would show up there.

**Time-tabling's pushes add nothing once detectable precedences are on**
(#1245), for a present task with a positive minimum duration. One
time-tabling step of `j` past a blocker `k` needs `[lb(s_j), lb(s_j) +
p_j)` to meet `k`'s mandatory part `[ub(s_k), lb(s_k) + p_k)`, so
`lb(s_j) + p_j > ub(s_k)`. That is exactly detectable precedences'
condition for `k ≪ j`, which pushes `j` to `lb(s_k) + p_k`, at least
as far as the step goes. On random instances without optional tasks
the two rules on and the precedences alone give the same solution and
recursion counts on every one of 5,000 tried, and on `ft06` turning
time-tabling off costs about 10.7% fewer instructions for the same
search. The pushes are kept anyway: the mandatory-overlap check and
presence falsification need the profile, and the switch covers
presence falsification too, so with optional tasks it is not a free
change (130 to 217 of every 1,000 small optional instances search
differently). Its placement scan jumps past the last blocked time in a
window rather than trying each start in turn, so a long blocked span
costs time linear in its length rather than quadratic.

### Which of the two pols is load-bearing

Both are emitted, and on some instances either one alone suffices:
the closing RUP can sometimes get the other's content by unit
propagation over the operands' bit encodings. That depends on the
particular arithmetic, not on the rule, and the propagator cannot
cheaply tell which case it is in — so it always emits both, as the
push chains do. The mutation lanes therefore run on a fixture where
each half is needed (`disjunctive_precedences_test`'s `tight`), which
is not the fixture that best *demonstrates* the rule; a fixture
chosen for one job does not do the other, and both are in the test.

### Variable durations

No extra machinery at all: the duration term stays on the before
flag's left-hand side and cancels against the duration's lower-bound
definition row *in the same pol* (see the shape above). Mandatory
parts and footprints use `lb(l_i)`, and every variable duration joins
the reason. In particular there is **no** proof-only `end = s + l`
variable — the in-proof end introduction
(`ProofLogger::introduce_bits_of`) exists for Cumulative's
time-indexed `after` flags, which Disjunctive's proofs no longer use.

### Optional tasks

An optional task carries a `{0, 1}` presence variable. It reaches the
encoding in exactly one place — two more disjuncts on the separation
clause the pair already had:

```
before_{i,j} + before_{j,i} [+ zw_i + zw_j] + ¬p_i + ¬p_j  ≥ 1
```

The before-flag reifications stay **unconditional**:
`before_{i,j} ⇔ s_i + l_i ≤ s_j` whatever the presences. That is the
design, not an economy. Every justification in this document is a pol
over those reification rows and the operands' bound-literal definition
rows, so leaving them alone means **the pols do not change at all**:
presence surfaces only where the *separation clause* is used, which is
always the framework's closing reason-wrapped RUP. Each such RUP just
has two more literals available in its reason. A presence posted as
the constant 1 resolves to nothing at all (`innards::task_presence`,
shared with `Cumulative`), so a non-optional model's OPB is unchanged
byte for byte, and a constant 0 drops the task from the constraint
entirely.

That holds for every *pairwise* rule, and the energy rules are the
exception (#1039). Their per-time at-most-ones are derived *from* the
separation clause inside a `pol` (the overload check's bridge, below),
so an optional pair's presence disjuncts land in each at-most-one, and
the fold, which states the at-most-one without them, is rejected.
The answer is `Cumulative`'s: an optional task's
activity flag carries its presence as a conjunct, and the bridge cancels
the clause's disjuncts against it. See the time-indexed certificate's
vocabulary and bridge steps.

Propagation follows `Cumulative`'s rules and for its reasons: an
absent task is dropped; an **undecided** task contributes no mandatory
part, is in nobody's blocker set, is not a detected predecessor or
successor, and — the load-bearing part — **its own start bounds are
never pruned**, because there is no conditional-bounds store and a
prune valid only if the task is present would be unsound. Reasons
carry `p_i = 1` as an explicit literal per task known present, rather
than putting the variable in the reason's variable list: an undecided
presence has no fact to record, and `generic_reason` would spend an
order atom saying `0 ≤ p ≤ 1`.

**Which tasks a reason names (#1248).** An inference's reason is the
tasks its certificate cites, not the whole scope. The mandatory-overlap
contradiction, a pairwise detectable-precedence push and the strict
zero-length check name their two tasks; a time-table push and a
presence falsification name the pushed task and the blockers its chain
cites. The overload check names its window's tasks, by start and
presence only: its certificate counts a duration at its declared floor,
which needs no reason (#1299). The other energy rules and the set-based
precedence speak about a window, and keep the whole scope, built once at
install rather than at every inference. A task's reason is its start,
its duration when that is a variable, and its presence literal when it
is known present, and it states bounds only, never holes, since no rule
reads one (#1299). On `ft06` minimised, naming only the cited tasks
takes VeriPB's check of the set-based rule's proof from 973 to 654
billion instructions, and edge-finding's from 48 to 45, and an assertion
at `Inferences` names only the tasks involved. With proofs off no reason
is built at all, since nothing reads one (#1299).

**Presence falsification.** When no start in `dom(s_j)` escapes the
mandatory parts of the present tasks, `p_j = 0`. The derivation is the
lb-push chain above, replayed over the *whole* domain, with "or task
`j` is not here at all" carried as an extra disjunct on every deposit:

```
[s_j ≥ target] ∨ ¬p_j                (one RUP under reason per step)
```

so each step reads "either `j` starts later than this, or `j` is not
here". The last step deposits nothing, exactly as the last step of a
push does: its target is one past `j`'s upper bound, which the reason
already refutes, so the closing RUP concludes the presence. The two
pols per step are the ordinary ones — `emit_lb_chain_step` takes the
extra disjunct as an argument and changes nothing else.

Falsification is **conflict-shaped**, and that constrains what can
test it. Once the chain has cornered the task, the reason context
extended with "the task is present" is contradictory and every RUP
under it is vacuously valid, so a mutation that merely *shortens* the
chain is still sound and VeriPB is right to accept it. Corrupting the
route is not a test; corrupt the destination. Hence the three lanes in
`innards/disjunctive_mutations.hh`: `WrongTask` (argue about a task
nothing has cornered), `ClaimOneTooFar` (draw the conclusion where it
is false, on a fixture with exactly one placement left), and
`EmitNothing` as the control. `cumulative_mutations.hh` records the
same finding from the constraint this rule is modelled on.

The strict-mode zero-length check below is where optional tasks meet
#731's trap in its second form. That check and the mandatory-overlap
scan are what make the propagator a *checker*, so both use the same
`is_present` test as the profile: an undecided task that slipped past
the leaf check would be one whose presence never got fixed, and the
solver would report it as a solution.

### Non-strict zero-length escapes

Whenever an inference fires, every involved task has a positive
guaranteed duration, so its `zw` escape flag is false. The
justification pins the involved escapes false first (one RUP under
reason each, from `lb(l) ≥ 1`), and the separation clauses reduce to
their before-flag disjunctions for the rest of the derivation.

## The overload check (#730, #737–#741)

The rule: a window `[a, b)` whose fully contained tasks (`est_i ≥ a`,
`lct_i ≤ b`) carry more work than it can hold,

```
Σ_{i∈Θ} p_i  >  b − a          contradiction
```

is the capacity-one case of `CumulativeRules::overload`.
`DisjunctiveRules::overload`, off by default: the sweep costs a solve
that never fires it, and until #737 the rule had no certificate at all.

**This is the first inference here that cannot be pairwise.** A *set* of
tasks blocks an interval; no statement about one pair of tasks says so.
The encoding does not change for it — the OPB is the same pairwise
shape whatever the rules say, because the model is the statement being
verified and a model that moved with a rule selection would be a
different problem per setting. So the re-encoding goes in the *proof*,
per firing, and there are **two** of them, chosen per firing by the
window's shape. Neither dominates.

### The time-indexed certificate (#737)

Four steps, and the middle one is the one with no counterpart in
`Cumulative`.

**(1) Vocabulary.** An activity flag says a task occupies a time point:

```
act_{i,t}  <->  s_i ≥ t − p_i + 1  AND  s_i < t + 1
```

a conjunction of two order literals the encoding already mints, so it
costs three `red`s and adds nothing to the model. It is *three*, not
one: `create_proof_flag_reifying` on a conjunction gives one row
carrying **both** conjuncts, and the bridge below cancels one literal
per operand, so the other survives and the `pol` never closes. Two
forward-reifying `red`s, one per conjunct, and one reverse-reifying
`red` on the conjunction for the backward clause.

An **optional** task's flag has its presence as a third conjunct, and a
third forward `red` (#1039):

```
act_{i,t}  <->  s_i ≥ t − p_i + 1  AND  s_i < t + 1  AND  presences[i] = 1
```

which is `Cumulative`'s `active` exactly, and for the same reason: it
is what lets a statement about activity say nothing about presence.

**(2) The bridge.** Two tasks cannot both occupy time `t`:

```
¬act_{i,t} ∨ ¬act_{j,t}
```

`Cumulative` never derives this — its OPB states the capacity row
outright. Here each direction is the `before` flag's `[r]` row plus the
two operands' order-literal definitions; the starts cancel and the
degree lands on `p_x + (t − p_x + 1) − t = 1`. The two directions plus
the separation clause pair the `before` literals off into a constant,
and halving is exact.

For an optional pair the clause also carries `¬present_i ∨ ¬present_j`,
and those survive the halving at a coefficient of one. Adding each
optional task's flag-implies-presence row trades the literal for a
second copy of `¬act`, and saturating puts the doubled flag back at
one: the same two-literal clause a mandatory pair lands on, still
reason-free and so still cacheable. The row is added once per presence
*variable*: two tasks posted with the same presence (one optional job's
two operations on a machine) put it in the clause twice, the halving
leaves one copy, and a second row would leave a `present` behind that
saturation cannot remove. Without the third conjunct nothing
cancels them, and VeriPB rejects the fold, which states the
at-most-one without them. That is so for a fold over two members as
well as over more: the issue met it only on instances of three optional
tasks or more, but its test lane rejects two-member folds too.

**Getting from the pairwise encoding to a statement about a time point
is arithmetic, not propagation.** The `RupOverloadBridge` mutation lane
concludes each at-most-one by bare `rup` instead, and VeriPB rejects it.
That is the single most transferable fact about this certificate.

**(3) The fold.** `recover_am1_from_pairs` turns the `w(w−1)/2` pairwise
rows at each time point into one at-most-one over the window's activity
flags. Shared with edge-finding, which wants the same rows over the same
encoding and differs only in what it adds them to. Kept and cited again
alongside the pairwise rows; see below.

**(4) The energy.** A task in the window occupies at least `lb(l)` of
its time points: summing its backward rows telescopes, each order
literal appearing once positively and once negatively, and what is left
at the two ends are the thresholds below the window (which hold because
the task starts inside it) and above (which fail because it finishes
inside), one reason-wrapped RUP each. The folds say the window holds at
most one task per time, the energies say the tasks need more than that,
and the framework's closing RUP has nothing left to do.

An optional task's backward rows each carry `¬present` as well, so its
energy row carries one copy per time point summed, as `Cumulative`'s
does. Nothing pays it off. It rides through the consuming `pol` to the
closing RUP, which disposes of it, because every energy rule counts only
tasks known present and the reason carries their presences. Under the
reason the term is false, and the line reads as it would for a mandatory
task. The same goes for the guarded rows edge-finding and the rules after
it cite, which are sums of the same backward rows. Paying the term off
explicitly, one reason-wrapped RUP per task per firing, was tried and
ablated at each of the four sites that cite an energy row, and it is not
load-bearing.

Per firing that is `O(w²)` bridges per time point, so `O(w²H)` in the
window's span — or `O(wH)` once the pairs have been seen, which is what
the caching below is for.

### The sorting-network certificate (#738–#740)

The other way to certify the same conflict: rather than re-encoding
time, **sort the window's tasks inside the proof** and telescope the
sorted order. Proof-only wires introduced by `red`, selection-sorted by
start; pairwise separation carried across each comparator; the sorted
chain telescopes to a span the window cannot accommodate.
`gcs/innards/proofs/comparator_network.{hh,cc}` is the whole of it —
comparators mux a duration alongside a start, and the lemmas are gap,
dominance, preservation, positivity, bound and transfer.

`O(w³)` and **flat in the window's span** but for the wires' bit widths,
where the time-indexed route is linear in it. That is the whole of why
both exist.

Three things are worth carrying away from it:

- **Unequal durations need a preservation equality as well as the
  telescope.** Each wire carries a second muxed record, its duration, so
  `hi − lo ≥ P` becomes `hi − lo − d_lo ≥ 0`; and each comparator needs
  `d_lo + d_hi − d_A − d_B ≥ 0`, which equal durations get for free.
  Every wire also needs `d ≥ 1`: subtracting the duration out of the
  separation row drops its degree to zero, and "A starts at or after B
  so A is not first" is then invalid.
- **A wire reads the model variable's own bit encoding**, with no copy
  layer. Two consequences: a two's-complement sign bit sits at index
  *zero* with coefficient `−2^(k+1)`, so a signed start is refused
  rather than read as a magnitude; and a reification's big-M is per
  **direction**, not per pair — `before_{i,j}` and `before_{j,i}` differ
  whenever the durations or widths do, and raising both by the same
  amount leaves one short and every later division rounds instead of
  cancelling.
- **The reason guard has to be uniform.** A window is a fact about the
  search state, so every bound the network derives from it is guarded by
  the inference's reason; the guard is taken **once**, at the network's
  own coefficient, and put on both sides (`ComparatorNetwork::assume`).
  Two rows guarded by the same reason at *different* coefficients cancel
  no better than two rows guarded by different reasons.

Not every window can take it: a variable duration, a view or signed
start, an optional task, or a width past 40 bits all refuse, and **a
refused window falls back to the time-indexed certificate rather than
declining the conflict** — a certificate that is merely more expensive
is not a reason to lose an inference.

The optional task is #1039's. The network takes each pair's separation
clause as the model states it, and an optional pair's carries both
presences. They reach the comparators' case splits as a term the halves
carry and the goal does not, which is the split `assume` exists to
avoid, and VeriPB rejects the split. `ComparatorNetwork` has optional
tasks of its own (`add_optional_task`, which 2D's relaxation uses), but
they park an absent task at the top of a window the model fixes, which a
propagator's reason-guarded window is not.

### Where the time index lives, and what caches

The distinction that matters is not "time-indexed or not" but *where*
the time index lives, and for how long.

`DisjunctiveRules::overload_vocabulary_at` places the activity flags and
their at-most-ones at `Top` (derive once, cite forever, pay a standing
database) or `Temporary` (derive per firing, let backtracking delete
them, pay again every time). The received objection to `Top` is that
hint-free RUP costs `O(live database)` — but measured, that tax is flat
to within noise from 4,692 to 38,460 standing rows, and `Top` wins on
lines and on checking time by a margin that grows with the firing count.
Hence the default. (Caveat for any write-up: the RUPs measured conflict
after a few watch updates, so that is the cheap end of the RUP cost
distribution, not an expensive one.)

`DisjunctiveRules::overload_cache_bridge` keeps each per-time
at-most-one and cites it again. The row is about a pair of tasks, a
time, and their durations, and about **nothing else** — the same
property that lets the flags live at `Top` — so a firing cites what an
earlier firing derived. On generated RCPSP the reuse is ~99%:

| size/seed | firings | derived | reused | saving |
|---|---|---|---|---|
| 15/2 | 154 | 2,899 | 236,956 | 14.0× |
| 20/1 | 311 | 7,210 | 857,553 | 19.5× |
| 25/2 | 539 | 11,410 | 2,278,514 | 25.7× |
| 30/2 | 673 | 16,836 | 5,018,289 | 31.6× |

Rising with instance size, because bigger searches fire more often over
the same pairs.

The same switch keeps the **fold** (#1246). The at-most-one over a
window's flags at time `t` is about the window's tasks, their durations
and `t`, and about nothing else either, so it is keyed on exactly those
--- the task set sorted, since the at-most-one does not care what order
its members came in --- and a time point whose fold is kept needs
neither the fold nor its `w(w−1)/2` bridges looked at again. Windows
recur far more often than they change. On OR-Library `ft06`, minimised
with `--unary disjunctive`, 84% of edge-finding's folds and 99% of the
set-based detectable precedence's repeated an earlier one exactly, and
keeping them gives:

| rules | proof lines | bytes | VeriPB |
|---|---|---|---|
| edge-finding | 595,891 → 224,668 | 29.5 → 14.3 MB | 10.6 → 10.3 s |
| edge-finding, not-first / not-last, overload | 588,444 → 222,115 | 29.6 → 14.6 MB | 11.9 → 11.4 s |
| set-based detectable precedence | 4,820,193 → 2,533,995 | 276 → 191 MB | 220 → 226 s |

with the search unchanged. The proof halves, and the checking barely
moves: VeriPB's `instructions:u` go down 6.5% for edge-finding and *up*
3.5% for the set-based rule. Profiled, both set-based checks spend about
60% of their time in unit propagation, which is the RUP steps, and a
fold was then a chain of `pol`s and an `ia` pin, cheap to check. So not
deriving it again saved bytes rather than checking time. The fold is now
one `cases` line over the members, which costs VeriPB a RUP per member.
Each member's negative branch fails, and the first VeriPB builds with the
rule answered each failure with an implication scan of the whole database,
which took `la01`'s edge-finding proof from 4.9 s to 713 s. VeriPB's `main`
filters that scan through occurrence lists: there the proof checks in 4.5 s,
against 4.2 s for the induction, and is 6% smaller. The set-based
rule's small rise is consistent with the kept folds standing in the
database that every later RUP propagates over, where re-derived ones
were deleted on backtrack, but that has not been shown.

The table was measured on #1287's branch, before #1275 and #1283 were
merged: its edge-finding row ran without the overload check, which
`edge_finding` now turns on, and its set-based row with the set rule still
skipping a task whose start was fixed (#1243). At `0a5b4ec6`, #1260's
re-audit of the same `ft06` runs gives edge-finding, now with the overload
check, 222,313 lines and 13.7 MB, and the set-based rule, whose tree is now
17,195 recursions rather than 58,579, 1,366,208 lines and 98.3 MB. Not all
of that drop is the smaller tree: at identical search, #1283's narrower
reasons alone took the set-based arm's proof from 276 MB to 256 MB
(#1283's body).

### The crossover, and the measurement it invalidated

`DisjunctiveRules::overload_certificate` is
`{TimeIndexed, SortingNetwork, Cheaper}`, with `Cheaper` the default:
the network is emitted once the window's span exceeds
`overload_crossover` times the number of tasks in it.

Priced **one firing of each**, the two certificates cross at a span of
about `7w`. That number is wrong for a solve, and the reason it is wrong
is the reusable lesson here:

> **A per-firing cost comparison is the wrong measurement when one side
> amortises and the other cannot.**

Nothing on the network's side is ever reusable — a window's wires are
about that window, and everything it emits is `Temporary`. Once the
at-most-ones are kept, the time-indexed route's marginal cost falls by
an order of magnitude and the crossing moves out to **~300w**:

| window span / w | 5 | 20 | 80 | 320 |
|---|---|---|---|---|
| time-indexed cheaper by | 30.6× | 9.7× | 2.3× | 0.79× |

The artefact does not pin it either: on generated RCPSP the time-indexed
certificate wins at every horizon where both certificates fit a proof
budget at all (16.6× at horizon 140, 9.25× at 275, 5.92× at 542), and
past that the network does not produce a complete proof to compare
against. So three hundred stands as a figure high enough never to pick
the network wrongly, rather than as a measured crossing point — and
`overload_crossover = 7` alongside `overload_cache_bridge = false` is
the setting pair that reproduces the older number. **The two settings
belong together.**

### Variable durations, at the declared floor

A variable-duration task's separation row carries a duration *term*, so
something must say how short the task can be before the bridge can
cancel it. The obvious candidate — the duration's current lower bound —
is a **state** fact, so citing it makes the bridge row reason-backed,
and the reason's literals then sit inside the per-time at-most-ones,
which `recover_am1_from_pairs` folds by cases on the members with no
reason of its own. A member's branch then cannot propagate the others
inactive without the reason's literals, so the fold does not close. It
would close if the fold were stated under the reason, but then it could
not be kept. So the pairs must be clean and the floor must be
reason-free. It is the duration's **declared** lower bound, a model
fact, as one cached RUP per task cited by every bridge; the non-strict
zero-length escape is pinned false the same way, by the model's own
bound row. The price is that a task the search has lengthened is counted
at what it was declared to be.

Two smaller traps in the same place: the activity-flag and bridge caches
key on the **duration** as well as the task and the time, since a
variable duration moves the flag's own definition and a later firing
citing a flag defined at a shorter one builds a `pol` whose terms no
longer cancel (a rejected proof, not an unsound one). And the sorting
network declines variable durations outright and falls back; it could
take the same route, pinning the wire to the declared floor and citing
the same row.

### The window cap, which exists to reproduce a result

`DisjunctiveRules::overload_max_window` refuses a conflict whose
smallest window holds more than that many tasks; zero, the default,
takes every conflict. Measured on generated RCPSP, **every cap closes
fewer instances *and* costs more proof lines than no cap** — declining a
conflict defers the work rather than removing it, and the big windows
are where the information is. The switch stays so that measurement can
be repeated rather than believed, which is the same reason
`not_first_not_last_published` and the `Temporary` placement stay.

### What the rule is worth

Generated RCPSP, `--machine-fraction 0.8`, sizes 15–35: **41 of 50
instances close only with the rule on**, and on the 8 that close either
way, 12,169,134 recursions become 3,916 and 59.9 s becomes 0.043 s.
Unusually for the rules in this document, the propagation is textbook
and the *proof* was the part in doubt.

### Testing

`disjunctive_overload_test.cc`, with lanes in
`innards/disjunctive_mutations.hh`: `OverloadEmitNothing` as the control
(and unlike a presence falsification, an overload's reason context is
*not* contradictory until the argument makes it so, which is why route
mutations bite here where they cannot in the pairwise rules),
`SkipOverloadFold`, `SkipOverloadEnergy`, and `RupOverloadBridge`. All
rejected; the control fails everywhere.

## Edge-finding, and the guarded window-energy row (#751)

The rule: for a window `[a, b)` and the set `Θ` of tasks it contains
(`est_i ≥ a`, `lct_i ≤ b`), a task `j` with **one** end inside that
cannot fit alongside `Θ` is pushed out of the window:

```
est(Θ ∪ {j}) + p(Θ) + p_j > lct(Θ)      detection

lb(s_j) ← a + p(Θ)                      j starts inside, ends after
ub(s_j) ← b − p_j − p(Θ)                j ends inside, starts before
```

This is the capacity-one case of `CumulativeRules::edge_finding`, where
`rest = energy − (capacity − h_j)·width` collapses to `p(Θ)`. A task with
*neither* end inside spans the window and no closed form pushes it: its
guaranteed energy is a hump in its start rather than monotone, which is
what [not-first / not-last](#not-first--not-last-752) is for, below.
`DisjunctiveRules::edge_finding`, off by default —
the sweep is cubic, so a solve that never fires it still pays, which is
the trade #742 records on the cumulative side.

**The certificate is the overload check's, emitted under the negated
conclusion.** Same window, same activity flags, same bridge, same fold.
One step differs, and it is the whole of what a *pruning* rule needs
that a conflict-only one does not.

### Why `energy_pol` cannot serve

The overload check's `energy_pol` sums a task's backward rows and
resolves the order literals the telescope leaves over **against the
current bounds**, one reason-wrapped RUP each. That is exactly right for
a conflict: a conflict-only rule never has to keep a row past the
firing. It is no use here for two reasons — a pruning rule has to carry
the *negated conclusion* into the row, and a row good for one node is
not worth deriving at all when the same window recurs.

So the survivors are weakened onto **two guards** instead, along the
order encoding's own monotonicity, giving

```
Σ_{t∈[a,b)} act_{i,t} + c_lo·¬[s_i ≥ L] + c_hi·[s_i ≥ Hg]  ≥  p_i
```

which holds for every value of `s_i`. It cites nothing but the flags'
own backward `red`s and rows of the form `[s ≥ u] → [s ≥ v]`, both facts
about the model, so it lives at `overload_vocabulary_at` with the rest
of the vocabulary and is cited rather than re-derived.

**That is `derive_guarded_window_energy`, the same lemma the cumulative
energy rules cite** (`gcs/constraints/innards/window_energy.hh`). The
two encodings reach it differently and share everything after: there,
three bridges over fully reified `before` / `after` / `active` flags;
here, the reverse half of an activity flag reified straight onto the two
order literals, which *is* the statement those bridges are built to
produce. `WindowRows` is the seam. Sharing it is not tidiness — the
telescope's guard arithmetic is easy to get subtly wrong in a way that
still verifies (see below), and one copy is one thing to get right.

### The conclusion is derived, not assumed

A firing discharges whichever guards its reason refutes. A contained
task is inside the window whichever way the push goes, so both of its
guards fall. The pushed task's are asymmetric: one is refuted by the
reason, and **the other is the negated conclusion and is left standing**.
What the summed `pol` lands on is therefore

```
bound·[s_j ≥ push]  ≥  p(Θ) + bound − (b − a)      > 0
```

so the `pol` *derives* the pushed literal and the framework's wrapping
RUP only reads it off. The negated conclusion never enters the proof as
an assumption.

### Clipping is not a separate mechanism

`j` has one end outside, so it is guaranteed less than `p_j` inside the
window. That falls out with nothing added: the guard sits past
`b − p_j + 1`, so the leftover thresholds between the two cannot be
weakened onto it — the implication runs the wrong way — and each is
discharged by its own literal axiom at a unit of the bound. The count is
exactly `p_j − (b − push + 1)`.

The invariant that keeps this honest: **the propagator asks
`window_energy_bound` for exactly the guards the derivation will be
given**, not for the state's bounds. The row is a model fact; the state
is looser in one direction and tighter in the other, and either way the
rule would fire on energy the certificate does not establish. There is
no mutation lane that catches this — citing a row at a threshold the
reason still entails yields a *stronger* row, which verifies happily —
so it has to be read rather than tested. `disjunctive_mutations.hh`
records the lane that was written for it and why it was removed.

### What it costs, and what caches

Per firing: the fold, one guard-discharge RUP per guard, and one `pol`.
Everything else is cited. Per (task, window), measured on the standalone
simulation (`~/claude/tmp/disj-ef-751/`, and the comment on #751):

| row | derivation | cache key | stable? |
|---|---|---|---|
| contained task `i` | 5–7 lines | `(i, a, b)` — its guards are `(a, b − p_i + 1)`, a function of task and window | yes |
| pushed task `j` | `p_j + 3` lines | `(j, a, b, push)`, and `push = a + p(Θ)` moves with the contained set | no |

So `|Θ|` of the `|Θ| + 1` rows are keyed exactly as the bridge is and
cache on the same terms; only the pushed task's guard moves. Deferring
its ladder walk to the citation would buy a stable key for about one
proof line, which is why there is one code path and not two.

### What it is worth, and which half is worth it

**Measured when this section was written** (58703e9d, 2026-08-17), and not
re-taken since. Edge-finding then ran without the overload check. Since
#1275 `edge_finding` turns that check on (#1244), so every arm but `off`
below would now run it too; on `ft06` with a deadline of 55 that took
edge-finding's search from 758 recursions to 28 (#1275's body).

Generated RCPSP with a unary machine (`--machine-fraction 0.8`, without
which hardly any resource has capacity one and the rule never fires),
sizes 8–30, 68 instances at a 60 s timeout. Ratios are over the 36
instances **every arm closed** that needed at least a hundred
recursions — an arm that timed out contributes a lower bound rather
than a count, and a ratio of 98/98 is not evidence.

| arm | summed | median | geomean | better than off |
|---|---|---|---|---|
| off | 1.000x | 1.000x | 1.000x | — |
| lb push only | 0.655x | 0.758x | 0.418x | 34/36 |
| ub push only | 0.273x | 0.242x | 0.172x | 35/36 |
| **both** | **0.169x** | **0.127x** | **0.099x** | **36/36** |

and 46 of the 68 close within the timeout against 41 with the rule off,
so unlike cumulative not-first/not-last this pays for itself rather than
being a table row. Three statistics rather than one because the summed
ratio is a division and not a sample: the largest instance carries 37%
of the summed recursions on its own, and dropping it moves the summed
figure (0.169x to 0.129x) far more than the median (0.127x to 0.123x).

**The two halves are not worth the same, and by a factor of three.**
That is the whole reason both are separately switchable and both are in
the table: a run measuring only the lb push would have reported 0.758x
and concluded the rule was marginal. Which half dominates is a property
of the instance family rather than of the rule — the cumulative side
found the same asymmetry with the roles reversed — so the number to
quote for a new family is one measured on it.

Adding the lb half to the ub half is a small loss on exactly one of the
36 (233 recursions against 286). It is worth knowing that a stronger
rule can cost search, and not worth acting on.

Across every instance more than one arm closed, all arms proved the
**same optimum**. That is the check the proof lanes cannot make: a rule
that removed a solution would still emit perfectly valid proofs of the
pushes it did make.

### Testing

`disjunctive_edge_finding_test`, and the shape of it is decided by the
rule being a *push*: once the reason context extended with the negated
conclusion has gone contradictory, every RUP under it is vacuously
valid, so **a corruption that merely shortens the derivation verifies**.
The `+1` on the conclusion is the signature test, and the fixtures put
exactly one unit between a valid push and a false one. Five lanes, all
rejected; `sharp` measures the lb push and `mirror` the ub push, because
measuring one half of a symmetric rule tells you almost nothing. Each
fixture carries a control with the rule off — no task has a mandatory
part and no pair's ordering is bounds-forced, so time-tabling and
detectable precedences are both silent, and the control is what keeps
that true as the rest of the propagator changes.

`--search` generates instances and verifies a proof per instance, which
is the lane that matters: hand-built fixtures are symmetric and generous
and verify straight through certificate bugs.

## Not-first / not-last (#752)

The rule: for the same window `[a, b)` and contained set `Θ`, and a task
`j ∉ Θ`,

```
lb(s_j) ← min_{i∈Θ} ect_i        j cannot start before all of Θ has ended
ub(s_j) ← max_{i∈Θ} lst_i − p_j  j cannot end after all of Θ has started
```

`DisjunctiveRules::not_first_not_last`, off by default, with
`not_first` and `not_last` separately switchable.

**The certificate is edge-finding's, unchanged.** Not a rewrite of it, not
a variation on it: `edge_finding_justification` already takes the pushed
task's two guards and a flag saying which of them the reason discharges,
which is the entire difference. Not-first puts the negated conclusion on
the high guard at `min ect` and lets the reason discharge the low one;
not-last is the mirror, with the negated conclusion on the low guard at
`max lst − p_j + 1` and `ub(s_j) + 1` as the high one. The first generated
proof verified, and the five mutation lanes are edge-finding's own with
nothing added.

So this section is about the *firing set*, which is the only part that is
new.

### The `continue` this rule exists for

Edge-finding's sweep carries

```cpp
if (starts_inside == (j.lct <= b))
    continue;
```

— a task with **neither** end inside the window spans it, its guaranteed
energy inside is a hump in its start rather than monotone, and no closed
form pushes it. Restricting the start to one side of a threshold is what
makes a hump's minimum say something, and that is exactly what these two
thresholds do. So the rule shares the sweep rather than adding one, and
turning it on turns that sweep on whether or not edge-finding is set.

Where `j` has one end inside, the two rules overlap and edge-finding's
threshold is the furthest an energy argument over that window can reach,
so its push subsumes this one and the live-bound tests drop the
duplicate. The rule is still run over those tasks, because it is
separately switchable and has to be worth measuring on its own.

### What the lemma gives, which is not the overlap

The propagator asks `window_energy_bound` for the pushed task's
contribution rather than computing an overlap, and the two are **not the
same number**. The guarded row states one bound uniformly over the whole
negation range using only its two guard literals: it keeps the "ends by
`t`" survivors the low guard decides and concedes a unit for every "starts
after `t`" survivor the high guard does not. Those are two worst cases
that need not occur at the same start value, so where the true minimum
overlap sits in the middle of the range the row is strictly weaker than
it.

A propagator that fired on the overlap would be firing on energy its own
certificate does not establish, and would emit a *rejected proof* rather
than an unsound push. This is the same invariant edge-finding records, and
it bites harder here, because not-first's range runs from outside the
window to inside it and so straddles the hump.

### Two facts about the rule, and what they cost the test

Both came out of scanning random unary instances, and both are worth
knowing before writing a fixture:

- **Where the rule adds a push, the push is never tight.** Of 800,000
  random instances, 615,263 survive time-tabling and detectable
  precedences; those carry 35,189 firings that push past them, and **not
  one** has a target equal to the bound enumeration gives.
- **At one contained task the push is exactly a detectable precedence's**,
  to that task's earliest end, under a weaker detection condition. Which
  is the same fact from the other side: the exact pushes are the ones the
  pairwise rule already makes.

So a fixture cannot be both load-bearing and exact. `disjunctive_nfnl_test`
splits the difference: `sharp` and `mirror` push a spanning task where
nothing else does (and their controls say so), while `tight_nf` and
`tight_nl` land on the enumerated bound with the pairwise rules turned
off.

The mutation lanes needed a third kind of fixture again, and a
**generated** one. On every hand-built fixture at least one route
corruption still verified — the instances are small enough that the
closing RUP finishes from whatever the corrupted derivation left, which is
sound and VeriPB is right to accept. Scanning found 222 generated
instances that fired the rule and exactly one that rejected all five
lanes. `drop_contained` (35 of 222) and `drop_pushed` (20) are the fragile
ones, and the reason is this rule's own: `min ect` and `max lst` are
quantities pairwise reasoning can often reach by itself, where
edge-finding's `a + p(Θ)` is not. That is a sharper form of a finding
#731 left behind: the fixture that best *demonstrates* a rule is not the
fixture that makes its mutations bite.

### What it is worth: it fires everywhere and buys nothing

**Measured when this section was written** (f3c5d90f, 2026-08-18), and not
re-taken since. Like `edge_finding`, `not_first_not_last` has turned the
overload check on since #1275, so every arm below but `off` would now run it.
The verdict is about the window-energy detection. #1289 found the
published one, over every `Θ`, closing far more, but that too was before
#1275; re-run since, the two close the same instances (see "Which Θ: every
one", below).

The same generated RCPSP as edge-finding's table above, and deliberately the
same 68 instances and the same 60 s timeout, so the two are read together. Six
arms, because "against nothing" is not the question a reader has: this rule
shares edge-finding's sweep and its firing sets overlap, so what matters is what
it adds *on top of* edge-finding.

| arm | against | summed | median | geomean | better | closed |
|---|---|---|---|---|---|---|
| off | — | 1.000x | 1.000x | 1.000x | — | 41/68 |
| not-first only | off | 0.893x | 0.884x | 0.760x | 34/36 | 41/68 |
| not-last only | off | 0.712x | 0.796x | 0.644x | 33/36 | 41/68 |
| **both** | off | **0.676x** | **0.668x** | **0.536x** | 36/36 | 42/68 |
| edge-finding | off | 0.169x | 0.127x | 0.099x | 36/36 | 46/68 |
| **edge-finding + both** | **edge-finding** | **1.024x** | **1.000x** | **1.001x** | **1/36** | **46/68** |

Edge-finding's row reproduces the table above exactly — same 36 of 68 in the
common set, same three ratios — which is the check that the two measurements are
comparable and that #752 changed nothing about #751.

**On its own the rule is worth real search**: two thirds of the recursions,
better on 36 of 36, and one more instance closed. Both halves pay, with not-last
the stronger — the same direction edge-finding's asymmetry runs on this family,
which is a small piece of evidence that the asymmetry belongs to the instances
rather than to either rule.

**On top of edge-finding it is worth nothing at all.** The median is exactly
1.000x and it is better on 1 of 36. It changes the search on **4** of the 36:
two by a handful of recursions in either direction, and two for the worse, by
0.7% and by 4.7%. That last one is the 1.024x summed figure on its own — it
carries 37% of the summed recursions, and dropping it takes the summed ratio to
1.000x. Neither arm closes a different set of instances.

**And it is not that the rule does not fire.** Propagation counts differ on 57
of the 68, so it fires nearly everywhere and reaches the same fixpoint by a
different route — sometimes in fewer propagator invocations, sometimes more.
Every bound it moves is a bound edge-finding was going to move.

That is a sharper verdict than the cumulative side's 0.997x, and the same one:
**certifiable for nothing, and worth nothing once the stronger rule is on.**
Hence off by default, and hence a table row rather than a recommendation. A rung
that is free to certify and measurably not worth running is a better row than a
gap, which is the whole reason it is here.

Across every instance more than one arm closed, all six arms proved the same
optimum — the check no proof lane can make.

### The published detection, and what it is worth: 1.6-1.7x the firings, 0.6% less search (#757)

What the section above certifies is a **strict weakening** of the rule as
published (Baptiste, Le Pape and Nuijten; Vilím's Θ-tree presentation).
The published conditions do not ask about the enumerated window at all:

```
p(Θ) > lct(Θ) − ect_j            not-first
p(Θ) > ub(s_j) − est(Θ)          not-last
```

Under the negated conclusion `s_j < min ect(Θ)`, every `i ∈ Θ` has
`s_j < ect_i`, so `j` cannot be *after* `i`, so `j` is *before* it — and
then all of `Θ` has to fit in `[ect_j, lct(Θ))`, a **narrower** window
than `[a, b)`, whose left edge the negated conclusion *derives* rather
than the reason carrying it. `DisjunctiveRules::not_first_not_last_published`
is that detection, over the same sweep, the same contained sets and the
same thresholds — the condition is the only thing that differs, which is
what makes the two comparable. (That was true when this section was
measured. Since #1247 and #1249 the published detection asks about every
`Θ` it can use, over sweeps of its own. #1289 measured that overturning the
verdict below, before #1275 turned the overload check on; re-run since, the
published detection is again worth only about 1.6% over the window-energy
one. See "Which Θ: every one", below.)

**Ours is a subset of it, and not by luck.** The window-energy figure
over `[a, b)` at `s_j = lb(s_j)` is at most `ect_j − a`, so
`p(Θ) + clipped > b − a` implies `p(Θ) > b − ect_j`: every firing of ours
is one of theirs, by arithmetic rather than by observation. Counting them
over the same transcribed sweep, and checking every published firing
against a full enumeration of its instance's solutions:

| draw | ours | published | published / ours | theirs alone | only ours | firings that removed a solution |
|---|---|---|---|---|---|---|
| 20,000 instances, 4 tasks | 44,720 | 75,806 | **1.70×** | 41% | **0** | **0** |
| 20,000 instances, 5 tasks | 89,039 | 143,525 | **1.61×** | 38% | **0** | **0** |

So the published condition detects **1.7×** as much at four tasks and
**1.6×** at five, and 38-41% of its firings are ones ours never makes.
The question #757 exists to answer is whether that is worth a
certificate, and the certificate is not free: `[ect_j, lct(Θ))` is keyed
on `j`'s own lower bound, so its activity flags, bridge rows, folds and
guarded rows share with nothing the sweep already derives — #737's
caching result is about windows the *instance* gives, and these move with
the search.

**It is not worth it.** The same 68 instances and the same 60 s timeout
as the two tables above, so all three read together:

| arm | against | summed | median | geomean | better | closed |
|---|---|---|---|---|---|---|
| nfnl | off | 0.676x | 0.668x | 0.536x | 36/36 | 42/68 |
| **nfnl published** | **nfnl** | **0.994x** | **1.000x** | **1.002x** | 9/36 | 42/68 |
| ef | off | 0.169x | 0.127x | 0.099x | 36/36 | 46/68 |
| ef + nfnl | ef | 1.024x | 1.000x | 1.001x | 1/36 | 46/68 |
| **ef + nfnl published** | **ef** | **1.026x** | **1.000x** | **1.036x** | 4/36 | 46/68 |

Three of those rows reproduce the earlier tables to the digit, which is
the check that the runs are comparable. (Like them, this table predates
#1275, so its arms ran without the overload check that `edge_finding` and
`not_first_not_last` now turn on.) **That 1.6-1.7× detection gap
buys 0.6% of the summed recursions and nothing at all at the median.** It
is not that the stronger detection sits idle — propagation counts differ
on **64 of 68** instances, and it changes the search on 21 of the 36 — but
every change is small and they run both ways: the best instance goes to
0.965x and the worst to 1.060x. On top of edge-finding it is a small
loss, and the 1.026x is one instance at 4.05x carrying it.

The switch is here as the record of why, and it was for a long time the
one rule in the suite that threw rather than propagating under `--prove`.
That is no longer true. **The certificate is built** (see "The published
condition's certificate", below): a solver that cannot prove one of its
own rules is a worse thing to have than a rule that does not pay for its
sweep, and the measurement above is a reason to leave the switch off by
default, not a reason to leave it unprovable.

The result is worth more than the propagator would have been. #746 asks,
on the cumulative side, whether certifying a weaker detection than the
literature states costs anything real, and could not answer it. **This is
that answer, on the encoding where the gap is cleanest**: the weakening
is strict, it gives up 38-41% of the published firings, and it is worth
0.6% of the search. What is certifiable here is not what the rule can
detect but what detection is *worth* — and a rule that fires 1.6-1.7× as
often reaching the same fixpoint is the same finding as not-first/not-last
reaching edge-finding's fixpoint by a different route, one rung further
down.

It also prices #754. Set-based detectable precedences want the same
derived-window mechanism, and their stage zero found `ect(Ω)` reaching
past everything else running on 2.9% of nodes — a *smaller* gap than the
one measured here to be worth nothing. That is not a reason to close
#754, whose gap is against a different rule's fixpoint rather than a
weaker form of its own, but it is the number to beat before building it.

### The published condition's certificate

The window follows the detection. Ours argues over the window the sweep
enumerated; the published one argues over a window the negated conclusion
*derives*, and the certificate is the same shape over that window
instead:

```
not-first   [ect_j, lct(Θ))          left edge from the conclusion
not-last    [est(Θ), ub(s_j))        right edge from the conclusion
```

Take not-first, and suppose the conclusion `s_j ≥ ECT(Θ)` fails. Then for
every `k ∈ Θ`, `s_j < ECT(Θ) ≤ ect_k = est_k + p_k ≤ s_k + p_k`, so `k`
does not run before `j`; the pair's separation clause therefore puts `j`
before `k`, and `s_k ≥ s_j + p_j ≥ lb(s_j) + p_j = ect_j`. Every contained
task is inside `[ect_j, lct(Θ))`, which the detection says is too narrow
to hold them all. The mirror reads the same sentence backwards.

So the rows cited are the **standard contained-task guarded ones** over
that window — the same `derive_guarded_window_energy` call edge-finding
makes — and what is new is only how one of each row's two guards is
discharged: by a *derived two-literal clause* rather than by the reason,
the clause carrying the conclusion literal at that guard's coefficient so
the conclusion accumulates across Θ and the summed pol derives it. That
is #754's mechanism, and this is where it was first worked out; #754
built it first because it was the rule worth having. Which guard is which
is the whole difference between the two halves, and it is the **opposite
way round** from #754's:

| | low guard `[s_k ≥ ·]` | high guard `[s_k < ·]` |
|---|---|---|
| not-first | `ect_j`, derived | `lct(Θ) − p_k + 1`, from the reason |
| not-last | `est(Θ)`, from the reason | `ub(s_j) − p_k + 1`, derived |

**The shortcut, which is not a corner case.** The derived window is
narrower than the sweep's by construction, so a contained task too long
to fit inside it at all is common rather than exotic. There the two
guards on that one task are already contradictory — "starts at or after
`ect_j`" against the reason's "starts at or before `lct(Θ) − p_k`" — and
the whole derivation is the clause taken at the task's own far bound plus
the reason's row for that bound. No energy argument, no at-most-ones, no
activity flags. It is also the only place the energy path could otherwise
ask the lemma for a window it cannot fill, so the two paths are exhaustive
rather than merely convenient.

**What the mutation lanes say.** Six lanes, `emit_nothing` /
`skip_fold` / `drop_energy` / `drop_clause` / `rup_clause` /
`one_too_far`. Over 300 generated instances, 172 fired the rule and 24 of
those rejected every lane. The fragile ones are `skip_fold` (36 of 172)
and `drop_energy` (58), for this rule family's usual reason — the
thresholds are `min ect` and `max lst`, quantities pairwise reasoning can
often reach on its own. The two aimed at what is *new* hold up much
better: `drop_clause` 127 and `rup_clause` 130. In particular unit
propagation cannot reach the clause on its own, which is the same
cross-variable limit `RupOverloadBridge` finds in the bridge.

### Which Θ: every one (#1247, #1249)

As published, `Θ` is **any** set of tasks other than `j`. The detection
above asked only about the sets the edge-finding sweep enumerates, a
window `[a, b)`'s whole contents with `j` outside the window. That missed
two kinds of set.

- **A `j` the window contains (#1247).** Nothing says `j` has to lie
  outside the window `Θ` does. Take three tasks, written `lo,hi,length`:
  A `0,7,4`, B `3,8,2` and C `1,7,4`. Every window holding A and C holds
  B too. Over `Θ = {A, C}`, `p(Θ) = 8` is more than
  `lct(Θ) − ect_B = 11 − 5`, so B cannot go before both and `s_B ≥ 4`.
- **A proper subset of every window holding it (#1249).** Take
  `4,11,2`, `5,13,3`, `2,8,4` and `2,10,1`. Over `Θ = {0, 2}`,
  `p(Θ) = 6` is more than `lct(Θ) − ect_1 = 13 − 8`, so `s_1 ≥ 6`. But
  every window holding tasks 0 and 2 starts at or before 2, so it holds
  task 3 as well. Task 3's ect of 3 becomes the window's `min ect`, and
  the push is to 3, which claims nothing. This is what kept GCS from
  finding a schedule for OR-Library `la01` at its optimum.

**The complete family.** What a `Θ` claims for not-first depends only on
`p(Θ)`, `lct(Θ)` and `min ect(Θ)`. So take any `Θ` that fires, and put
`E = min ect(Θ)` and `b = lct(Θ)`. The set `{k ≠ j : ect_k ≥ E, lct_k ≤ b}`
contains `Θ`, has the same `E` and `b`, and has at least `Θ`'s duration,
so it fires with the same conclusion. Every not-first firing is therefore
found by asking about the sets with **an ect floor and an lct ceiling**.
Not-last's mirror is the sets with **an est floor and an lst ceiling**.

**The sweeps.** Each family has O(n²) sets, and each is swept the way
the window sweep is. For each floor, tasks are taken in ceiling order and
every `j` is asked about each whole set, which is O(n³) per direction.
- **When `j` meets the set's bounds.** `j` is left out of the set. Each
  threshold is tracked with its runner-up, so leaving `j` out costs O(1).
- **What is shared.** The sweeps share `candidates` with edge-finding's
  but not its windows.
- **The window loop.** It keeps only the window-energy detection.

**The certificate does not change.** `published_justification` already
took any `Θ`. For each `k ∈ Θ` it needs only:
- that `k ≠ j`;
- for not-first, `lct_k ≤ lct(Θ)` and `ect_k ≥` the conclusion;
- for not-last, `est_k ≥ est(Θ)` and `lst_k <` the conclusion `+ p_j`.

Every member of either family meets these by construction.

**The window-energy detection is unchanged.** Its argument is an energy
count over `[a, b)` itself, so its sets really are windows' contents. A
contained `j` would add all of its energy wherever it starts, which
overfills the window only if the window's contents already do, and that
is the overload check's case. Its root bounds on the 20,000 instances
below are byte-identical before and after.

**What it buys at the root.** The random single-machine instances from
`disjunctive.md`'s comparison against Gecode 6.3.0's `unary`, every rule
on, with the published detection. The columns count roots where GCS is
weaker than Gecode:

| draw | main | #1247 alone | both |
|---|---|---|---|
| 20,000 instances, seed 7 | 197 | 24 | **0** |
| 40,000 instances, seed 11 | 175 | 4 | **0** |

GCS is now the same as Gecode on 19,981 and 39,984 roots, and stronger
on the other 19 and 16, as it was on 19 and 15 before.
- **`la01` at its optimum, 666,** in the job-shop decision model with
  in-order search. The root is the same as Gecode's on all 50 variables,
  and as the fact-check's all-subsets reference model's. A schedule is
  found in **240 recursions**. The issue recorded none on main within
  300 s, and Gecode needs 200 nodes.
- **`la03` at 597.** The root is 22 variables tighter than main's and
  the same as Gecode's. The search is unchanged at 312 recursions, against
  Gecode's 75, so `la03`'s remaining gap is somewhere else.

**Soundness.**
- On both draws, every root bound contains every solution found by
  brute-force enumeration.
- On every instance whose root changed (348 for #1247, 29 more for
  #1249), an enumeration proof verifies with every rule on and with the
  published detection alone, and the solution counts match those with
  the rules off.
- The job-shop proofs verify:
  - `la01` at 666, 5.3M lines and 1,158 published pushes;
  - `la01` at 665, `la03` at 596 and `ft06` at 54, each refuted at the
    root;
  - `la03` at 597 and `ft06` at 55.

**What it buys in search,** as #1289 measured it. That was before #1275
merged, so neither detection turned the overload check on; the re-run
after the table is the current picture.
- **ft06,** `--disjunctive-not-first-not-last-published`: 504,670
  recursions on main, 320,059 with #1247's change alone, and **180,821**
  with both.
- **Generated RCPSP,** `--machine-fraction 0.8`, sizes 8–30, seeds 1–3,
  60 s timeout, `tools/scheduling_sweep.py`:

| arm | closed, of 69 |
|---|---|
| `dj-off` | 27 |
| `dj-nfnl` | 27 |
| `dj-nfnlpub`, before | 27 |
| **`dj-nfnlpub`** | **64** |
| `dj-ef` | 31 |
| `dj-ef+nfnl` | 31 |
| `dj-ef+nfnlpub`, before | 31 |
| **`dj-ef+nfnlpub`** | **64** |

Over the 23 instances every arm closes in at least a hundred recursions:
- `dj-nfnlpub` against `dj-nfnl` is **0.004x summed, 0.010x median and
  0.011x geomean**, better on all 23;
- `dj-ef+nfnlpub` against `dj-ef` is 0.004x summed, 0.112x median and
  0.054x geomean, better on 22.

The optimal makespans agree wherever two arms both close. In prove mode,
all 64 of `dj-nfnlpub`'s optimality proofs verify, the largest at 2.4 GB
and 1,056 s of VeriPB.

**Re-run after #1275**, at `0a5b4ec6`, by PR #1301's fact-check: the same
69 instances and 60 s, 30 runs at a time on cores 96-127 (only one close
took over 40 s). `dj-off` closes 27, `dj-nfnl` 64, `dj-nfnlpub` 64 and
`dj-ef` 65; the two detections close exactly the same instances. Over the
49 both close in at least a hundred recursions, `dj-nfnlpub` against
`dj-nfnl` is 0.984x summed, 1.000x median and 0.988x geomean, better on 11.
How much of either detection's gain over `dj-off` is the overload check it
now turns on was not separated, and the `ef+` arms were not re-run.

So #757's verdict, above, was about the sets rather than the condition,
as far as #1289 measured: over windows' whole contents the published
condition was worth 0.6%, and over every set it closed 64 against 27. Once
the window-energy detection has the overload check beside it, the gap is
back to about 1.6%. It is still off by default, because
`not_first_not_last` is.

**What it costs.** These are ft06 `instructions:u` counts against #1247's
build, with identical search in each pair.
- **Edge-finding alone:** −0.9%.
- **Window-energy not-first / not-last:** −5.4%, to within 1% of
  main's figure, since its loop lost the published bookkeeping.
- **Edge-finding with the published detection:** **+30%**, 303M to 394M.
  The published sweeps no longer ride on edge-finding's windows, so a
  solve where edge-finding does the work pays for two more cubic passes.

**Tests.** `disjunctive_published_nfnl_test.cc` has four fixtures that
fail against main, each a push that the rules-off run does not make:
- `contained_nf` and `contained_nl`, #1247's case and its mirror;
- `subset_nf` and `subset_nl`, #1249's case and its mirror.

All four are too small to test the certificate, because the closing RUP
reaches each push from the separation clauses alone. The mutation lanes
use a generated fixture instead.
- **Why it changed.** The previous mutation fixture had no solutions, and
  the stronger rule refuted it by a route that every corruption left
  standing, so four lanes stopped rejecting.
- **The rescan.** Over 300 instances of five to eight tasks, 258 fired
  the rule and 32 rejected all seven lanes. The new fixture is the first
  of those with search under it.
- **The `contained_emit_nothing` lane.** It drops only the certificates
  of pushes on a `j` that meets its own set's bounds. Those pushes'
  published comments end in `contained`.

## The set-based detectable precedence, measured before it is certified (#754)

#734 pushes `lb(s_j)` to `max_{k∈Ω} ect_k` over the detected
predecessors — the latest *single* predecessor's earliest end. Vilím's
rule pushes to the **set's** earliest completion time,

```
ect(Ω) = max_{Ω' ⊆ Ω} ( est(Ω') + p(Ω') )        lb(s_j) ← ect(Ω)
lst(Ω) = min_{Ω' ⊆ Ω} ( lct(Ω') − p(Ω') )        ub(s_j) ← lst(Ω) − p_j
```

which is larger exactly when the predecessors **cannot all fit** before
that point. `DisjunctiveRules::detectable_precedences_set`, off by
default, computed by a left-cut scan rather than a Θ-tree: the maximum
over subsets is attained at a cut, since taking every predecessor with
`est ≥ a` never lowers `est(Ω')` below `a` and only adds duration, so
one pass over the ests sorted descending gives it.

Measured before it was certified, which is #757's discipline: a stronger
rule ships as a switch first, because the certificate is the expensive
part and a detection gap need not be a search gap. Unlike #757 the answer
came back yes, so it **is** certified — see below.

### It is sound, checked against enumeration

A rule that removed a solution would measure as a large win, so the
sweep cannot make this check. Both left-cut scans were transcribed back
out of the propagator and every push reaching past the pairwise target
checked against a **full enumeration** of its instance's solutions. This
was at 767c14a1 (2026-08-18), when the propagator skipped a task whose
start was already fixed; since #1275 the set rule keeps one (#1243), and
the counts have not been re-taken:

| draw | pushes | past the pairwise target | removed a solution |
|---|---|---|---|
| 30,000 instances, 4 tasks | 125,060 | 33,307 | **0** |
| 20,000 instances, 5 tasks | 114,500 | 41,566 | **0** |
| 12,000 instances, 6 tasks | 87,214 | 37,710 | **0** |

### And unlike #757 it is worth building

The same 68 instances and 60 s timeout as the tables above, measured at
767c14a1 and not re-taken since #1275: the set rule then skipped a fixed
task, and the `ef` arms ran without the overload check. On `ft06` with an
infeasible deadline of 54, #1275 took the set rule's tree from 53,944
recursions to 12,574 (#1275's body).

| arm | against | summed | median | geomean | better | closed |
|---|---|---|---|---|---|---|
| **set-based** | pairwise | **0.547x** | **0.386x** | **0.289x** | 34/36 | **44/68** |
| ef | pairwise | 0.169x | 0.127x | 0.099x | 36/36 | 46/68 |
| **ef + set-based** | ef | **0.820x** | **0.941x** | **0.824x** | **23/36** | **47/68** |
| ef + nfnl | ef | 1.024x | 1.000x | 1.001x | 1/36 | 46/68 |
| ef + nfnl + set-based | ef + nfnl | 0.807x | 0.955x | 0.827x | 23/36 | 46/68 |

`ef` and `ef + nfnl` reproduce their earlier rows to the digit.

**On its own it is worth nearly half the search** and closes three more
instances, which is a lot for a rule that adds a linear scan rather than
edge-finding's cubic one.

**On top of edge-finding it is the first rung here that adds anything.**
Better on **23 of 36**, worse on 6, unchanged on 7, and it closes one
more instance — including `--size 18 --seed 5`, which *no other arm
closes at all*. Set that against not-first/not-last's 1 of 36 and the
published detection's 4 of 36, both at a median of exactly 1.000x.

Quote the median and the geomean, not the summed figure: the largest
instance carries **52%** of the summed total by itself, and dropping it
takes 0.820x to 0.971x. The rule's real size is 0.941x at the median
with a long tail — the best instance goes to 0.128x.

### The certificate, settled in simulation

Not edge-finding's at another threshold: **#757's shape, mirrored**.
That window has its *left* edge derived from the negated conclusion;
this one has its **right** edge derived, and is one unit too narrow for
`Ω'` exactly when the rule fires. So the guard the reason cannot
discharge is the **high** one rather than the low one, and everything
else is inherited — the simulation's `SetPrecedence` subclasses #751's
`Certificate` and adds two methods, as #757's `DerivedWindow` added one.

Writing `Ω'` for the maximising left cut and `T = est(Ω') + p(Ω')`:

1. Each `i ∈ Ω'` is a detected predecessor, so `before_{i,j}` follows
   from the reason by #734's own refutation pol, giving `s_i + l_i ≤ s_j`.
2. Under the negated conclusion `s_j ≤ T − 1` that gives
   `s_i ≤ T − 1 − p_i`, i.e. the two-literal clause
   `[s_j ≥ T] ∨ ¬[s_i ≥ T − p_i]` — and `T − p_i` is exactly the **high
   guard** of `i`'s guarded window-energy row over `[est(Ω'), T − 1)`.
3. Cite `guarded_energy(i, est(Ω'), T − 1, est(Ω'), T − p_i)` per
   `i ∈ Ω'`; the low guard falls to the reason (`est_i ≥ est(Ω')` is what
   a left cut means) and the high guard to step 2's clause, which leaves
   `[s_j ≥ T]` standing at that row's coefficient; fold the per-time
   at-most-ones over the window and sum.

The window is `p(Ω') − 1` wide and `Ω'` needs `p(Ω')` of it, so the pol
lands on `(Σ coeffs)·[s_j ≥ T] ≥ 1` and **derives** the conclusion rather
than assuming it.

Simulated standalone before any C++, as #730, #751 and #757 all were:
126 lines, veripb exit 0, every load-bearing row on its predicted shape,
and **all seven mutation lanes rejected** on a generated four-predecessor
fixture. Then built, and `disjunctive_set_precedences_test` carries the
same battery in the solver — six lanes (`emit_nothing`, `skip_fold`,
`drop_energy`, `drop_clause`, `rup_clause`, `one_too_far`), all
rejected — plus a `--search` lane that generated 60 instances, verified a
proof for each, and found the rule firing on 51.

`drop_clause` and `rup_clause` are the two aimed at what is actually new.
The first leaves out the derived clause, so the guard is never discharged
and the conclusion never enters the sum; the second asks whether unit
propagation can reach that clause on its own, and it cannot — the same
cross-variable limit `RupOverloadBridge` finds for the bridge.

As #731, #752 and #757 all found, the demonstration fixture is not the
one the lanes bite on: on `sharp` only four of the six do, because with
two tasks in the derived window the fold is a single bridge row the
closing RUP reconstructs. **`|Ω'| ≥ 3` is the threshold**, the same one
the simulation found, and the mutation fixture is a generated instance
with a cut of three.

**Steps 1 and 2 are not load-bearing, and step 3 is.** Replacing the
detection pol and the separation clause with a bare `rup b_ij ≥ 1`
verifies on **27 of 27** generated firings — which is not a corruption
surviving but the same fact reached another way: `before_{i,j}` is
RUP-available from the bounds the reason carries, because #734's
detection condition and its refuting pol's positive degree are the same
statement. Asking the same question of the *clause* (`rup_clause`) is
rejected, so the arithmetic in step 3 does need its pol. A propagator
should still emit all of it, for the reason #734 records about its own
two pols: it cannot cheaply tell which case it is in, and the cost is two
lines.

Unlike #757 the final division is **not** load-bearing here — the
surplus is exactly one, so the propagator leaves the closing RUP to read
the pol off, exactly as edge-finding's does.

### The trap the build hit, which no sweep would have caught

The first version read the bounds its arithmetic needed back out of
`state` inside the justification, and **every generated proof above a
handful of tasks was rejected**. By the time a justification runs, an
earlier push in the same propagation has landed, so the state holds a
bound the reason does not support — and a `pol` built on it is arithmetic
about a fact nothing has established. The ub push already carried a
comment recording exactly this for #734's own certificate.

The fix is that every bound the arithmetic reads is captured at
*detection* time and carried into the closure, which is why `SetTask`
holds `lb` and `ub` beside the edge its cut is sorted by. Worth stating
as a rule: **a justification may read the reason and the model, and
nothing else.** Anything else it reads out of `state` is a bound that has
since moved.

## Strict-mode zero-length tasks

Strict mode forbids a zero-length task from sitting strictly inside
another task's open active interval. The TT machinery doesn't help
here because zero-length tasks have empty mandatory parts and never
enter the profile. A separate all-fixed pairwise check covers them,
and the proof is straightforward: at the all-fixed leaf, the
declarative pairwise encoding alone is RUP-closable. With `s_z` and
`s_k` fixed at `vz`, `vk` satisfying `vk < vz < vk + l_k`,
`before_{z,k}` and `before_{k,z}` both UP to 0 from the unit
assignments and the encoded clause `before_{z,k} + before_{k,z} ≥ 1`
unit-fails. So this contradiction is pure RUP — `JustifyUsingRUP{hints::Disjunctive{owner}}`
(the typed hint is inert in proofs-off mode; the justification is still a bare RUP).

With optional tasks the clause carries the pair's presence disjuncts
too, so both tasks have to be *known present* for it to unit-fail —
which is also the semantics, since an absent task sits wherever it
likes. This is the only certified route to a strict optional
disjunctive: a task consuming nothing for no time is invisible to a
resource profile, so nothing built on `Cumulative` can express it, and
MiniZinc's `fzn_disjunctive_strict_opt` had no solver redefinition at
all before #735.

## 2D non-overlap (`Disjunctive2D` / `diffn`)

The same recipe lifts one dimension up to non-overlapping rectangles
(`gcs/constraints/disjunctive_2d/disjunctive_2d.{hh,cc}`). The
declarative OPB is the `diffn` definition: for each pair and axis `d`,
`before_{i,j,d} ⇔ pos_{i,d} + size_{i,d} ≤ pos_{j,d}`, plus a single
**4-way separation clause** per pair
`before_{i,j,x} + before_{j,i,x} + before_{i,j,y} + before_{j,i,y} ≥ 1`
(one more disjunct per optional rectangle, so 5-way with one and 6-way with
both; see below, where a present rectangle's presence literal goes into the
reason). Those counts leave out the non-strict `zw`/`zh` escapes, which
the pairwise justifications below pin false before they use the clause.
Again this is all the scaffolding there is; the justifications are the
same `emit_before_pol` shape per axis:

- **Contradiction** (the pair overlaps on both axes): on an axis, write
  `lst = ub(pos)` and `eet = lb(pos) + lb(size)`; the pair overlaps
  there when `lst_i < eet_j` and `lst_j < eet_i`, which is exactly when
  neither before flag on that axis survives its pol. One of the two
  must have a mandatory part there, but the other need not: the
  forbidden-region form (#1250) also catches a rectangle whose range of
  placements covers the other's mandatory part. Four pols — one per
  axis and direction — force all four flags false under the reason;
  the separation clause unit-fails in the closing RUP.
- **Bound push** (a forced overlap on one axis pushes the other):
  the pair overlaps on the *forced* axis, so two pols refute both
  forced-axis flags exactly as in the contradiction; the *free* axis
  is then a single-blocker 1D dichotomy — one pol refutes the
  impossible free direction from the pushed rectangle's captured
  bound, one folds the surviving direction onto the target order
  literal. Four pols per push, one step regardless of the blocker's
  size (per-pair pushing means there is never a multi-blocker
  chain). The push target is capped to the rectangle's own domain
  (`cur_hi + 1` / `cur_lo − 1`), and zero-size rectangles are
  skipped on the axis where they span no cells.

Variable sizes work exactly like 1D variable durations (the size term
cancels in the pol; no proof-only `end = pos + size`), non-strict
zero-area escapes (`zw`/`zh`) are pinned false under reason before
the clause is used, and strict-mode zero-area conflicts are caught by
an all-fixed pure-RUP leaf check.

**Optional rectangles** (#974) lift 1D's treatment (#735) the same way
the rest of this section does: a `{0, 1}` presence per rectangle,
carried as one more disjunct on each separation clause it takes part
in and nowhere else, so the 4-way clause becomes **5-way** for a pair with one
optional rectangle and **6-way** for a pair of them, and a constant-1 presence
gives a byte-identical OPB. The before flags stay
reified *unconditionally* on the arithmetic, which is what keeps every
justification above a pol over the same rows as before.

The one new inference is the mirror of the contradiction. An undecided
rectangle blocks nothing and is pushed nowhere — there is no
conditional-bounds store, and an unconditional prune would be wrong if
it turns out absent, exactly as in 1D — but if it overlaps a rectangle
known to be *present* on both axes, in the same sense, then it cannot
be present:

- **Presence falsification**: the same four pols as the contradiction
  refute all four separating directions, the present partner's
  presence literal (if it is optional) is in the reason, and the 6-way
  clause, 5-way for a mandatory partner, is left with the undecided
  rectangle's own "absent" disjunct, which the closing
  RUP concludes. The contradiction and the falsification differ only
  in which literal the clause is left with. With both presences
  undecided nothing follows about either one alone, so the pair is
  left to whichever presence is decided first.

Worth knowing before trusting a fixture here: on every shape in
`disjunctive_2d_optional_test`, **the falsification's four pols are not
load-bearing** — delete them and the proofs still verify, because with
the pair's bounds in the reason unit propagation refutes the four flags
straight off their reification rows. What *is* pinned is the same
derivation in its contradiction and push roles, where disabling the
pols fails `disjunctive_2d_test`'s `d1` lane and the optional test's
own `mixed_consts`. The falsification emits them because it inherits a
shape-independent derivation, not one that happens to hold small.

`constraint_type()` is `disjunctive2d_optional` /
`disjunctive2d_strict_optional`, so that a verified encoder never
re-derives the plain encoding for the optional form, the same reason
1D's optional form is named apart. `cake_pb_cp` has encoded both
optional forms since CakeML `930601d6` (#1417), so they chain-verify.

### The cumulative relaxation (#972)

Off by default, behind `Disjunctive2DRules::cumulative_relaxation`.
Project the rectangles onto one axis and they become a `Cumulative`:
rectangle `i` is a task with start `pos_i` and duration `size_i` on
that *time* axis, of height its size on the other — the *resource* —
axis, on a resource whose capacity is the extent the set is confined
to there. The rule time-tables that Cumulative, on each axis in turn:
the overflow contradiction, and both bound pushes.

It sees conflicts the pairwise rule cannot. Three rectangles whose
mandatory time-axis parts share a time, none with a mandatory part on
the resource axis, can still be too tall between them to fit in the
window — and with no mandatory part on the resource axis no pair
overlaps there, even in the pairwise rule's forbidden-region sense, and
there is nothing to push away from.

**Nothing reaches the OPB**, and nothing can: one encoding per
constraint is the #922/#780 rule, and a capacity row is not something
`cake_pb_cp` could re-derive from the `.scp`. So the row is *derived*
per firing, which is route B of #972's two:

1. Two rectangles that both occupy `t` can satisfy neither time-axis
   disjunct of their 4-way separation clause. Each is refuted by
   `emit_before_pol`'s shape — the flag's `[r]` row plus the two
   operands' order-literal definitions — and what is left of the clause
   is the pair's separation **on the resource axis**.
2. The set occupying `t` is then pairwise separated, and
   `ComparatorNetwork` sorts it and telescopes to "the window is at
   least as tall as what is in it", which the firing says it is not.

The set's members are the ones whose *mandatory* parts cover `t`, so
their occupancy follows from their bounds and **no activity flag is
minted anywhere**: no time index, no `Top`-level vocabulary, nothing
that outlives the firing.

Four things are worth carrying away:

- **The separation clauses are derived, not model rows**, so unlike
  1D's they carry the reason. That is what
  `ComparatorNetwork::assume_with_guarded_separations` is for (#982):
  the guard rides a **clause at coefficient one** and a **row at
  `big()`**. Each pair's refutations bring in only that pair's
  literals, and every goal the network derives offers the whole guard.
  That used to mean weakening the rest in with literal axioms, since the
  network's case splits cancelled each half against the negated goal;
  now that they are `cases` steps, a half carrying fewer guard literals
  is just a stronger line, and the clause is left as it is.
- **State both time-axis bounds tightly**, at `t − size + 1` and `t`,
  rather than at the rectangle's own bounds. Not only is that a better
  nogood: it is what makes each refutation cancel to degree exactly
  one, so that adding it to the 4-way clause leaves a *clause* rather
  than something of a higher degree that the next `pol` cannot use. The
  reason is then those literals, which is why it is spelled out as an
  `ExplicitReason` rather than taken from `generic_reason`.
- **A push's one synthetic fact is the negated conclusion**, and
  otherwise a push and a contradiction build the same certificate. The
  lb push takes the largest blocked time within the rectangle's own
  length of its lower bound and concludes `pos ≥ t + 1`; the ub push
  mirrors it. Neither can empty a domain: a rectangle whose own
  mandatory part already covers `t` is tested against the set the
  contradiction pass has just found not to overflow, so the conclusion
  literal is always strictly inside the domain.
- **A non-strict zero-size escape needs *both* the guard and a pin**,
  and this is the one thing here that cost a rejected proof. The
  escape arrives in each pair's clause from the model's own 4-way row,
  so the guard has to carry it or the network's arithmetic does not
  cancel. But the closing RUP then has to get from `size ≥ 1` to
  `~escape`, and its only route is bit arithmetic: the network's final
  row can force **one** unassigned escape flag and no more, because
  the overflow it carries does not reach twice the guard coefficient.
  So a firing with two escapes was rejected — and a fixture with one,
  or with a size whose lower bound happens to force an encoding bit,
  passes and says nothing. Pin each escape false under the reason as
  well, exactly as the pairwise rule's `pin_escapes` does, and every
  one of them then follows by unit propagation.
- **Who may take part is settled in `prepare()`, from the model
  alone** — a resource-axis size that is a constant or a plain variable
  with a positive declared lower bound (see "Variable sizes, at the
  declared floor" below for the variable one), plain
  variables for both positions, a non-negative and not-too-wide
  resource domain. Those are the conditions `wire_over` imposes, and
  deciding them once and without the logger is what keeps the rule
  drawing the same inferences whether or not proofs are on.

What it costs in proof size, beyond the network itself: the tight
time-axis literals are at `t − len + 1` and `t`, which are values the
encoding usually has no atom for, so each new `(variable, time)` pair
mints one with two `red` rows, a boundary pin and a chain link, at
`TopAndCore` and never deleted. That is growth per distinct firing
position rather than per firing, and it is the price of the degree-one
cancellation above.

**Optional rectangles take part once they are known present (#984).**
Until #984 a rectangle whose presence was a *variable* was left out of
every relaxation rung for the whole solve, which was sound but coarse.
Now membership admits it, on the terms 1D Disjunctive's energy rules set
in #1039, and each rung decides at the node:

- **Route B** (this rung) counts a rectangle as occupying a time, and
  pushes it, only once it is present. Its presence is then one more fact
  of the certificate: in the reason, in the network's guard at `big()`,
  and weakened into every other pair's clause at 1, exactly as a time
  bound or a zero-size escape is. The pair's own presences are already
  in its clause, as its `present = 0` disjuncts. The fact is
  stated as `present != 0`, not `present = 1`, so that its negation is
  the clause's own literal: they are one PB literal for a `{0, 1}`
  variable but two atoms for a presence with a wider encoding, and the
  guard cancels only syntactically. A `{1}`-domain fixture caught that.
- **Route A** (the energetic rungs below) puts the presence in the
  activity flag as a conjunct, as `Cumulative`'s `active` has it. The
  pair clause `~act_i + ~act_j + before + before` then still closes by
  RUP, so the flagged row stays a model fact at `Top` over every declared
  member, present or not. The sweep counts, charges and pushes only
  present rectangles, and their presence literals ride to the closing
  RUP from the reason, as `~present` does in 1D.
- **The projection** hands the presence to its `Cumulative`, which takes
  optional tasks itself, and defines the activity flag with it.

An undecided rectangle is left alone by all three, which is only weaker:
counting it would prune the placements that need it absent. With proofs
on VeriPB would catch that, but with them off the solve would silently
lose solutions, so the enumeration tests are what pin it
(`optional_undecided_*` in `disjunctive_2d_relaxation_test`, one per
rung, each required to fire below the root).

Two restrictions remain, both only weakenings. A presence must be a
plain variable (route B names its literal), and one no other rectangle
shares: two members with one presence would put its literal in the guard
twice and in their pair's clause at coefficient two, the shape #1039
folded once per variable in 1D. Nothing asks for that here.

Two mutation lanes show both halves are load-bearing:
`skip_presence_guard` (route B, on `sharp`) and `skip_presence_conjunct`
(route A, rejected at the pair clause's RUP). Both need presences that
are really undecided when a row is derived: over a presence fixed to 1 by
its domain, unit propagation falsifies the clause's presence disjuncts
without the guard or the conjunct. So both branch on presences first,
the conjunct's lane over five unit squares in a box of four. Route B's
lane had presences fixed to 1 until the comparator network's gaps were
concluded by `cases`, after which its corrupted proof verified.

**What it does not reach.** The endgame lands on a statement about the
*mandatory* set with no activity flags in it, which is exactly enough
for time-tabling and no more. Every energetic rung — overload,
edge-finding, TTEF — sums a capacity row across a window over tasks
that are only *possibly* active at each time, so it needs the flagged
row `Σ h_i·active_{i,t} ≤ H`. That is route A, below.

### The flagged row, and the overload check over it (#984)

`Disjunctive2DRules::relaxation_overload`, off by default and independent
of the time-table rung: rectangles lying wholly inside a time-axis
window `[a, b)` with more area than `H·(b − a)` are a conflict, `H` being
the resource-axis extent the *model* confines them to. The certificate is
1D's time-indexed overload one (#737) with the at-most-one per time
point replaced by the flagged row: activity flags minted by `red` over
the order literals, one flagged row per time point, `h_i` times each
rectangle's telescoped window energy, one sum.

The row comes from `ComparatorNetwork`'s **optional tasks**
(`add_optional_task`, `add_optional_separation`). A task's position is
muxed on its activity literal, `active ? y : window_hi`, and its duration
is `h · active` (whose bits are the literal or a constant zero, so no
flags are needed). An inactive rectangle is then a zero-duration dummy
parked at the top of the window, every pair is separated under *every*
assignment, and `sum_up` lands on the flagged row with no guard left.

Zero durations cost the network its positivity lemma, which the gap
lemma used to refute "the later-starting task went first". A zero-length
task level with the other really can go first, so that case is now
*derived* rather than refuted, via a **parking row**,
`wire + K·duration ≥ window_hi` with `K` the window's width: a
zero-duration wire sits at `window_hi`, so the tie is with a task
ending there too and the gap holds anyway. Parking is carried through
every comparator by the same case split positivity was, so the issue's
expected extra muxed flag per output is not needed. The gap lemma is
then four halves (selector polarity × separation direction) and one
[`cases`](veripb-facts.md#the-cases-rule) line over the selector and the
separation's two flags. The pinned-duration mode is unchanged and byte-identical.

Three things that went wrong on the way, so they are not rediscovered:

- **Parking by bare RUP only holds for a window starting at zero.** The
  negation can afford `active` once `K·h < window_hi`, and then nothing
  propagates. It is a case split on the activity literal instead.
- **The row is knapsack-shaped, so RUP will not re-derive it** even as
  a copy of the line above; a test claiming it checks by implication
  (`ImpliesProofRule`) against the endgame's line.
- **The row is for the model window only.** Its start bounds are model
  facts and the network takes no guard, so it cannot stand in for route
  B's per-firing certificate at a node with a tighter window. The two
  coexist.
- **Parking makes the constants quadratic in the window (#1082).** The
  parking rows carry `K` on every duration bit, and the arithmetic over
  them reaches about `(1 + K)·span`, which for a window from zero is about
  `2^(2·width)`. The members' 40-bit gate, which is sized for the
  pinned-duration network time-tabling uses (linear in `span`), let
  through windows this overflowed from 2^31 on, and `Integer` threw
  part-way through a solve with proofs on while the same solve with them
  off went ahead. So `prepare()` also asks
  `ComparatorNetwork::fits_optional_tasks` of each axis's window, and an
  axis that fails it runs none of the rules citing the row (the three
  energetic rungs and `cumulative_projection`), proofs or not. It is the
  window that decides and not the width: four units starting at 2^38
  make a 39-bit network that fits.

Cost is `O(n³)` per time point, cached at Top: about `1.4 KB·n³` of
proof at narrow widths (`route_a_probe_test`). On `examples/squares`
(`--relaxation-overload`, the `area` instance and two larger ones) the
root closes in one recursion where time-tabling alone takes 53, 637 and
71, and the proofs shrink from 12.9, 328 and 45.7 MB to 2.3, 4.6 and
6.5 MB. Tested by fixtures (including a y-axis-only one), three mutation
lanes, an enumeration against brute force, and a dense random sweep
(`disjunctive_2d_relaxation_overload_search`) drawing boxes with no
mandatory parts, since otherwise the pairwise rule refutes the same
roots and the sweep proves nothing about this rule.

**The time axis is not gated**, only the resource one is, so a window
can be as wide as the bounded range and its supply `H·(b − a)` past the
end of `Integer` (#1083, which threw with proofs off too). The sweep
leaves such a window alone for all three rungs. Past that gate every
product it forms is at most the supply, since a length, a mandatory
part or a clipped energy inside the window is at most `b − a` and a
height at most `H`, so only the sums are checked, and a sum past
`Integer` is past the supply. The `wide_*` fixtures are the rungs' own
with a unit square free across the whole range added.

**The proof is linear in the window's span (#1098)**, for all three
rungs: a flagged row, so a network, per time point cited, plus window
energies and TTEF pins that walk the same points. #1082's column
without its fourth square (three rectangles `2^30 + 1` tall at `x = 0`)
shows what that costs. The x axis fails the gate above, so the overload
fires on the y axis over `[0, 2^31 + 3)`, and a solve that proofs-off
settles at the root in a fraction of a millisecond writes a gigabyte of
proof in under 30 seconds. At `2^29 + 1` the x axis fits and the same
refutation is 330 KB. 1D escapes this with the sorting network, flat in
the span, but only because its tasks are pairwise separated on the time
axis itself. No span-flat certificate is known for the area argument.

So `Disjunctive2DRules::relaxation_max_span` declines any window wider
than it, in all three rungs, the same with proofs on or off.
**It is off by default**, because it changes the rules' inferences and
not only what they write: the column above is left to search, and with
its y domains unholed that search is 2^30 wide. It is for a caller who
needs the proof written more than the inference made. The `span_cap_*`
fixtures fire each rung at its fixture's window span and not one below
it, and check that no firing names a window wider than the cap. They
also run the column with holed domains, whose proof under a cap of
2^16 is 6 KB. `cumulative_projection` is not covered: its cost over a
wide axis is in naming a flag per task and time point before search
starts, as a start-checkpoint `Cumulative` does (#1111).

### Edge-finding over the same row

`Disjunctive2DRules::relaxation_edge_finding`, off by default:
`Cumulative`'s edge-finding on each projection, capacity `H`. A
rectangle with exactly one time-axis end inside a window, which the
contained rectangles leave too little room for, is pushed away from it.
The certificate is 1D edge-finding's (above) with heights: the flagged
row per time point, plus `h_i ×` each contained rectangle's guarded
window-energy row (`derive_guarded_window_energy` over `WindowRows`,
cached at Top), plus `h_j ×` the pushed rectangle's row with its
conclusion guard left standing, so the sum derives the push. The
threshold is the strongest push that row supports, which can go past the
textbook `a + ⌈rest / h_j⌉`. It is read off `window_energy_bound`'s shape
in closed form, at exactly the guards the cited row will carry, and only
the pushed rectangle's own bounds cap it. `window_energy_bound` is then
asked once, at the answer, before it fires. Walking the candidates
instead costs the width of the time axis on every call, proofs or not.

Fixtures push both ways by exactly the amount a unit of slack allows,
with controls (every other relaxation rule on) that do not reach it. Two
mutation lanes: one unit too far, and the pushed rectangle's energy
dropped. Its sweep lane draws the fixtures' family (most rectangles
confined to a four-wide window, one or two free across a six-wide box):
all-free boxes give every root window every rectangle, so nothing has one
end inside and the root check never fires.

**What it is worth on `examples/squares`: nothing in search, so far.**
Enumerating three exact-area instances, the trees are identical with it
on and off (225, 29 and 60 recursions). It does fire, 134 times on the
first, taking the place of about fifty overload conflicts and five
hundred time-table pushes, so the proofs shrink by 1.2–1.7×: it reaches
the same fixpoint with cheaper certificates. Whether any family gets
search out of it is not measured.

### TTEF over the same row

`Disjunctive2DRules::relaxation_time_table_edge_finding`, off by
default: edge-finding with the mandatory-part load of the rectangles a
window does *not* contain counted too, less the pushed rectangle's own
(its clipped energy covers those points, and each has one capacity row).
The certificate is edge-finding's plus `Cumulative`'s pins: one
`active_{i,t} ≥ 1` per profile rectangle and time point, a RUP under the
reason's two bounds on it, times its height. With nothing contained it
is time-tabling, which is how the `ttef_lb` fixture goes 0 → 3 → 4.

**The pins are never load-bearing here.** A `--survey` mode in the test
runs a mutation over the sweep's family and reports which instances
reject it: dropping the pins was rejected on **0 of 199** firing
instances, against 13 of 248 on `Cumulative`. The flag's reverse row
turns the reason's two bounds straight into the pin by propagation, so
the closing RUP always finds it. They are emitted anyway, so that the
closing RUP is handed its facts rather than searching for them, and no
lane pins them. Dropping the pushed rectangle's energy is rejected on
53 of 199, but *not* on `ttef_lb`, where propagation closes the push
unaided; that lane runs on an instance the survey found.

On `examples/squares` the same three enumerations give identical trees
again; TTEF fires 47–335 times per instance, mostly in place of
edge-finding and time-table pushes, and moves proof size by −8% to +10%.

Optional rectangles take part in all three energetic rungs once
present; see the time-tabling rung's section above. Variable sizes on
either axis take part at their declared floor; see the next section.

### Variable sizes, at the declared floor (#984)

#### On the time axis

The three energetic rungs and `cumulative_projection` count a rectangle
whose time-axis size is a variable at the size's **declared** lower
bound, as 1D's energy rules count a variable duration (see "Variable
durations, at the declared floor"). Shrinking a rectangle cannot create
an overlap, so what holds of the shrunk rectangles holds of the real
ones. What is lost is the extra energy of a rectangle the search has
lengthened. The current lower bound would be stronger, but it is a
state fact, and the activity flags, window energies and flagged rows
are all cached at `Top` as model facts: a flag defined at a length the
state supplied would be neither.

The floor enters the proof in one place: each pair refutation under
the flagged row, where the before flag's row carries the size as a term.
A `Top` RUP `size ≥ floor`, cached per rectangle, cancels it. In
non-strict mode every variable size also brings a zero-size escape into
its pairs' clauses, pinned false the same way and also at `Top`. The pin
is needed: with two escapes in one pair, the pair clause's RUP does not
reach both, as route B found under a reason (above). The projection
hands its `Cumulative` the floor as a **constant** length, so nothing on
`Cumulative`'s side changes. A variable length there would need the
proof-only end a `Cumulative` pins a two-variable `after` through. A
rectangle declared from zero has no guaranteed extent and is left out.

Time-tabling (route B) is unchanged on this axis: it counts the current
lower bound under a reason, as it always has.

#### On the resource axis

The resource-axis size is the comparator network's duration, which
`add_task` and `add_optional_task` pin to a constant. So every rung,
time-tabling included, counts a variable one at its declared floor as
well, and the window `H` is taken from the floors' extents,
`max(ub(pos) + floor) − min(lb(pos))`. The same argument covers both:
each rectangle shrunk to its floor lies inside the real one, so the
shrunk rectangles are pairwise disjoint and inside that window whenever
the real ones are. Time-tabling cannot use the current lower bound
here, as it does on the time axis, because the rows the network adopts
are model rows with no room for a reason's literal.

The network reads the model's separation row, the forward half of
`before`, as `M·~flag + y − x ≥ duration(x)`. With a variable size the
row has a `−size` term where the constant was. Adding the `Top` line
`size ≥ floor` gives back exactly that form, with the floor as the
duration. So each direction is handed to the network already cancelled,
as a `Top` line cached per ordered pair (`separation_at_floor`), and
nothing inside `ComparatorNetwork` changes.

**The cancelled row is saturated, and the network is told the
coefficient it then carries.** The model's `M` was sized for the size's
whole declared range, so a height declared far past the window gives a
row whose `M` exceeds the network's guard coefficient, which is sized
for the window. `add_separation` refuses such a row, so time-tabling
threw with proofs on and not off. Fuzzing found this 57 times in about
3,000 seeds. Once the size is cancelled, the row needs no more than its
own degree: `floor` plus the coefficients of `x`'s bits, which is at
most `2·(2^width − 1)`, since the floor's extent lies inside the window.
Saturation caps `M` there. The network raises every row to its own
coefficient by adding the difference, so the coefficient it is told is
computed from the tracker's bit coefficients, `min(M, degree)`. The
`variable_height_*_wide_*` fixtures, with heights over `[h, h + 60]`,
throw without it.
The size's zero-size escape, in non-strict mode, is pinned at `Top` as
on the time axis. Route A's and the projection's pair clauses close by
RUP with that unit in the database. Route B's pair clause is built by
`pol` from the model's clause, so there the pin is added to the `pol`,
which cancels the escape term exactly.

#### Tests

The `variable_width_*` and `variable_height_*` fixtures in
`disjunctive_2d_relaxation_test` cover the two axes; every fixture has x
as its time axis. Every rung's own fixture runs with each size in turn a
variable over `[s, s + 2]`, strict and non-strict, and must fire as it
does with constants and not with the rule off. Time-tabling joins the
energetic rungs for the heights. An enumeration over positions and the
variable sizes per rung, one wider, must agree with brute force. With
proofs off, counting heights at their declared *maximum* instead makes
every one of the five height enumerations lose solutions.

Seven mutation lanes, each rejected where the floor is consumed:
- `skip_size_floor`, `projection_skip_size_floor` and
  `skip_floor_escape_pins` fail at the pair clause's RUP.
- `overload_skip_resource_floor` and `projection_skip_resource_floor`
  hand the network the uncancelled row, and fail at its optional
  separation.
- `skip_resource_floor` and `resource_skip_floor_escape_pins` fail
  inside the lemma through which route B's network consumes the
  separation.

**The sizes run two past the floor, not one.** A size over `[2, 3]` is
bits `b0 + 2·b1 ≥ 2`, from which unit propagation fixes `b1`. The floor
and both escapes are then implied at every RUP, and the time-axis
mutations all verify.

### `Cumulative`'s own propagator over each projection (#973)

`Disjunctive2DRules::cumulative_projection`, a
`std::optional<CumulativeRules>` and off by default, takes the other
route to the same place. It does not build one rung at a time out of the
flagged row. It installs `Cumulative`'s propagator, `propagate_cumulative`,
on each axis, over flags and rows this constraint supplies in the proof,
with whichever of `Cumulative`'s rules are asked for. Every rung
`Cumulative` has then comes with its certificate unchanged: time-tabling,
(OC)/(TTOC), the elastic and knapsack rungs, edge-finding, TTEF, energetic
edge-finding, and both forms of not-first / not-last.

The propagator wants two things: per-(task, time) `before` / `after` /
`active` flags, meaning what `per_time_before_says` and its two siblings
say, and one capacity row per time point, `Σ h_i · active_{i,t} ≤ H`, over
exactly those flags. Both are supplied the way a start-checkpoint
`Cumulative` supplies its own:

- **Flags.** Named in `define_proof_model`, under
  `ConstraintProofModelData<Cumulative>`'s keys at position `axis · n + i`.
  They are defined by `red`, on demand, by a definer that an install
  initialiser publishes.
- **Rows.** Derived on demand by one line family per axis (`projx` and
  `projy`), which the propagator reaches through
  `CumulativeInputs::capacity_row_family`. The deriver is route A's
  network over these flags, where route A used flags it minted itself,
  and it restates the network's endgame as exactly the row with an `ia`.

(See [`cumulative-proof-logging.md`](cumulative-proof-logging.md) for the
two fields this added to `CumulativeInputs`.)

**The one new step: from bits to order literals.** Route A's activity
flags were minted over order literals. `Cumulative`'s flags are reified
over the position's bits, so `before` is itself a PB constraint over
those bits, and the pair refutations speak order literals. Nothing
propagates from one PB constraint over a variable's bits to another. So
before the refutations, each row emits, for every member,
`~before + ~[x ≥ t + 1] ≥ 1` and `~after + ~[x < t − w + 1] ≥ 1`. Each
is the flag's forward half plus the literal's definition, saturated.
These are load-bearing: without them VeriPB rejects `area` and the
enumeration (the `projection_skip_bridge` lane).

**Why not through `install_derived_cumulative`, as #973 proposed.** The
issue wanted the derived-Cumulative machinery to learn a second kind of
donor. That machinery is for presolvers. A constraint can run the
propagator over its own `CumulativeInputs`, which were hoisted out of
`Cumulative` for exactly this. The derived path was also eager then: it
derived every row up front so that it could decline cleanly, which is the
wrong trade for a row that cannot decline and costs about `1.4 KB · n³`.
Since #1130 it derives a row per stretch between window edges at install
and the rest as they are cited.

### A projection as a presolver's donor (#973)

`CumulativeStrengthening`, `InferredDisjunctive` and `InferredCumulative`
derive a `Cumulative` in the proof from a donor's flags and rows. Each
projection is such a donor. The three presolvers take it as they take a
posted `Cumulative`, through `cumulative_donors`
([`donor_view.hh`](../gcs/constraints/cumulative/donor_view.hh)), so
they find, for instance, the clique of rectangles whose heights pairwise
overflow the strip.

- **Published, not recomputed.** A presolver sees the constraints as
  posted, never as prepared, and a `State` that initialisers may already
  have tightened. The projection's capacity is the window `prepare()` read
  off the declared bounds, and a presolver working it out again could get
  a narrower one than the rows say. So `install_propagators` publishes
  each axis with `publish_cumulative_donor`, into a slot of the solve's
  `Propagators`: members, flag positions, sizes at their floors, capacity
  and row family. It does so with proofs on or off, so a presolver draws
  the same inferences either way.
- **Keyed by row family too.** One `Disjunctive2D` is two donors under one
  `ConstraintID`, so a donor whose rows are cited is a
  `CumulativeDonorKey`: the ID and the family, `projx` or `projy`. A posted
  `Cumulative` is its ID and `cap`. The flags need only the ID, since the
  two axes' positions are distinct.
- **Indexed by flag position.** A donor's starts and view are indexed by
  the position its flags are keyed under, `axis · n + i`. The positions
  that are no task of this axis are holes: zero length, and neither usable
  nor set aside. So the presolvers' existing position arithmetic carries
  over unchanged.
- **There whether or not `cumulative_projection` is.** `prepare()` now
  resolves each projection whenever its window fits, and the flag and row
  families are published with it. They cost nothing until cited. The rule
  only says whether the projection's own propagator runs.

An optional projection is a donor like any other: every presolver carries
its presences into what it derives (#1136). With every presolver
off, proofs are byte-identical to before on the existing `Disjunctive2D`,
presolver and derived-constraint tests (376 proofs).
`disjunctive_2d_presolver_test` checks each presolver over projections
against brute force, with proofs on and off, and runs one mutation of
each over a projection's rows.

**Two things about `Cumulative`'s rules the fixtures had to allow for.**
Its overload check leaves out a task whose start is a {0, 1} variable,
so the rungs' `y_only` fixture is used one unit higher. And its
edge-finding runs inside the overload check's sweep, with TTEF a
strengthening of edge-finding: `edge_finding` needs `overload` on, and
`time_table_edge_finding` needs `edge_finding` on. With those set it
reaches the rungs' push fixtures' bounds exactly (3, 3, 4 and 2).

**What the sweep found in `Cumulative`.** The random sweep turns every
`Cumulative` rule on at once, which nothing in `Cumulative`'s own suite
did with proofs. Its fourth instance hit #1024: the elastic rungs threw
after an edge-finding push earlier in the same sweep. That is fixed in
#1025, and this branch carries the fix.

**Measured on `examples/squares`**, enumerating (`--all`), at `86caad24`
(re-measured for this table; #1261's re-audit had the same figures at
`0a5b4ec6`). Each cell gives recursions / proof size, and every proof
verifies (VeriPB 3.0.2, `--force-checked-deletion`). "Route A" is
`--relaxation --relaxation-overload --relaxation-ttef`: route B's
time-tabling plus the route A rungs. The two projection arms are
`--projection default` (time-tabling and (OC)/(TTOC)) and
`--projection all`.

| instance | pairwise | route B | route A | projection, default | projection, all |
|---|---|---|---|---|---|
| `area` (7×2 in 5×5) | 101,221 / 145 MB | 53 / 12.9 MB | 1 / 2.3 MB | 1 / 2.3 MB | 1 / 2.3 MB |
| 9×2 in 5×7 | 19.2M, no proof | 637 / 328 MB | 1 / 4.6 MB | 1 / 4.7 MB | 1 / 4.7 MB |
| 3,2,2,2,1⁴ in 5×5 (4,608 packings) | 40,189 / 34.6 MB | 10,485 / 630 MB | 10,485 / 545 MB | 10,485 / 61.1 MB | 10,485 / 48.7 MB |
| 3²,2⁴,1² in 6×6 | 11,313 / 7.6 MB | 225 / 35.7 MB | 225 / 36.9 MB | 225 / 9.9 MB | **13** / 4.2 MB |
| 3³,2³,1³ in 7×6 | 14,875 / 10.6 MB | 29 / 12.5 MB | 29 / 9.6 MB | 29 / 5.0 MB | 29 / 6.0 MB |

When this section was written (1be0a34b), the cells that differ were: the
enumeration's 40,297 / 34.7 MB pairwise and 10,513 recursions in every
other arm, at 751 MB, 546 MB, 62.3 MB and 43.2 MB; and on 6×6, route B's
64.6 MB, route A's 37.9 MB, and the projection's 265 / 10.4 MB by default
and 29 / 8.4 MB with every rule. #1261's re-audit traces the enumeration's
recursions (40,297 to 40,189 pairwise, 10,513 to 10,485 elsewhere), the
default projection's 265 to 225 and route B's proofs (751 to 630 MB, 64.6
to 35.7 MB) to #1276's wider pairwise test, which an audit prototype of it
reproduced. The full projection's 29 to 13 on 6×6 is #1292's: built just
before and just after it (039c0715 and ae6569f2), the full projection
gives 29 and 13, and the published rung below 225 and 57, with every other
rung unchanged. The remaining size changes were not separated.

Two things stand out. The projection's proofs are much smaller wherever
the relaxation fires a lot. Its rows are cached at Top and cited by
every rule, where route B derives a certificate per firing: 630 MB
against 49 MB on the enumeration (route A writes 545 MB). And with every rule on, the 6×6
instance's tree drops from 225 to 13. That is the first search the
energetic ladder has bought on this family, and most of it is the
**knapsack rung (KAOC)**: time-tabling and (OC)/(TTOC) give 225, adding
KAOC alone gives 29, adding the published not-first / not-last alone
gives 57, and elastic overload, edge-finding, TTEF, energetic
edge-finding and the window-energy not-first / not-last each give 225.
(When this section was written the default gave 265, KAOC 29, and every
other rung 241–265; the published rung's 57 arrived with #1292, which made
it ask about every Ω.) Edge-finding and TTEF alone bought none (above).

Tested by:
- **Fixtures.** `sharp` by time-tabling alone, `area` by the overload
  check, `y_only` on the second axis, the four push fixtures each with a
  control one rule down, and three enumerations with every rule on.
- **The sweep lane.** 16 instances alternating the two dense families,
  every rule on; offline, 200 instances all verify and all agree with
  brute force.
- **Three mutation lanes.** The row claimed one unit too strong, the
  bridges dropped, and the refutations dropped.
- **`squares_projection`.**
- **Proofs on and off.** The search trees are identical.

Same members as route A, optional rectangles and variable sizes
included (above). A variable size on either axis is projected as its
floor, a constant length or height.

## Reusable ideas

[`cumulative-proof-logging.md`](cumulative-proof-logging.md) ends with
reusable patterns for time-indexed proofs. The disjunctive rewrite
adds a complementary one:

**Justify directly against the declarative encoding.** When the
propagator's inference is expressible as a statement about the
encoding's own reified constraints (here: every `h = 1`, `c = 1`
time-table inference is a two-task ordering statement), skip the
propagator-vocabulary scaffolding entirely: pol the encoding's
reification halves with the operands' bound-literal definition rows so
the integer terms cancel, and let the closing reason-wrapped RUP
unit-propagate over flags and order literals only. The justifications
become search-state-local (all `ProofLevel::Temporary`; nothing
accumulates at `Top` beyond the order-literal atoms every proof mints
anyway), duration-magnitude invariant, and — because hint-free RUP
costs `O(live database)` — everything *else* in the proof verifies
faster too, since no scaffolding sits in the live database.

Cumulative proper genuinely needs its time-indexed `C_t` occupancy
sums — heights make the profile argument irreducibly time-indexed —
which is why this document no longer shares machinery with it: the
right framing is that `Disjunctive` stops inheriting cumulative's
proof *strategy* along with its parameters.

## Open follow-ups

The standard suite's remaining rungs are tracked by #729. What each
would take from *this* encoding:

- ~~**The set-based form of detectable precedences**~~ — done, #754,
  and its own section above. It was listed here as the same obstacle as
  the overload check: an energy statement about a set rather than a
  variation on the pairwise proof. It did not need the overload check's
  machinery in the end — #757's derived window certifies it, in both
  orientations.
- ~~**An overload check** (#730)~~ — done, #737–#741, and
  ~~**edge-finding** (#733)~~ — done, #751. Kept here in outline because
  the shape of the obstacle is what the two sections above are answers
  to; the overload check's own section has what was built. The
  conclusion,
  `Σ_{i∈Ω} p_i > lct(Ω) − est(Ω)`, is already in this document's
  vocabulary; the derivation is the problem, and giving `Disjunctive`
  per-time `active_{i,t}` flags to reach it would reintroduce exactly
  the scaffolding #495 removed. #730 records a machine-checked
  construction that avoids them — a proof-only comparator network over
  bit-encoded wires — verified for `k = 3 … 8` at equal durations, and
  a refutation rather than a propagator so far.
- ~~**Not-first / not-last** (#752)~~ — done, and its own section
  above. It did inherit #746's weakening, deliberately: the guarded row
  is what the detection may use, and at capacity one that turns out to
  cost more than it does on `Cumulative`, since the negation range
  straddles the hump. What the published unary rule detects instead, and
  whether the pairwise encoding can certify *that*, is #757.
- **A span-flat certificate for the relaxation's energetic rungs.**
  Their proofs are linear in the window's span, and the only answer
  so far is to decline wide windows (`relaxation_max_span`, #1098).
  The one improvement in sight would slice along the resource axis
  where that is narrower, costing `min(span, H)` rather than `span`. It
  needs
  optional tasks over a per-firing window, and the quadratic
  constants that gate the other axis would still bite.
- **A frontend route to optional rectangles.** The constraint takes
  them (#974, above) and `.scp` names them, but neither MiniZinc nor
  XCSP3 reaches the optional 2D form: there is no `fzn_diffn_opt` to
  bind, and XCSP3 still raises an unsupported error. Nothing asks for
  it yet, and the API and `.scp` routes are what the proof-logging
  claim rests on.
- **Conditional pruning for an undecided task.** Its own bounds are
  never pruned, because there is no conditional-bounds store and an
  unconditional prune would be unsound if the task turns out absent.
  The same applies to a precedence conditional on a presence, which
  would need the presence literals *inside* the pols rather than only
  in the reason. Both are real propagation left on the table, and
  `Cumulative` leaves the same amount for the same reason.

<!-- vim: set tw=72 spell spelllang=en : -->
