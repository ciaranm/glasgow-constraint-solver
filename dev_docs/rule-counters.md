# Per-rule firing counters

`GCS_SCHEDULING_RULE_STATS=1` makes `Cumulative`, `Disjunctive` and
`Disjunctive2D` print, at exit, one line per propagation rule:

```
$ GCS_SCHEDULING_RULE_STATS=1 ./build/rcpsp --size 12 --seed 3 \
      --machine-fraction 0.8 --machine disjunctive --disjunctive-edge-finding
disjunctive_edge_finding_lb: calls=500 firings=370 already_true=21346 contradictions=0
disjunctive_edge_finding_ub: calls=500 firings=412 already_true=5754 contradictions=0
...
```

Written for the certified-scheduling paper (#729), where nearly every rule is
off by default and the reason is always a measurement.

## The four numbers

- **`calls`** — how many times the rule's sweep ran. A rule that is switched on
  is paid for here whether or not anything comes of it, which is why several of
  these are off by default.

- **`firings`** — how many times it moved a bound. This is *work done*: an
  inference that was not already true, that the solver had to justify, and that
  a proof has lines for.

- **`already_true`** — how many candidates it passed over because the conclusion
  it was about to draw already held.

- **`contradictions`** — how many times it proved the node infeasible.

## `already_true` is not a detection count, except where it is

Every rule tests the live bound and evaluates its own condition, and **which of
those two it does first differs between the encodings**, because they differ in
which is cheaper. That decides what `already_true` means:

| | order | so `firings + already_true` is |
|---|---|---|
| `Disjunctive` edge-finding | condition, then live bound | a **detection count** |
| `Disjunctive2D` pair pushes and relaxation edge-finding | condition, then live bound | a **detection count** |
| everything else | live bound, then condition | a **candidate count** |

For the candidate rows, whether the rule's condition would *also* have held for
a skipped candidate is not evaluated and the number does not say. Getting a true
detection count everywhere would mean evaluating each condition for candidates
the rule currently skips — the expensive half of the sweep — and every solve
would pay for a number only a measurement wants.

`Disjunctive2D`'s `relaxation_time_table_*` rows always read zero here: that scan
looks only at times the live bound has not cleared, so it never reaches a
conclusion that already holds.

Every rule that can skip a candidate counts it, including the time-table
pushes, so `already_true = 0` on a row with firings means *measured* zero and
not "no counter here". A row with contradictions and no calls, or firings and no
counter, is a wiring bug.

**This is the trap to avoid when quoting them.** A firing count from a
standalone simulation of a rule (`~/claude/tmp/nfnl-746/survey.py` and friends)
counts detections on random draws; `firings` here counts bound moves on a
benchmark instance. They are not two halves of one measurement, however natural
it is to put them in one sentence. Say which is which.

## They do not change the search

The increments are unconditional adds on a vector element — no environment
lookup, no map, no atomic, no lock — and the environment variable is read once,
at exit, to decide whether to print. Nothing here changes what is propagated.
That the change was inert is checked by proof identity: `rcpsp --size 12 --seed
3 --max-lag-density 0.3 --prove` and the `--unary disjunctive` lane both produce
an `.opb` and a `.pbp` byte-identical to the ones the parent commit produces.
Worth repeating on any change to a counted rule --- stash, rebuild, regenerate,
`cmp`.

That check cannot be a ctest, because there is no build without the counters to
compare against: the increments are unconditional and the environment variable
only decides whether to print. What the two ctest lanes assert instead is that a
rule switched off reports four zeroes and the same rule switched on reports
firings, which is what pins each counter to the rule it is named after.

**The counts are not portable.** They are stable for a given build, but macOS and
ubuntu-24.04 each produce different figures from this machine --- and so does the
plain recursion count of the same instance. So exact figures belong in comments
and in a sweep's output, never in an assertion, and a table of them has to say
which build produced it.

So a counter run and a timing run are the same run, and the numbers can be read
off the same sweep that produces the recursion counts.

**Nor are they portable across timeouts, and that bites on one machine.** A run
that times out goes on counting for as long as it is allowed to, so a sum over a
family is dominated by the runs that never finished. Over `data_bl` under
`--cumulative-not-first-not-last`, the two runs of forty that timed out at 600 s
carry 55% of `not_first`'s `already_true` total; over `data_pack`, where almost
nothing closes, the unclosed share is 97-99%. A closed run's counters are a
property of a finished search --- `Bl2001` reports the same counters at a
60 s and a 600 s timeout --- so sum over closed runs, and say how much was left
out.

## What they are for

Two questions a recursion count cannot answer.

**Is this rule earning its sweep?** `calls` against `firings` prices the rule
directly. A rule with millions of calls and a handful of firings is paying for a
scan it does not use, which is the argument for leaving it off by default —
and, unlike a recursion ratio, it does not need a control arm to be read.

**How much of its reach is redundant?** `already_true` against `firings` says
how much of what the rule detects some other rule (or an earlier pass of this
one) already had. On the instance above, edge-finding's lb half passes over
21346 candidates to make 370 pushes and its ub half passes over 5754 to make
412: the two halves do very different amounts of redundant work, which is
invisible in a recursion count and is why the halves have a row each.

## Reading them off a sweep

`tools/scheduling_sweep.py` collects these alongside the search shape, one JSONL
row per (instance, arm), and because they are inert it is the same run that
gives the recursion count. See `tools/README.md`.

## Adding a rule

`gcs/constraints/innards/rule_counters.hh`. Add an entry to the constraint's
`enum`, a name in the same position in the `RuleInstrumentation` construction,
and increment at the inference site. Count `already_true` wherever the rule
skips a candidate for having nothing to do; count `firings` immediately before
the `inference.infer_*` call, not after the condition, so that a `continue`
added later between them cannot silently decouple the two.

A rule with no switch of its own — the mandatory-overlap conflict, the strict
zero-length escape — still gets a `calls` count where its scan begins, so that a
row with contradictions and no calls always means a wiring bug rather than a
rule that has no sweep.

## Which rules

`Cumulative`: `time_table_lb`, `time_table_ub`, `time_table_overflow`,
`presence`, `time_table_height`, `overload`, `overload_elastic`,
`overload_knapsack`, `edge_finding_lb`, `edge_finding_ub`, `not_first`,
`not_last`.

`Disjunctive`: `mandatory_overlap`, `time_table_lb`, `time_table_ub`,
`presence`, `detectable_precedences_lb`, `detectable_precedences_ub`,
`edge_finding_lb`, `edge_finding_ub`, `not_first`, `not_last`, `overload`,
`zero_length_escape`.

`Disjunctive2D`: `pair_overlap`, `pair_presence`, `pair_push_lb`,
`pair_push_ub`, `relaxation_overflow`, `relaxation_time_table_lb`,
`relaxation_time_table_ub`, `relaxation_overload`, `relaxation_edge_finding_lb`,
`relaxation_edge_finding_ub`, `relaxation_time_table_edge_finding_lb`,
`relaxation_time_table_edge_finding_ub`, `zero_area_escape`. The two time axes
share a row. Its time-table edge-finding has rows of its own because it can be
live beside edge-finding: a push counts as the time-table rule's exactly when
some rectangle outside the window contributes its mandatory part, as the proof
comment says. A projection run by `Cumulative`'s propagator is counted under
`Cumulative`'s rows.

Labelled by rule *family* and direction, not by strengthening: TTEF and the
energetic accounting share edge-finding's call site, and the published
not-first / not-last shares the window-energy one, because a strengthening
changes what a rule detects rather than where it infers. Only one arm of a
family can be live in a run, so which arm a row belongs to is settled by the
run's own flags.

The elastic overload rungs are the exception, and get rows of their own
(#1236). They are strengthenings of the overload check, but not arms of it: they
run beside (TTOC) in the same sweep, are tried only on windows (TTOC) has
declined, and have a certificate and a contradiction of their own. A conflict
one of them finds is often one (TTOC) would have found on a later window, so
counted under nothing it simply disappeared from `overload`'s figure. Now
`overload` counts (TTOC)'s conflicts, `overload_elastic` the horizontally
elastic rung's (TTHE-OC) and `overload_knapsack` those that needed the knapsack
cap (KAOC), split exactly as the proof comment's `rule=ttheoc` / `rule=kaoc` is.
Each rung's `calls` counts the sweeps it was on for; `overload_knapsack`'s stays
at zero when the capacity is past the knapsack's limit, since the rung is then
off.

The halves are separate because measuring one half of a symmetric rule and
doubling has been wrong here before: on `Cumulative` the two came out at 2.2%
and 51%.

## Not to be confused with

`GCS_DISJUNCTIVE_OVERLOAD_STATS`, which is still there and still separate. That
one measures what an overload *certificate* costs — bridge lines derived against
reused, window sizes, declined windows — for #730. This measures what a rule is
worth. Different question, different lifetime.
