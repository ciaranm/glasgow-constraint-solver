# Counting: `Count`, `Among`, `NValue` and `GlobalCardinality`

> **Maturity** production ·
> **Audited** 2026-09-23 at `347e2f8c`; #1030 merged the same day, and the
> document describes the code it leaves. Checked again 2026-09-25 at
> `61112ed0`: since #1030 nothing in the family has changed but
> `recover_am1`'s comments (#1089). Re-audited 2026-09-26 at `c9ceea25` for
> #1109. Re-audited 2026-10-08 at `0a5b4ec6` for #1187, #1196, #1199, #1205
> and #1208 ·
> **Open issues** filed by this audit: #1028 (`GlobalCardinality`'s default
> arm), #1029 (`Count` on a constant value of interest). Its wrong answer, #1026
> (at `GAC` on an unsorted open cover), is fixed by #1030. Filed since and open:
> #1193 (workflow 2 only: `GlobalCardinality`'s Hall `pol`s and `Among`'s `pol`s
> over its sum row fail cake's chain on a {0,1} variable with both its values in
> the set). **Fixed since the audit**: #1053 (`NValue`'s count-only wakes and
> its idempotence), filed by review; #1046 (`GlobalCardinality` proofs aborted
> or were rejected when its array held a constant), filed by the `inverse`
> audit; #1191 and #1197 (`GlobalCardinality` proofs rejected under aliasing),
> #1200 (a view registered by a constraint posted later; `GlobalCardinality` and
> `Among`) and #1201 (`Count` proofs rejected under aliasing); and, both found
> by a random sweep of `Among` after #1205, #1304 (`Count` with `n` and `y` one
> variable could lose solutions, proofs off too; fixed by #1364) and #1308
> (`Among` with `n` among the positions over a definition range wider than 100
> values: VeriPB could reject the proof; fixed by #1365). See [Re-audit,
> 2026-09-26](#re-audit-2026-09-26) and [Re-audit,
> 2026-10-08](#re-audit-2026-10-08). Already open and touching this family: #843
> (`NValue`'s encoding is per value), #876 (the `GAC` arm has no large-domain
> row), #944 (Hall
> proofs cost values × variables²), #868 (cross-solver). More to file from [Next
> steps](#next-steps). Tracked under #871.

### Re-audit, 2026-09-26

One fix to this family has merged since the audit. This pass brings the text
into line with it at `c9ceea25`.

| Issue | Fixed by | What changed here |
|---|---|---|
| #1053, `NValue`'s count-only wakes and its idempotence | #1109 | `n` moves from `on_bounds` to `scope_only`, with the hole sensitivity declared as the array, and a successful run returns `EnableButIdempotent`; the [propagator inventory](#propagator-inventory), its idempotence and holes paragraphs, [Robustness and limits](#robustness-and-limits), [Tests](#tests), a labelled paragraph of #1109's own figures under [CPU performance](#cpu-performance), and [Next steps](#next-steps) item 4 |

No rule, derivation or encoding changed, though proof line order can move
between rounds under the claim. `Among` and the other propagators are
untouched. **No figure was re-measured in this pass**: every figure in the
document predates this pass, and #1109's own figures are quoted separately,
labelled as its.

### Re-audit, 2026-10-08

Five fixes to proof bugs in this family have merged since the last pass, none
of them for an issue this audit filed. This pass brings the text into line with
them at `0a5b4ec6`.

| Issue | Fixed by | What changed here |
|---|---|---|
| #1046, a constant in `GlobalCardinality`'s array: the capacity side's at-least-one aborted, the demand side's at-most-one could write a bare `0 ≥ 1` | #1187 (2026-10-02) | both arms leave constants out of the Hall and flow `pol`s, and pass `recover_am1` negated atoms `x ≠ v`, the one convention its header now documents: [Variable kinds and views](#variable-kinds-and-views), the [catalogue preamble](#inference-catalogue) and the Proof technique, Proof size and Gaps of rules 20–30, [Tests](#tests), [Proof-logging gaps](#proof-logging-gaps), [Known limitations](#known-limitations), [Next steps](#next-steps) item 1 |
| #1191, `GlobalCardinality` with a variable and a view of it in the array, or a count among the variables (the magic sequence, which MiniZinc reaches): the Hall justifications ran, and their lazy reasons were materialised, after their own push | #1196 (2026-10-02) | the seven pushing Hall and flow sites go through `infer_hall_before_push` (`global_cardinality/justify.hh:43`), a one-literal `infer_all` with a reason built before the push: [Proof-time state](#proof-time-state), the reasons table under [Interval efficiency](#interval-efficiency), the Reason fields of rules 20–30, [Tests](#tests), [Next steps](#next-steps) item 7 |
| #1197, a count that is a view of an array variable, with another view of it in the array | #1199 (2026-10-02) | it registered view counts before writing any row; #1208 removed that loop again as redundant, so nothing of #1199's code is left at `0a5b4ec6` but its tests ([Tests](#tests)) |
| #1200, a view position registered by a constraint posted later: the rows and the proof spelled it differently (`GlobalCardinality` and `Among`, and `BinPacking` outside this family) | #1208 (2026-10-03) | a view is registered as soon as any model row names it, literal or integer term; a view first seen during proof logging still never is (`dev_docs/view-proof-logging.md`): [Variable kinds and views](#variable-kinds-and-views), [Tests](#tests) |
| #1201, `Count` with `how_many` the value of interest, or either among the positions: the justifications ran after their own push | #1205 (2026-10-03) | the five explicit pushing sites go through `infer_before_push_or_stop` (`count.cc:67`), a one-literal `infer_all` when a proof is being written: [Semantics](#semantics), [Self-disabling](#propagator-inventory), [Proof-time state](#proof-time-state), [Robustness and limits](#robustness-and-limits), [Tests](#tests), [Next steps](#next-steps) item 7 |

The third of the "three things to know" below now summarises the five bugs,
and [Proof-logging gaps](#proof-logging-gaps) lists them. No rule, family
encoding or propagation strength changed, and with proofs off #1196 and #1205
leave search unchanged (their PRs compared solutions, recursions, failures and
propagations). #1193, found by #1187's review and still open, is recorded under
[Cake conformity](#cake-conformity). One other commit touched the family's
code: `3435a4e1` (#1117, #1168, #1188) refuses `Among`'s and
`GlobalCardinality`'s values outside the bounded integer range at construction,
recorded under [Semantics](#semantics) and otherwise not re-audited here.

**Corrected from review**, not from a fix:

- [Proof-time state](#proof-time-state) said that at `AssertionLevel::Off` a
  justification's steps are emitted before any literal of the inference is
  applied. That holds only for `infer_all`. The single-literal `infer` pushes
  first and justifies after, at `347e2f8c` as now (the `Literal` overload,
  `inference_tracker.hh:256` at `347e2f8c`, `:278` now), and #1191 and #1201 were that path.
  `dev_docs/constraints.md:568` now states the rule for both paths.
- The same paragraph said every explicit rule of `Among` reads the state.
  Rules 10 and 12 do not (`among.cc:218-228`, `:332-363`).
- The reasons table under [Interval efficiency](#interval-efficiency), and
  rule 1, called `Count`'s and `NValue`'s `generic_reason` lazy. With a proof
  being written it is materialised before each push (`snapshot_reason`,
  `inference_tracker.hh:103-127`), as it was at `347e2f8c`; it is never
  materialised with proofs off.

**What was measured again.** At `0a5b4ec6`, on fataepyc-10: the
`frequency_square 12 --all` proof table under [Proof
performance](#proof-performance), whose OPB rows, proof lines, `rup` / `pol`
/ `del` counts, recursions and solutions, and `inferences`-level line and
assertion counts are all identical to `347e2f8c`'s, with sizes and VeriPB times
re-taken; and the five family test binaries, run directly at seed 1 with the
build's default caps, plain, and `count_test`, `among_test` and `n_value_test`
also under `--view-position=mixed` with and without
`--late-view-registration`, every proof verifying. **Nothing else was
re-run.** Every other figure, the CPU tables, the corpus survey, the rule
counters, the runtime-cap counts and the test-lane proof sizes included, is
still from `347e2f8c` or from the PR it is attributed to. The test-lane
figures describe the lanes as they were then: all but `among_test` have gained
rows since.

Four constraints that count occurrences of values in an array. `Count` counts one
value, which may be a variable. `Among` counts membership in a fixed set.
`NValue` counts distinct values. `GlobalCardinality` counts every value of a
fixed cover at once, with bounds consistent and generalised arc consistent arms
and an optional closed restriction. The family list grouped them as a *candidate
merge*. They share no propagation code and have four different encodings, so they
stay four classes. They are documented together because they answer the same
question, and because the most useful finding here is about how they relate. See
[Relation to other families](#relation-to-other-families).

Three things to know before touching it.

- **The constraint the models use is `Count` with a constant value.** Of 1,816
  `Count` posts across one instance of each of 298 MiniZinc Challenge models,
  1,464 have a constant value of interest; the other 352 are all in four models.
  `Among` appears in none. On that shape `Count` propagates exactly as a
  one-value `GlobalCardinality`: the same solutions in the same order as far as
  each run got, and the same node counts on the two models that finish. It is
  slower than the GCC at its default level on eight of the nine models measured.
  That is #1029, and the decision (Ciaran, 2026-09-23) is to make `Count`
  faster, not to rewrite it into another constraint in a front end.
- **`GlobalCardinality`'s default arm is the slower one on covers of several
  values.** `consistency::BC` searches for Hall intervals over every contiguous
  pair of cover values, every call. Over such covers it is up to 235 times
  slower than `consistency::GAC` on the instances measured, and about level on
  the rest. On a **one-value** cover, which has no pair to search, it is the
  other way round: `BC` explores 1.4 to 13 times as many nodes in the same time
  as `GAC`. `BC`'s proofs have about an eighth as many lines on the one
  instance measured with the same search. The default is #1028.
- **Five proof bugs were found after this audit, all at shapes its tests did
  not post, and all are fixed.** A constant mixed into `GlobalCardinality`'s
  array (#1046 → #1187); a variable and a view of it, or a count that is one of
  the variables, in `GlobalCardinality` (#1191 → #1196, #1197 → #1199); a view
  registered by a constraint posted later (#1200 → #1208); and `Count` with
  `how_many` the value of interest or either among the positions (#1201 →
  #1205). MiniZinc reaches #1046, #1201 and #1191's magic sequence. #1191
  and #1201 were one shape, a justification that reads the state running after
  its own push; #1197 and #1200 were a view spelled two ways in one proof.
  This audit's own wrong answer, solutions lost at `GAC` on an open constraint
  whose cover was not ascending (#1026), is fixed by #1030. Two more bugs,
  found since by a random sweep of `Among`, are fixed: `Count` with `n` and `y`
  one variable could lose solutions, with proofs off too (#1304 → #1364), and
  `Among` with `n` among its positions over a definition range wider than 100
  values could write proofs VeriPB rejected (#1308 → #1365).

## What it is

### Semantics

- **`Count(vars, y, n)`** — `n = |{i : vars[i] = y}|`. `y` may be a variable.
  Empty `vars` forces `n = 0`. `y` may also appear in `vars`, directly or as a
  view, and `n` may be `y` itself or one of the positions. Proofs over those
  shapes could be rejected until #1205 (#1201). Since then `count_test` posts
  `y` among the positions, `n` among the positions, and `n` as `y` or as a view
  of it, but not `y` among the positions through a view (see [Tests](#tests)).
  With `n` and `y` one variable, `Count` could also lose solutions, with proofs
  off too, until #1364 (#1304; see [Rule: count-array](#rule-count-array)).
- **`Among(vars, S, n)`** — `n = |{i : vars[i] ∈ S}|`, `S` a set of constants.
  The constructor sorts `S` and removes duplicates, and since `3435a4e1`
  refuses a value outside the bounded integer range with `IntegerOverflow`
  (`among.cc:83`; `dev_docs/integer-ranges.md`). An empty `S`, or empty
  `vars`, forces `n = 0`.
- **`NValue(n, vars)`** — `n = |{vars[i]}|`, the number of distinct values
  taken. Empty `vars` forces `n = 0`. Note the argument order: `n` comes
  first, unlike the other three.
- **`GlobalCardinality(vars, values, counts)`** — for each `j`,
  `counts[j] = |{i : vars[i] = values[j]}|`. With `.with_closed()`, every
  variable must also take a cover value. Values outside the cover are free
  otherwise. The cover must be pairwise distinct and the two lists the same
  length; the constructor throws otherwise (#922), and, since `3435a4e1`, on a
  cover value outside the bounded integer range (`global_cardinality.cc:74`).
  Front ends whose input may repeat a value call `fold_repeated_cover_values()`
  first and post the `Equals` it returns. The constructor sorts the cover, and
  the counts with it, for both arms (#1030; at `347e2f8c` only `clone()` sorted
  it, and only under `BC`). Empty `vars` makes every count zero. An empty cover
  is no constraint at all when open, and when closed it makes any non-empty
  `vars` unsatisfiable.

### Concrete constraints and frontend coverage

| C++ class | MiniZinc / FlatZinc | XCSP3 | CPMpy | SCP `s_expr` | Notes |
|---|---|---|---|---|---|
| `Count` | ✓ `fzn_count_eq`; `decompose` for the other five `count_*` and for `at_least`, `at_most`, `exactly`[^mzncount] | ✓ `count` with one value; `atMost`, `atLeast`, `exactly` with a constant or a variable count[^xcount] | ? | ✓ `count` | |
| `Among` | ✓ `fzn_among` | ✓ `among`; `count` with several values[^xcount] | ? | ✓ `among` | appears in no corpus model |
| `NValue` | ✓ `fzn_nvalue` | ✓ `nValues`, without `except`[^xnv] | ? | ✓ `nvalue` | |
| `GlobalCardinality` | ✓ `fzn_global_cardinality`, `_closed`, `_low_up`, `_low_up_closed`[^mzngcc] | ✓ `cardinality`, constant cover; occurrences constant, variable or interval[^xgcc] | ? | ✓ one of four names, recording the level and the closed flag | the level is not selectable from either front end |

[^mzncount]: Each `fzn_count_{leq,geq,lt,gt,neq}` in `minizinc/mznlib/`
    introduces `z ∈ 0..length(x)`, posts `glasgow_count_eq(x, y, z)` and
    compares `z` with `c`; `fzn_at_least_int` and `fzn_at_most_int` do the
    same with `v` and `n`, and `fzn_exactly_int` posts `glasgow_count_eq`
    directly. The directions were checked against the standard library's
    documentation: `count_leq(x, y, c)` means `c ≤ count`, so it posts `z ≥ c`.

[^xcount]: The binding posts `Count` with a constant value when `<count>` has
    one value, and `Among` when it has several; `apply_count_condition` then
    applies the condition to a fresh count variable. The parser pre-dispatches
    `atMost`, `atLeast`, `exactlyK` and `among` to their own callbacks, which
    post `Count` or `Among` over a count in `[0, k]`, `[k, |vars|]`, or pinned
    to `k` for `exactlyK` and `among`. `<count>` over variable
    values is not overridden, so it is the base class's `unsupported`.

[^xnv]: `nValues` posts `NValue` over a fresh count variable in `[1, |vars|]`.
    Over an empty list that domain is empty, where `NValue` of nothing is 0.
    Whether the parser can produce an empty list was not checked; see [Known
    limitations](#known-limitations).

[^mzngcc]: The `low_up` forms give each cover value a fresh count variable in
    `lbound[i]..ubound[i]` and reuse the counts form. The glue copies the cover
    before folding repeats out of it, because `arg_as_array_of_integer` hands
    back a pointer into the model's shared constant arrays.

[^xgcc]: `post_gcc` folds repeated cover values and posts `Equals` for each
    fold.

`gcspy` binds `Count` (`post_count`), `GlobalCardinality` (with the closed
flag, folding repeats) and `NValue`. `Among` has no binding. Whether the CPMpy
side reaches any of them was not checked.

### Options

`Count`, `Among` and `NValue` have none.

**`GlobalCardinality::with_consistency()`** takes
`GlobalCardinalityConsistency = std::variant<consistency::BC, consistency::GAC>`,
which is the closed list. The default is `consistency::BC`, and no front end
changes it. `examples/frequency_square` takes `--consistency bc|gac`, defaulting
to `gac`, and is the only in-tree caller that asks for `GAC`, apart from
`scp_reader.cc` re-posting a `gac…` term, which posts the cover in the order
the term records.

- `consistency::BC` installs `propagate_bounds_global_cardinality`: the
  per-value rules (16–19) and the Hall interval rules over contiguous runs of
  the sorted cover (20–25).
- `consistency::GAC` installs `propagate_gac_global_cardinality`: rules 16 and
  17, then Régin's flow network (rules 26–30). It is arc consistent on `vars`
  **relative to the counts' bounds**, never their holes, because full GAC over
  count domains with holes is NP-hard (#413; the comment in
  `gac_global_cardinality_test.cc` says why, and that test checks `vars` at
  bounds consistency for that reason).

Neither tag is a policy, and the family offers neither `consistency::Auto` nor
`consistency::Dynamic`. The level changes the propagation and the proof strategy
and never the OPB model; the `.scp` term's name records it
(`boundsglobalcardinality`, `gacglobalcardinality`, each with a `closed` suffix
when closed), because `cake_pb_cp`'s parser and `scp_reader.cc` expect it.

**`GlobalCardinality::with_closed()`** does change the model. It adds one row per
variable (see [OPB encoding](#opb-encoding)) and installs a propagator of its
own. That is right: closed is a different constraint, not a strategy.

### Variable kinds and views

Every position of every class takes any `IntegerVariableID`: plain variables,
constants and views. The proof handles views, because every rule speaks in
`var == v`, `var != v`, bound and range literals, all of which a view has, and
the encodings name only `var == v` atoms and order atoms. The view lanes
`count_constraint_view_mixed`, `among_constraint_view_mixed` and
`n_value_constraint_view_mixed` post mixed views and verify their proofs, and
since #1208 each has a `_view_mixed_late` twin that registers every view after
the constraint. `GlobalCardinality` has no `_view_mixed` lane. At the audit its
only evidence over views was a differential with repeated variables, offset
views and negated views in the scope (see [Tests](#tests)), which found nothing
wrong. Both GCC tests now post aliased views and counts directly.

Three proof bugs over views and aliasing were found after the audit, and all
are fixed. The answers were right in each; only the proofs were rejected.

- **A variable and a view of it in `GlobalCardinality`'s array, or a count
  that is one of the variables** (#1191, fixed by #1196). The pushing Hall and
  flow rules (20, 21, 23, 25, 28, 29, 30) went through the single-literal
  `infer`, which pushed the literal and then ran the `pol` and materialised the
  lazy reason, both against the moved state. The magic sequence
  `global_cardinality(s, 0..n−1, s)` reaches it from MiniZinc. They now go
  through `infer_hall_before_push`; see [Proof-time
  state](#proof-time-state).
- **A count that is a view of an array variable, with another view of it in
  the array** (#1197, fixed by #1199). The rows written before the count's own
  row spelled the view through the underlying variable, and the later ones over
  its own bit vector.
- **A view position that a constraint posted later registers** (#1200, fixed
  by #1208). The same two spellings, across constraints: `GlobalCardinality`'s
  and `Among`'s rows name only a view's eq atoms, which did not register it.
  #1208 registers a view as soon as any model row names it, literal or integer
  term. That made #1199's local registration redundant, and #1208 removed it.

`Count` had the first shape's twin with no view needed (#1201, fixed by #1205):
see [Proof-time state](#proof-time-state).

A family whose facts are all `==`, `!=`, bounds and ranges is outside #882's view
problem by construction: every literal it states is one a view has.

**Constants in `GlobalCardinality`'s array broke its proofs until #1187**
(#1046), found after this audit by the `inverse` one. With proofs off the
answers were right. With proofs on there were two faults, at both levels, each
only when a Hall or flow justification involved the constant:

- The capacity-side justifications (rules 20, 22, 23, 26 and 28) asked the
  names tracker for each confined variable's at-least-one, and the tracker's
  case for a constant throws `UnimplementedException`, so the solve aborted.
- The demand-side justifications (rules 21, 24, 25, 27, 29 and 30) built their
  at-most-ones with `recover_am1` over **positive** atoms `X_i = v`. The
  helper's #171 shortcut assumes negated ones: it treats two falsified atoms as
  a violated at-most-one and writes `0 ≥ 1` as a RUP. Over a constant, every
  atom but the constant's own value is false, so with three or more values in
  the set it wrote a bare `rup >= 1;`, which VeriPB rejected. #1046's sweep saw
  rejections only at `BC`. With the abort fixed, #1187's sweep also found
  rejections at `GAC`.

**Since #1187, both arms leave constants out of those `pol`s altogether**
(`global_cardinality/justify.cc:55`, `:96`; `bounds_global_cardinality.cc:247`,
`:320`, `:347`, `:403`). A constant adds a fixed 0 or 1 to each count row, which
our OPB folds into the right-hand side, so it has no term for an at-least-one or
at-most-one to cancel. `confined_count` and `potential_count` still count it.
And GCC now passes `recover_am1` negated atoms `x ≠ v` (`justify.cc:102`;
`bounds_global_cardinality.cc:347`, `:407`), the one convention the helper's
header documents (`innards/recover_am1.hh:12-15`). `Among` already left
constants out of its at-least-ones and passed negated atoms, which make its
root at-most-ones over a constant sound; `Count` and `NValue` call neither. At
the audit, the family's tests put constants only in rows where every variable
is a constant, which are decided at the root without a Hall justification, and
that is how the audit missed it; both GCC tests now mix them (see
[Tests](#tests)).

### Reification

`None.` There is no reified form of any of the four. MiniZinc's `*_reif` forms
fall through to the standard library's decompositions, and none of the four is
listed with a reified binding in `minizinc/mznlib/`. Nobody has asked for one.
No constructor takes a literal either, so the range-literal limitation that
other families' conditions hit with proofs on (#1225; #310 is the encoding
fix) cannot reach this one.

### Relation to other families

**Into this family.** The MiniZinc `count_*`, `at_least`, `at_most` and
`exactly` predicates decompose into `Count` plus a comparison. XCSP3's
`atMost`, `atLeast`, `exactlyK`, `among`, `count`, `nValues` and `cardinality`
all land here.

**Child constraints.** None. `GlobalCardinality` used to post an `In` per
variable for the closed restriction; since `76c8eeab` it emits the rows and runs
the propagator itself.

**Shared code.** `recover_am1` (`constraints/innards/`) is called only by this
family: `Among`'s root initialiser and both `GlobalCardinality` arms' demand
pols. At the audit `Inverse` called it too; #1089 made `Inverse`'s at-most-ones
lazy, and it no longer does. `all_different`, `disjunctive`, `min_distance`,
`regular`, `sort`, `subcircuit` and the `inferred_disjunctive` presolver fold
their at-most-ones with a different helper, `recover_am1_from_pairs`
(`innards/proofs/am1_from_pairs.hh`), over members with no shared variable.
Both callers pass `recover_am1` one variable's negated atoms `x ≠ v`, GCC since
#1187, and it is one `cases` line over them, which needs no pairwise lines
because the variable's encoding does the work. Its complementary-pair
derivation (#557), which both callers could reach, is gone with the fold.
`NamesAndIDsTracker::need_constraint_saying_variable_takes_at_least_one_value_over_cover`
is used by `Among` and both GCC arms, as well as by `all_different`,
`bin_packing` and `min_distance`. `global_cardinality/justify.{hh,cc}` is shared
between the two GCC arms only.

**Presolvers.** None targets this family. `AutoTable` tabulates whatever
constraints sit over the variables its caller names, these included.

**Reached only through a decomposition?** No: every class has a direct binding
in both front ends.

**The candidate merge, settled: four classes, one document.** The family list
asked whether `among`, `count`, `global_cardinality` and `n_value` are one
family. As code, no, and the audit found no reason to merge them. Each has its
own encoding, which `cake_pb_cp` fixes for three of them, and no propagator is
shared. As a document, yes: they are four answers to one question, and the one
thing a reader most needs is how they relate.

**The wrapper question, and its answer.** Ciaran asked whether the specialised
three should become thin wrappers over `GlobalCardinality`, which was harder to
write and came later, or whether the specialised propagators earn their keep by
being faster. Measured on the corpus (see [CPU performance](#cpu-performance)):

- `Count` with a variable value of interest, `Among` over more than one value,
  and `NValue` are **not** one `GlobalCardinality` on their own: each needs
  auxiliary variables and extra constraints around it. That is a cost in the
  model. What such a decomposition would propagate depends on the
  decomposition and on the propagators it uses, and was not measured. It need
  not be weaker. For `NValue`, occurrence counts under a GCC, a flag
  `b_v ⇔ c_v ≥ 1` per value and `Σ b_v = n` fix `y = 1` at the root from
  `x = 1`, `y ∈ {1, 2}` and `n = 1`, where the native `NValue` leaves `y` alone
  (rule 14). That example is from review, run at `00797a97`, and both
  spellings' proofs verify. It does not say a rewrite would be faster.
- **`Count` with a constant value is exactly a one-value open
  `GlobalCardinality`**, and exactly `Among` over one value. In the A/B below,
  every spelling finds the same solutions in the same order as far as each run
  got, with the same node counts on the two models that finish; the trees were
  not compared node by node. The one-value GCC at its default level explores 1.4
  to 3.7 times as many nodes in the same time on seven of nine `Count`-heavy
  models. It also writes about half the OPB and verifies in about 60% of the
  time on `roster`. **The specialised constraint is the slow one**.
- The decision is to **make `Count` fast** on the constant case (#1029), and
  **not** to route it to `GlobalCardinality` in a front end. Ciaran does not
  want the MiniZinc front end doing anything too clever, and a front-end
  rewrite is where #987's wrong answers hid.

Several models also post many constant `Count`s over one array — `league`
posts 34 over a 100-element array, `gfd-schedule` 50, `on-call-rostering` 10 per
array. That is a `GlobalCardinality` written out value by value, and it
forgoes the Hall reasoning a single GCC would do. Whether gathering them would pay
is not measured; see [Next steps](#next-steps).

## The proof model

### OPB encoding

All four encodings are **definitional**. `x=v` is the direct-encoding atom of
`x = v`, and `BinEnc(x)` the bit sum.

**`Count(X, Y, Z)`** is Encoding Procedure 3.7 of McIlree's thesis exactly, and
`cake_pb_cp`'s `count` encoding byte for byte:

```
for each position i:
    ge_i  ⇔  BinEnc(X_i) − BinEnc(Y) ≥ 0        flag x[id][i][ge], halves [r]/[f]
    le_i  ⇔  BinEnc(X_i) − BinEnc(Y) ≤ 0        flag x[id][i][le]
    eq_i  ⇔  ge_i + le_i ≥ 2                    flag x[id][i][eq]
Σ_i eq_i − BinEnc(Z) = 0                        labelled le / ge
```

That is `O(n)` rows, independent of any domain, and it is the same **whether or
not `Y` is a constant**. With a constant value of interest the three flags per
position restate what the `X_i = c` atom already says. That is why `Count`'s OPB
is 1.8 times the size of the other two spellings on `roster`. It is also why
#1029 can only fix the CPU side: the encoding is cake's.

**`Among(X, S, Z)`**:

```
Σ_i Σ_{v ∈ S ∩ [lb X_i, ub X_i]} X_i=v  =  BinEnc(Z)          labelled le / ge
```

That is up to `n · |S|` terms in one row, with constants in `X` folded into the
right-hand side. A value outside `X_i`'s declared bounds would add a term the
bound rows make 0, so it is left out, with its atom (#1413; `cake_pb_cp` makes
the same change in step). On #1413's repro, `among (X Y) (1 5) N` with
`X ∈ 0..2`, `Y ∈ 4..6`, the OPB loses 12 of 24 atom rows. It is linear in `|S|`, so a set given as a wide range costs a
wide row, and MiniZinc hands `fzn_among` its set as an explicit list.

**`NValue(Z, X)`** is Encoding Procedure 3.8, restricted: for each value `v`
in the union of the variables' **initial** domains,

```
w_v  ⇔  Σ_{i : v ∈ D(X_i)} X_i=v ≥ 1              flag v[id][v], halves [r]/[f]
Σ_v w_v − BinEnc(Z) = 0                            labelled le / ge
```

The thesis sums over **every** `i` in the flag's definition. Ours sums
only over the variables whose initial domain holds `v`. cake sums over the same
variables since CakeML `aaefa85ea`; before that it took all of them, which was
#488. The encoding is **linear in the
width of the union of the domains**, which is #843: at widths `10³` and `10⁴`,
14,032 and 140,032 OPB rows.

**`GlobalCardinality(X, V, C)`**:

```
for each cover index j:
    Σ_{i : V_j ∈ [lb X_i, ub X_i]} X_i=V_j  =  BinEnc(C_j)      labelled <j>_le / <j>_ge
if closed, for each position i:
    Σ_{j : V_j ∈ [lb X_i, ub X_i]} X_i=V_j ≥ 1                  labelled <i>_al1
```

That is `O(n · m)` terms, independent of any width. As for `Among`, a term
whose value is outside the variable's declared bounds is left out (#1413):
until then the count rows kept it, and the closed rows left out only a
constant's other values. A closed variable whose
domain misses the cover gets the row `0 ≥ 1`, deliberately: the constraint is
then unsatisfiable, and saying so in the model is better than leaving a
propagator to discover it. The level never changes the encoding.

### Labels

The labels are cake's, and matter to `opbdiff`'s label matching. The propagators
do not refer to them; they reach the rows by the `ProofLine` numbers the model
hands back.

| Rows | Labels | Used by |
|---|---|---|
| `Count`'s flag definitions and sum | `x[id][i][ge\|le\|eq]` with `[r]`/`[f]` halves; `c[id][le]`, `c[id][ge]` | nothing reads them by line; rules 1–8 reach the flags as literals and the sum by RUP |
| `Among`'s sum | `c[id][le]`, `c[id][ge]` | rules 9–12, by line number (`_sum_line`) |
| `NValue`'s flags and sum | `v[id][v]` with `[r]`/`[f]` halves; `c[id][le]`, `c[id][ge]` | nothing; rules 13 and 14 are bare RUPs |
| `GlobalCardinality`'s count rows | `c[id][<j>_le]`, `c[id][<j>_ge]` | rules 20, 21, 23, 25 and 26–30, by line number (`_count_lines`) |
| `GlobalCardinality`'s closed rows | `c[id][<i>_al1]` | rule 15, by RUP; nothing reads the line number |

With the cover sorted in the constructor (#1030), `<j>` is the position in the
**sorted** cover under both arms. At `347e2f8c` that was so under `BC` only; at
`GAC` it was the posted order. The two agreed with cake either way, because cake
rebuilds from the `.scp`, which is written from the same object.

### Cake conformity

| Case | Chain | `opbdiff` | Why not `strict` |
|---|---|---|---|
| `count_sat`, `count_unsat` | full workflow 2 | `strict` | — |
| `among_sat`, `among_unsat`, `among_out_of_bounds_sat` | full workflow 2 | `strict` (since 2026-11-23) | — |
| `nvalue_sat`, `nvalue_unsat`, `nvalue_neg_sat` | full workflow 2 | `none` | #358: one boundary `ge` row per variable |
| `global_cardinality_{sat,unsat,closed_sat,closed_unsat}` | full workflow 2 | `none` | #358 |
| `global_cardinality_gac_{sat,unsat,closed_sat}` | full workflow 2 | `none` | #358 |

All 14 report `OK: full workflow-2 chain passed` at `347e2f8c`, with
`cake_pb_cp` and `opbdiff` on the path. #488 used to show up as elaboration
failures on about 4 in 43 `n_value_test` instances per seed, none of them among
the curated cases. With cake's rows now over the same variables as ours, 15 seeds
of `n_value_test` with `GCS_TEST_CAKE=1` give 690 instances through the chain and
no failure (2026-12-26, CakePB `develop-cp` `03c8b13`). One divergence is real
rather than a shared gap. **#1193**, found since by #1187's review and open: our OPB spells a {0,1} variable's eq atoms as its bit and
cake's as `eq0` / `eq1`. So a `GlobalCardinality` Hall `pol` over such a
variable with both its values in the set, or an `Among` `pol` over a sum row
holding such a variable with both its values in `S` (ours writes its two atoms
as `~b0 + b0`), verifies against our OPB and fails step 3 of the chain against
cake's. #1193 measured it in 298 of 3,000 GCC instances with {0, 1} in the
cover. No curated case reaches such a `pol` (#1193's reading), which is why all
14 pass. At the audit #488 was the only one known. There is no
`gac_closed_unsat` case. Every case posts its cover ascending, so the chain
never saw #1026.

### Proof-time state

- **`Count`**: all state is in the OPB (the three flags per position). Every
  justification line is `ProofLevel::Temporary`. Nothing is emitted at the root.
- **`Among`**: when a proof is being logged at `AssertionLevel::Off` and
  `|S| > 1`, a root initialiser derives, **for every variable**, an at-most-one
  over its `X_i=v` atoms for `v ∈ S`. It uses `recover_am1` at
  `ProofLevel::Top`, one `cases` line over the variable's `X_i=v` atoms. The lines
  are identified by number only, in a `map<IntegerVariableID, ProofLine>` the
  propagator holds; nothing names or labels them. They are never deleted.
  Rules 10 and 12 add them into their `pol`s. At any other assertion level
  nothing is emitted and the map stays empty, which is safe only because rules
  10 and 12 then emit no steps either.
- **`NValue`**: all in the OPB. The two rules are bare RUPs.
- **`GlobalCardinality`**: the OPB rows, plus the names-and-IDs tracker's
  at-least-ones "over a cover", which are cached and emitted at `Top` the first
  time any family asks for them (see `all_different.md`'s preamble). Every Hall
  and flow justification builds its at-most-ones afresh, at `Temporary`, over
  negated atoms (`recover_am1`, one `cases` line each), one per potential
  variable that is not a constant (#1187); nothing is cached across firings.
  Until `recover_am1` became a `cases` line, each was `C(|H|, 2)` pairwise RUPs
  and a fold, the per-value pairwise cost #944 describes, and most of the `GAC`
  arm's proof ([Proof performance](#proof-performance)).
- **Proof-only vectors**: `Count::_flags`, `Among::_sum_line` and
  `GlobalCardinality::_count_lines` are filled by `define_proof_model`, which
  does not run with proofs off. They are read only inside justifications, which
  do not run then either. `NValue::_possible_values` is the other way round: it
  is built in `prepare()`, which **does** run with proofs off, value by value
  over every domain, but only `define_proof_model` reads it.
- **Justifications read `state`**, not the reason, in every explicit rule of
  `Count` and both GCC arms, and in `Among`'s rules 9 and 11. They ask
  `state.in_domain`, `state.domains_intersect` and `state.bounds` which values
  each variable still has. That is safe only if they run before their own push,
  or if the push moves nothing they read (`dev_docs/constraints.md:568`).
  `infer_all` emits the steps before it applies any literal; the single-literal
  methods push first and justify after (`inference_tracker.hh:278` for a
  `Literal`; `:301` for a variable condition and `:603` for
  `infer_not_in_range`, which are what `Among`'s three sites use). At every
  assertion level but `Off` no steps are emitted, so none of this arises
  there.
  - **`GlobalCardinality`**: since #1196, with a logger, the seven pushing Hall
    and flow sites (rules 20, 21, 23, 25, 28, 29, 30) make a one-literal
    `infer_all` with an `ExplicitReason` built before the push
    (`infer_hall_before_push`, `global_cardinality/justify.hh:43`). The
    contradictions (rules 22, 24, 26, 27) push nothing first and keep their
    `LazyReasonOver`. Rules 16–19 are RUPs against reasons gathered before
    the push. Before #1196 a push could move what the `pol` and the lazy reason
    then read, when the array held a variable and a view of it or a count was
    one of the variables, and VeriPB rejected the proof (#1191).
  - **`Count`**: since #1205, with a logger, the five explicit pushing sites
    (rules 1, 3, 5, 6, 7) go through `infer_before_push_or_stop` (`count.cc:67`),
    a one-literal `infer_all`; rule 8 has been an `infer_all` since #996 added
    it. Without a logger they take the non-throwing `_or_stop` calls as before.
    The reason is still the whole-scope `generic_reason`, which is materialised
    before the
    push when a proof is being written. Before #1205 a push could move a
    position or `y` that the justification then read, when `n` was `y` or
    either was among the positions, and VeriPB rejected the proof (#1201).
  - **`Among`**'s explicit pushes are single-literal for rules 10 and 12
    (`among.cc:229`, `:364`). Rule 11 is an `infer_all` (`:286`), and since
    #1365 so is rule 9 when a proof is being written (`:214`). Rules 10 and 12
    read no state in their justifications, only the root at-most-ones and what
    the partition captured before the push. Rule 9's justification names, per
    must-match variable, the values of `S` it still has, so its push of `n`'s
    lower bound matters only when `n` is itself a must-match position, directly
    or through a view. #1205's static audit named `n` among the positions as a
    suspect, its random sweep of `Among` found nothing, and
    `run_self_ref_among_test` posts `Among([s, s], S, s)` and verifies. It was
    not safe in general (#1308, found since): when that variable's definition
    range is wider than 100 values, the tracker's at-least-one is a cover keyed
    on the values the push left, so once the push had taken values of `S` from
    it the `pol` no longer collapsed to `n ≥ k`, and VeriPB rejected the closing
    RUP. At 100 values or fewer the tracker's per-value line names every value,
    which is why the test, over `0..4` and `0..3`, saw nothing. The answers
    were right. #1365 emits rule 9's steps before the push, and
    `run_aliased_among_test` posts the shape over ranges wider than 100 values.

## The implementation

### Initialisation and global data

- **`Count`**: builds the whole-scope `generic_reason` once, at install time, and
  shares it across calls.
- **`Among`**: sorts and de-duplicates `S` in the constructor, and builds its
  interval set once at install. The root initialiser is described under
  [Proof-time state](#proof-time-state). It costs `n` `cases` lines (it was
  `n · C(|S|, 2)` pairwise lines plus as many comments, before `recover_am1`
  became a `cases` line), whether or not rules 10 or 12 ever fire. The figures
  below are from before that change. **Measured**,
  with three variables over `[0, W]`, `S = [1, W − 1]` and the count pinned at 3,
  to the first solution (4 search nodes):

  | `\|S\|` | OPB rows | proof lines | proof size |
  |---|---|---|---|
  | 10 | 138 | 510 | 18 kB |
  | 100 | 1,218 | 31,020 | 1.2 MB |
  | 1,000 | 12,018 | **3,009,120** | **120 MB**; VeriPB 4 min 30 s |

  That is `3 · C(|S|, 2)` lines, doubled by the comments. With proofs off every
  row is microseconds. After that change, the same three shapes through
  `fzn-glasgow` write 219, 1,299 and 12,099 proof lines (8 kB, 52 kB and
  504 kB): three `cases` lines, and nearly all the rest the variables'
  encoding. VeriPB checks the `|S| = 1,000` proof in about 6 s. No
  large-domain row varies `|S|`; see [Interval
  efficiency](#interval-efficiency).
- **`NValue`**: `prepare()` walks every value of every variable into a
  `map<Integer, list<IntegerVariableID>>`, for the encoding only (see above).
  With proofs off that is wasted work, and it is per value. It is the "H2 in
  prepare" half of the `NValue` row's `KnownTrip`.
- **`GlobalCardinality`**: validates and (since #1030) sorts the cover. With
  `with_closed()` it builds the cover's interval set once for the closed
  propagator. The `GAC` arm allocates one opaque scratch object per installed
  propagator; see [Mutable state](#mutable-state-and-incrementality).

### Propagator inventory

| Propagator | Triggers | Holes affect | Rule(s) | Enabled by | Idempotent? | Self-disables? |
|---|---|---|---|---|---|---|
| `Count` | `on_change`: `vars`, `y`, `n` | derived, but `n` overstated when `y` is a constant | 1–8 | always | not claimed | no |
| `Among` | `on_change`: `vars`; `on_bounds`: `n` | derived | 9–12 | always | not claimed | yes, once every variable is decided |
| `Among` root initialiser | — | — | scaffolding for 10, 12 | proofs at `AssertionLevel::Off` and `\|S\| > 1` | — | — |
| `NValue` | `on_change`: `vars`; `scope_only`: `n` | `vars` (declared) | 13, 14 | always | claimed (ignored if two positions share a variable) | no |
| GCC closed | `on_change`: `vars` | derived | 15 | `with_closed()` | not claimed | no |
| GCC bounds | `on_change`: `vars`; `on_bounds`: `counts` | derived | 16–25 | `consistency::BC` (the default) | not claimed | no |
| GCC flow | `on_change`: `vars`; `on_bounds`: `counts` | derived | 16, 17, 26–30 | `consistency::GAC` | not claimed | no |

**Self-disabling.** `Count` returns `DisableUntilBacktrack` only on its failure
exits: a `_or_stop` inference that emptied a domain, or the per-value loop's
`stop`. It never disables itself on success. With a proof being written, a
contradiction at one of rules 1, 3, 5, 6 and 7 throws from `infer_all` instead
(#1205), which the propagation loop treats the same way. `Among` disables itself
until backtrack after rule 11 or rule 12. Either leaves every variable decided
and the count fixed, so nothing can wake it usefully until something is undone.

**Idempotence.** Three of the six propagators are idempotent whenever no
variable appears twice across their scope, and since #1109 one of them,
`NValue`, claims it.

- **`NValue`.** Both its rules are computed from the array alone and change only
  `n`, so a second call recomputes the same bounds. A successful run returns
  `EnableButIdempotent` (#1053 → #1109). The engine ignores the claim whenever
  two positions resolve to the same variable, directly or through a view. The
  case that needs it is `n` aliasing an array position: `NValue(x, [x])` with
  `x ∈ {2, 3}` clips `x` to 2 and so shrinks the union, and only a second run
  sees that no solution is left. That position's own `on_change` trigger still
  wakes the propagator. A variable repeated inside the array also switches the
  claim off, though there it would have been true. The claim is the one in
  this family that `GCS_CHECK_IDEMPOTENT_CLAIMS` checks. `n_value_constraint`
  and `n_value_constraint_view_mixed` run with the checker on; the XCSP3,
  MiniZinc and `scp_chain_nvalue_*` lanes do not switch it on.
- **GCC closed.** Its comment says so ("once a domain is inside the cover it
  stays there"), and it is right.
- **`Among`.** Rules 11 and 12 read `n`'s bounds after rules 9 and 10 have
  moved them, in the same call, and either of them disables the propagator
  until backtrack. If neither fires, a second call sees the same partition and
  the same bounds.

The other two of those return `Enable`, not `EnableButIdempotent`, so no claim
reaches the engine for them. The last three are not idempotent. `Count`'s
array pruning (rule 8) can fix variables that rule 2 then counts on the next
call. Both GCC arms count before they prune: the
bounds arm runs rules 16–19 value by value and then the Hall rules, and the flow
arm runs rules 16 and 17 before the flow. So a variable fixed later in the
call, by rule 18 or 19 or by a Hall or flow removal, can be missed by a count
already taken, and is counted only on the next call.

**Holes affect**, beyond "derived":

- **`Count`'s `n` is watched `on_change`** since #966, because with a
  *variable* `y`, a hole in `n` can leave a value of `y` without support. With a
  **constant** `y` it cannot. The counts that support `X_i = c` and `X_i ≠ c`
  are the intervals `[must + 1, might]` and `[must, might − 1]`. Once rules 1
  and 2 have clipped `n` to `[must, might]`, any two values left in its domain
  support both, and one value is a bound. So for the constant case, the shape
  the corpus uses, the column overstates `n`'s sensitivity. That is never
  unsound. It keeps somebody else's optional pruning on `n` alive for no gain,
  and wakes `Count` for nothing (#1029).
- **`Among`'s `n` and GCC's `counts` are `on_bounds`**, and that is the
  truth. `Among` counts membership in a fixed set, so its count's supports are
  intervals, as for constant `Count`. Both GCC arms read only
  `state.bounds(counts[j])`: the flow's capacities are the count bounds, and
  #413 is why that is deliberate.
- **`NValue`'s `n` is `scope_only`, and the sensitivity is declared** as the
  array (#1109). `NValue` does not read `n` at all: both its bounds are computed
  from the array, and the inference machinery only checks whether they change
  `n`. So holes in `n` change nothing, and after the first call a change to `n`
  alone cannot enable anything either. `n` stays in scope for degree and for
  the aliasing check behind the idempotence claim. The declaration is needed
  because `scope_only` on its own would *derive* that holes in `n` affect
  `NValue`. `optional_interior_pruning_test` pins it both ways: an element
  result used as `NValue`'s count is not observed, and one in its array is.
- **Every propagator's `vars` are `on_change`**, and every one of them reads
  the variables' holes: which values are still there is the whole content of
  counting.

### Mutable state and incrementality

**Backtrackable**: none, in any of the four.

**Not backtrackable, and deliberately so**:

- the `GAC` arm's `GacGlobalCardinalityScratch`: the Dinic network, the
  original-edge and flow records, the flat `m × n` assignment-edge index, the
  residual graph, Tarjan's state and the reachability buffers. All of it is
  `clear()`ed or `assign()`ed at its point of use, so capacity ratchets up to the
  largest wake (`55783337`, the same change that introduced #1026's binary
  search).
- `Among`'s at-most-one line map, written once at the root.

**Recomputed per call, and what maintaining it would buy.**

- **`GlobalCardinality`'s flow** is rebuilt from nothing every call. There is no
  persistent flow the way `AllDifferent` keeps its matching (#526). Keeping one
  and repairing it is the textbook incremental form. Nobody has measured what it
  would buy.
- **The bounds arm's Hall search** recomputes every contiguous pair's capacity,
  demand and confined/potential sets every call: `O(m²)` pairs × `n` variables ×
  up to `|H|` membership tests. That is the whole of #1028's cost. An
  incremental form is not the obvious fix. Quimper et al. (2003) filter the
  assignment variables to bounds consistency in linear time after sorting, but
  they take the occurrence limits as fixed parameters, with preprocessing that
  depends on them. Here the limits are variables, which change during search,
  and rules 20 and 21 also tighten them. See [Next steps](#next-steps).
- **`Count`** recounts `must` and `might` from scratch per value of `y`, and
  walks the array up to four times per call (#1029).
- **`Among`** copies and partitions its whole scope, and **materialises a
  whole-scope reason**, on every call. The reason is not guarded on
  `want_reasons()`, so this happens with proofs off too. On `ptv`, with its
  arrays of 750–1,050 variables, `perf` puts `materialise_generic` at 12.5% and
  `memmove` at 10.7% of the run. Two copies could account for the second: the
  scope, to partition it, and the materialised reason, which is copied again
  into `vars_and_bounds_reason`. The profile does not separate them. (These
  runs posted each constant `Count` as `Among` by the local switch; `Among`
  itself is in no corpus model.)
- **`NValue`** rebuilds a `std::set` of every value of every domain every call,
  to take its size. On `gfd-schedule` 2015 and 2022 the whole propagator was 31%
  and 42% of propagation time, from 0.4% and 0.9% of the calls, measured
  before #1109. How much of
  that is the `std::set` was not profiled. It is the propagator's only
  per-value work besides the fixed-value set, so it is the obvious candidate.

### Interior values and optional pruning

**What this family offers:** `None.` No class installs an
optional-interior-pruning pair, and no class accepts `consistency::Auto`. The
nearest thing is `GlobalCardinality`'s two arms, whose differences go well
beyond interiors, so a pair would not keep the first promise anyway.

**What this family observes.** Every propagator reads its `vars`' interiors,
because deciding whether a variable can take a value is what counting is. So all
of them keep other constraints' optional pruning on their array variables alive,
correctly. The counts are the interesting half:

- **`Among`'s, `NValue`'s and both GCC arms' count variables** are
  **bounds-only**, stated in those words: holes in them change nothing any of
  those propagators infers. They are also declared that way, so a neighbour's
  optional pruning on a count variable can be dropped when nothing else reads
  its interior. For `NValue` that is an explicit declaration, since its `n`
  is `scope_only` (#1109).
- **`Count`'s `n`** is declared hole-sensitive, and is so only when `y` is a
  variable. For a constant `y` the declaration overstates. The fix is part of
  #1029: watch `n` `on_bounds` when `y` is a constant. It is not a correctness
  question, and nothing measured here says how often it matters.
- **`Count`'s `y`** is hole-sensitive for real. A value of `y` is supported
  only if its achievable count range meets `n`'s domain, per value (rule 5).

### Robustness and limits

- **Unbounded domains.** No class restricts domain width. What width costs is
  under [Interval efficiency](#interval-efficiency). `NValue` is unusable on a
  wide domain even with proofs off, and so is a wide `y` in `Count`.
- **Negative values and zero.** Nothing in the family special-cases either.
  `GlobalCardinality`'s covers spanning zero broke the demand pol once (#557),
  through a `{0, 1}` variable's bit-aliased atoms. `recover_am1`'s
  complementary-pair derivation fixed that; as a `cases` line it needs no
  special case, since the pair names one case variable and the target's normal
  form is exact. Both GCC tests carry rows for it.
  `nvalue_neg_sat` covers negative labels in the chain.
- **Degenerate shapes.**
  - Empty arrays: all four handle them. #254's rows test them for `Count`,
    `Among` and both GCC arms, and `NValue`'s boundary rows do the same.
  - A single variable, a constant in the array: tested in all four.
  - Aliasing. A repeated variable in the array is tested for `Count`, `Among`
    and `NValue` (`run_dup_*_test`), and the count variable inside the array for
    all three (`run_count_result_in_array_test`, `run_self_ref_among_test`, and
    since #1109 `n_value_test`'s `run_aliased_count_test`, directly and through
    `x + c` and `−x + c` views). **The value of interest inside `Count`'s own
    array, and `n` equal to it**, were not tested at the audit. A differential
    for this audit (value of interest, an offset view of it, or its negation,
    among the array; 3,000 instances against brute force, 300 with VeriPB) found
    nothing wrong, but #1205's sweep of the code before it found proofs rejected
    in 23 of 4,000 instances with no views at all. Since #1205, `count_test`'s
    own `run_aliased_count_test` (eight rows, eleven since #1364) posts `n` as
    the value of interest or a view of it, and the value of interest among the
    positions, though not through a view there. Four of its rows put `n` among the positions: one with
    `n` also the value of interest (`count_test.cc:359`), and three with `n` not
    it (`:361-363`), one of those with a constant value of interest. #1205's
    sweep found all four shapes rejected, though
    `run_count_result_in_array_test` had posted `n` in the array with a constant
    value since before the audit. Three MiniZinc lanes reach the shapes too.
    **`GlobalCardinality` over repeated variables or views** was not tested at
    the audit either: 6,000 instances against brute force under both arms, open
    and closed, and 600 with VeriPB, found nothing wrong; #1191 and #1197 were
    found later in those shapes. Since #1196 and #1199 both GCC tests post
    aliased views, aliased counts and the magic sequence.
  - An unsorted cover at `GAC`: wrong answers, #1026, fixed by #1030.
  - A repeated cover value is rejected by the constructor (#922), and every
    front end folds repeats first.
- **Overflow.** Counts are bounded by `|vars|` and summed as `Integer`, which
  is checked arithmetic and throws rather than wraps. A user can declare a
  count as wide as they like, but it never reaches the Hall sums or the flow.
  Both GCC arms run rules 16 and 17 first, which clip every count to
  `[must, can]`, inside `[0, |vars|]`, or fail. So `cap`, `demand`, the flow's
  `long long` capacities and its `need`, a sum of lower-bound excesses, are all
  bounded by `|vars|` per value. In review, three variables over `1..3` with
  counts declared in `[0, 10¹⁸]` were clipped to `[0, 3]` under both arms, and
  both proofs verified, at `00797a97`. That covers these sums. It is not a
  claim that nothing in the family can overflow.
- **The two `UnexpectedException`s in `Among`** ("something's wrong,
  at_least_how_many != at_most_how_many") are sound invariants, not bugs
  waiting to fire. By the time they are read, rules 9 and 10 have clipped `n`
  to `[must, n − must_not]`, so `must = ub` forces `lb = ub`, and so does
  `must + either = lb`.

### Interval efficiency

The four classes answer this very differently, so each question is answered per
class.

**1. The propagation side.**

- **`Count`** walks `y`'s values: `each_value_mutable(value_of_interest)`, and
  per value a pass over the array. That is a genuine per-value support scan (a
  value of `y` is supported or not on its own count range), with no weaker arm
  behind it. It is the `Count` row's `KnownTrip` (H1c). For a constant `y` it is
  one value. Everything else is interval-level: `domains_intersect`, the
  `some_count_between` hole test by `domain_intersects_with`, and rule 8's
  `contains_all_of` and `each_interval_minus`.
- **`Among`** reaches for `State`'s per-value iterators **nowhere at all**,
  which can be checked by reading `among.cc`. Its partition asks each domain
  `domain_intersects_with(S)` and `domain_is_subset_of(S)`. Rule 11 lists one
  literal per value of `S`, which is bounded by `S`. Rule 12 removes the
  complement of `S` as ranges.
- **`NValue`** is per value throughout: `prepare()`, the per-call `std::set`
  over every domain, and the encoding. It is the `NValue` row's `KnownTrip`
  (H2 and H2′, #843). Rule 13 needs the size of the union of the domains, which
  an interval union gives directly; nothing needs the values one by one.
- **GCC closed** removes each variable's non-cover runs by `each_interval_minus`
  against the cover's interval set (#877). `Clean`.
- **GCC bounds.** Part 1 asks `in_domain` per cover value per variable, bounded
  by the cover. Rule 19 removes everything but the value as ranges, one more
  than the domain has intervals (#860). Part 2's `domain_subset_of_hall` walks
  a domain with an early exit at the first value outside the Hall set, so it
  is bounded by `|H| + 1`. **Rule
  25 is not bounded**: `for (val : each_value_mutable(var)) if (! hall_contains(val)) infer(var != val)`
  removes a potential variable's non-Hall values **one at a time over its whole
  domain**. That is the `GlobalCardinality/hall` row's `KnownTrip`. Its
  justification names the removed value, which is why #860 left it.
- **GCC flow** (#876). The dummy-edge test, the Hall-subset test and the SCC
  path's subset test are early-exit walks bounded by the cover. **Rule 30 is not
  bounded**: it removes a variable's non-cover values one at a time over its
  whole domain, which is the same shape as rule 25.

**2. The reason side.**

| Class | Reason | Literals per | Finding the runs | Guarded on `want_reasons()` |
|---|---|---|---|---|
| `Count` | whole-scope `generic_reason`, built once | run (#935) | per run | never materialised with proofs off; when a proof is being written, materialised before each push |
| `Among` | `eager_reason(generic_reason(vars))` **every call**, plus `n`'s bounds | run | per run | **no**: built on every call, with proofs off too |
| `NValue` | whole-scope `generic_reason`, built once | run | per run | as `Count` |
| GCC closed | `NoReason` | — | — | — |
| GCC per value (16–19) | `var == v` / `var != v` per variable, gathered only when the rule fires | variable | — | by construction: only on firing |
| GCC Hall and flow, capacity | per confined variable, its bounds plus one range per gap between consecutive Hall values (#936); the cut values' count upper bounds | run | per Hall gap, `O(\|H\|)` | pushing rules: an `ExplicitReason` built before the push, only with a logger and `want_reasons()` (#1196); contradictions: lazy (`LazyReasonOver`) |
| GCC Hall and flow, demand | `var != v` for every non-potential variable and every Hall value; the cut values' count lower bounds | **value**, bounded by the Hall set | per value, bounded | as the capacity row |

`Among`'s unguarded eager reason is the one hazard on the propagation path. It is
a per-call cost proportional to the scope's runs, paid whether anyone reads it or
not ([Mutable state](#mutable-state-and-incrementality) has the `ptv` profile).

**3. The proof side.** No class picks its form by a width gate, and no class
picks by a variable's kind either.

- **`Count`**'s justifications are per value of `y`'s domain. Rules 1, 6, 7
  and 8 split on `y`'s value with `cases` lines over its equality atoms, one
  atom per value: rule 1 writes one per variable that cannot meet `y`, rules 6
  and 7 one each, and rule 8 one per pruning. Rule 7 also writes lines per value
  and variable, and rule 8 per value and pruning. Rule 7 finds its runs by
  `each_interval_minus`, then expands them value by value. For a constant `y`
  all of this is one value.
- **`Among`**: the root initialiser is `n` `cases` lines, each over a
  variable's atoms for the values of `S`. Per firing, rule 9's at-least-ones
  name only the values of `S` each variable still has, and rule 12 writes one
  line per value of `S` per removed run. Nothing is per value of a domain.
- **`NValue`**: two bare RUPs; the width cost is in the encoding.
- **GCC**: the at-least-ones name the Hall values a variable still has (#939's
  per-firing cover). The at-most-ones are `recover_am1` over the Hall set per
  potential variable that is not a constant (#1187), one `cases` line each
  (`C(|H|, 2)` pairwise lines and a fold before that, quadratic in cover
  values, #944), rebuilt every firing. Rules 25 and 30
  write one justification per removed value, because the pruning is per value.

**4. Where the family stands in the audit lane** (`gcs/large_domain_audit_test.cc`
at `347e2f8c`):

| Row | Outcome | What it reaches |
|---|---|---|
| `Among` | `Clean` | rule 12, both sides of `S` |
| `Among/holey` | `Clean` | the per-call reason over holey wide domains (#935) |
| `Count` | `KnownTrip` | the per-value scan over a wide `y` (H1c) |
| `NValue` | `KnownTrip` | `prepare()` and the encoding (H2, H2′) |
| `GlobalCardinality` | `Clean` | rule 19's range removal |
| `GlobalCardinality/hall` | `KnownTrip` | rule 25's per-value removal |
| `GlobalCardinality/closed` | `Clean` | rule 15 |

And in `"Large domain proof sizes"`: `GlobalCardinality/confined` and
`Among/confined`, each at most 2,000 proof lines at width `10⁴`.

**Which axes those rows do not vary:**

- **The `GAC` arm, at all** (#876). Every GCC row posts the default `BC`.
  #876's own measurement shows both of its unbounded sites trip at once.
- **`|S|` for `Among`, and `m` for GCC.** `Among`'s rows post two values; the
  GCC rows post one (`GlobalCardinality`, `/closed`) or two (`/hall`). Neither is
  a width axis in the template's sense, but both are where this family's real
  costs are. `Among`'s root proof was quadratic in `|S|` until `recover_am1`
  became a `cases` line (the table under
  [Initialisation](#initialisation-and-global-data)); it is now `n` lines, each
  over `|S|` case atoms. The bounds arm's Hall
  search is, per call, `O(m²)` runs, each classifying all `n` variables by
  walks of at most `|H| + 1` membership tests. That is `O(m³ · n)` tests in the
  worst case, quartic when `n ≈ m`. It is a worst case, not what every call
  costs, since many walks stop at their first value. What was measured is a
  whole solve, root to first solution with proofs off, where the number of
  calls and the domains change too: 0.38, 9.58 and 275 s at `m` = 40, 80 and
  160, against 0.017, 0.13 and 1.17 s at `GAC` (#1028). A lane that pins proof
  lines or node throughput against these would catch both. Neither exists.
- **A constant `y` for `Count`.** The row uses `v[0]` as `y`, so it probes the
  variable-`y` path only. The constant path has no per-value site.
- **With proofs on, `Count`** has no proof-size row. Its justifications are per
  value of `y`, so a wide `y` would show it; the `KnownTrip` fires first anyway.

## Inference catalogue

Thirty rules: eight for `Count`, four for `Among`, two for `NValue`, and sixteen
for `GlobalCardinality`. Of GCC's, rule 15 is the closed restriction, 16 and 17
are shared by both arms, 18–25 belong to the bounds arm and 26–30 to the flow
arm. Two of them, 22 and 24, are dead code. They are catalogued anyway, because
the code is there and someone will read it.

Five facts hold across them and are not repeated per entry.

**The wire inventory is four forms, one per class, and all of them bare.**

| Wire form | Hint type | Rules |
|---|---|---|
| `count:((constraint_id N))` | `hints::Count` | 1–8 |
| `among:((constraint_id N))` | `hints::Among` | 9–12 |
| `nvalue:((constraint_id N))` | `hints::NValue` | 13, 14 |
| `global_cardinality:((constraint_id N))` | `hints::GlobalCardinality` | 15–30 |

Each hint carries only `originator` (`ConstraintID`). **No subhint
distinguishes rules**, so a reconstructor has to tell them apart from the
asserted clause's shape and from the constraint's `.scp` term. That can be done
within a class: a bound on the count, a value removed from `y`, and a value
removed from an array variable are different shapes. It cannot always be done
between rules of the same shape. Rules 1 and 7 both bound `n` from above (rule
7's procedure proves either; see its entry), and rules 18, 23, 25, 28, 29 and
30 all remove a value from an array variable. This is recorded, not raised as
an issue: whether a reconstructor needs a subhint is for the justifier
implementation to find out, as with
[`element`](element.md)'s rules 1–4 and 6, which share one bare wire form too.

**What licenses them.** The thesis gives the encodings of `Count` and `NValue`
(Encoding Procedures 3.7 and 3.8), and justification procedures for none of the
four. So:

- rules 2, 4, 13–19 are single RUPs against the encoding (rule 15 against
  the closed row, 18 and 19 against a count row);
- `Count`'s explicit rules (1, 3, 5–8) are **ours**, argued in each entry;
- `Among`'s `pol`s (9–12) are ours, built from the sum row, at-least-ones
  (Theorem 3.2's shape) and at-most-ones recovered by Theorem 2.3;
- the GCC Hall and flow rules (20–30) generalise **JP 3.16 and 3.17** from a
  matching to a flow with capacities. The sum is the same shape, one at-least-one
  per confined variable (capacity side) or one at-most-one per potential
  variable (demand side), added to the count rows of the cut values. Since
  #1187 a constant gets neither, since its term is folded into the count rows,
  so wherever a rule below says "per confined variable", "per potential
  variable" or "per supplier", it means the non-constant ones. Each count
  row is resolved against the count's bound (`add_for_literal`) so that its bits
  cancel. The capacity/demand duality and the bound resolution are ours. The
  cited thesis gives no justification procedure for a GCC cut, and the
  procedures below describe this implementation; whether other certifying work
  gives one was not surveyed (see [Prior art](#prior-art)).

**Justifications read `state`**, in every explicit rule but `Among`'s 10 and
12. See [Proof-time state](#proof-time-state) for which rules emit their steps
before their push (every explicit pushing rule of `Count` and both GCC arms,
since #1196 and #1205) and which after (`Among`'s rules 9, 10 and 12).

**The GCC reasons do not always name the whole cut.** The Hall and flow reasons
(`capacity_reason`, `demand_reason`, `gcc_capacity_reason`,
`gcc_demand_reason`) omit a count that is a constant, deliberately, since a
constant's bound is no condition. So a cover value with a constant count can be
in the cut without appearing in the reason. A reconstructor has the constants
from the constraint's definition, and combines them with the reason and the
asserted literal. Where that does not single out the original cut, any cut that
suffices will do: it does not have to recover the one the solver used. **And a
sufficient one can be read off directly, so no GCC rule needs a search** in the
sense of the template's Appendix C, and the verdicts stay `hinted`:

- **Capacity side** (rules 20, 22, 23, 26, 28). Take the values whose count
  bounds the reason names, the asserted literal's value, and every value a
  confined variable's reason literals still leave it: its bounds minus the
  `not_in_range` gaps, which are all cut values. That set is inside the
  solver's cut, so its capacity is no larger. The confined variables are still
  confined to it, so the same `pol` goes through, at least as strongly.
- **Demand side** (rules 21, 24, 25, 27, 29, 30). If any variable is excluded
  from the cut, its `X ≠ v` literals name every cut value. Otherwise every
  variable is potential. Take the named values, the asserted count's value `j`
  for rule 21 (its own `C_j ≥ lb_j` is not in the reason), and every
  constant-count cover value **except a pruned value `w`** (rules 25 and 29,
  whose `w` lies outside the solver's cut). Adding constant-count values can
  only raise the demand the `pol` sums, which strengthens its conclusion.
  Adding `w` would not: its count row cancels the pruned variable's `x = w`
  term, and the `pol` would conclude `0 ≥ demand − n` instead of `x ≠ w`.
  That case is still reconstructible (a contradiction when `w`'s count is at
  least 1, and `X ≠ w` by RUP from `w`'s own count row when it is 0), but it is
  a different derivation.

This is an argument from the `pol`'s shape. No reconstructor exercises it yet.

**No mutation lane exists in this family**, so every rule's **Tightness** is
`Not shown.`. Per the template's policy that is an ordinary state.

**Propagator-level strength**, as the tests check it (see [Tests](#tests) for
the harness's levels): `Count` is `GAC` on `y` and the array and `bounds(Z)` on
`n`; `Among` is `GAC` on everything; `NValue` is checked by no test; the GCC
bounds arm is `bounds(Z)` on the array and the counts; the GCC flow arm is
`GAC` on the array **relative to the counts' bounds** by construction, but its
test checks the array only at `bounds(Z)`, and the counts not at all. Each
rule's **Strength** is what that rule contributes.

### Rule: count-upper-by-candidates

(Rule 1.)

- **Infers** — `n < |vars| − k + 1`, where `k` is the number of variables whose
  domain does not meet `y`'s.
- **Fires when** — every `Count` call; changes something when a variable has
  lost its last value in common with `y`.
- **Strength** — `partial`: an upper bound on `n` that ignores which value `y`
  takes.
- **Algorithm** — one pass, `domains_intersect(y, var)` per variable: `O(n)`
  intersections, each in intervals.
- **Why it is true** — a variable whose domain shares nothing with `y`'s cannot
  equal `y`, so it contributes nothing to the count.
- **Proof technique** — `cases`, ours. For each such variable, one `cases`
  line `¬eq_i` under the reason, over `y`'s equality atoms: with `y = v`, the
  reason's `X_i ≠ v` zeroes `eq_i` by propagation. The final RUP against the
  sum row concludes. Before, this was `y ≠ v ∨ ¬eq_i` per value `v` of `y`,
  then `¬eq_i`.
- **Reason** — the whole scope's `generic_reason`: every variable's domain,
  `y`'s and `n`'s. Not minimal: only the non-meeting variables' domains and
  `y`'s are needed. Per run; materialised before the push when a proof is
  being written, never with proofs off.
- **Assertion** — `n ≤ |vars| − k ∨ ¬reason`.
- **Hint** — `hints::Count`: `originator`.
- **Offline reconstructibility** — `hinted`. The variables to zero are exactly
  those whose domain in the reason misses `y`'s domain in the reason.
- **Proof size** — `k` `cases` lines, each over `|D(y)|` case atoms, then one
  RUP. The case lists are in **values of `y`**; one value when `y` is a
  constant.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: count-lower-by-fixed

(Rule 2.)

- **Infers** — `n ≥ f`, where `y` is fixed to `c` and `f` variables are fixed
  to `c`; with `y` unfixed, `n ≥ 0`, which changes something only when `n`'s
  domain reaches below zero.
- **Fires when** — every call; changes something once `y` is fixed and more
  variables are fixed to it than `n`'s lower bound says.
- **Strength** — `partial`.
- **Algorithm** — one pass of `optional_single_value` over the array, only when
  `y` is fixed.
- **Why it is true** — each variable fixed to `y`'s value is one occurrence.
- **Proof technique** — `RUP`: the fixed variables' `eq_i` flags propagate from
  the encoding, and the sum row gives the bound.
- **Reason** — the whole-scope `generic_reason`. Not minimal.
- **Assertion** — `n ≥ f ∨ ¬reason`.
- **Hint** — `hints::Count`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: count-value-too-few-candidates

(Rule 3.)

- **Infers** — `y ≠ v`, for a value `v` of `y` that fewer variables can take
  than `n`'s lower bound needs.
- **Fires when** — the per-value loop over `y`'s domain finds
  `might(v) < lb(n)`.
- **Strength** — `partial`; with rules 4 and 5, `GAC` on `y` relative to `n`.
- **Algorithm** — per value of `y`, one pass over the array counting `must`
  (fixed to `v`) and `might` (can be `v`): `O(|D(y)| · n)` membership tests.
- **Why it is true** — if `y = v`, the count is at most `might(v)`, which is
  below every value `n` can take.
- **Proof technique** — `RUP sequence`, ours. Per variable that cannot be `v`:
  `y ≠ v ∨ X_i ≠ v ∨ eq_i` (a plain RUP, not under the reason), then
  `y ≠ v ∨ ¬eq_i` under the reason. The final RUP against the sum row concludes.
- **Reason** — the whole-scope `generic_reason`.
- **Assertion** — `y ≠ v ∨ ¬reason`.
- **Hint** — `hints::Count`.
- **Offline reconstructibility** — `hinted`: the variables to zero are those
  whose domain in the reason lacks `v`.
- **Proof size** — two lines per variable lacking `v`, then one.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: count-value-too-many-fixed

(Rule 4.)

- **Infers** — `y ≠ v`, for a value `v` to which more variables are already
  fixed than `n` allows.
- **Fires when** — the per-value loop finds `must(v) > ub(n)`.
- **Strength** — `partial`, as rule 3.
- **Algorithm** — as rule 3.
- **Why it is true** — if `y = v`, the count is at least `must(v)`, above every
  value `n` can take.
- **Proof technique** — `RUP`: the fixed variables' `eq_i` flags propagate once
  `y = v` is assumed.
- **Reason** — the whole-scope `generic_reason`.
- **Assertion** — `y ≠ v ∨ ¬reason`.
- **Hint** — `hints::Count`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: count-value-count-in-hole

(Rule 5, #966.)

- **Infers** — `y ≠ v`, where the counts achievable with `y = v`,
  `[must(v), might(v)]`, all fall in a hole of `n`'s domain.
- **Fires when** — the per-value loop finds neither of rules 3 and 4 applies,
  but `some_count_between(must, might)` is false.
- **Strength** — `partial`; it is what makes rules 3–5 `GAC` on `y` rather than
  bounds-relative on `n`.
- **Algorithm** — the rule 3 pass, plus `in_domain` at each end of the range and
  one `domain_intersects_with` for its interior.
- **Why it is true** — every count between `must` and `might` is achievable by
  switching candidates one at a time, and none of them is a value `n` can take.
- **Proof technique** — `RUP sequence`, ours. It derives both conditional bounds
  under the reason — `y = v ⇒ n ≤ might`, by zeroing the flags of the variables
  lacking `v` as in rule 3, and `y = v ⇒ n ≥ must` — and then `y ≠ v` follows,
  because the reason excludes the whole interval from `n`.
- **Reason** — the whole-scope `generic_reason`, which carries `n`'s holes.
- **Assertion** — `y ≠ v ∨ ¬reason`.
- **Hint** — `hints::Count`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — two lines per variable lacking `v`, plus two.
- **Gaps** — `None.`
- **Tightness** — `Not shown.` The test reaches it (16 firings at seed 1); no
  corpus model does.

### Rule: count-lower-over-values

(Rule 6.)

- **Infers** — `n ≥ min over surviving v of must(v)`.
- **Fires when** — after the per-value loop, when that minimum exceeds `lb(n)`.
- **Strength** — `partial`: part of `bounds(Z)` on `n`.
- **Algorithm** — the minimum is gathered in the rule 3 pass.
- **Why it is true** — whichever value `y` takes, at least `must` of that
  value's variables are already fixed to it.
- **Proof technique** — `cases`, ours: one `cases` line `n ≥ lowest` under the
  reason, over `y`'s equality atoms; under each `y = v` the fixed variables'
  flags give the bound by propagation. Then the conclusion by RUP. Before, this
  was `y ≠ v ∨ n ≥ lowest` per value `v` of `y`.
- **Reason** — the whole-scope `generic_reason`.
- **Assertion** — `n ≥ lowest ∨ ¬reason`.
- **Hint** — `hints::Count`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — one `cases` line over `|D(y)|` case atoms, then one RUP.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: count-upper-over-values

(Rule 7.)

- **Infers** — `n ≤ max over surviving v of might(v)`.
- **Fires when** — after the loop, when that maximum is below `ub(n)`.
- **Strength** — `partial`: part of `bounds(Z)` on `n`.
- **Algorithm** — the maximum is gathered in the rule 3 pass. The
  justification finds, per variable, the values of `y` it lacks by
  `each_interval_minus`, then walks those runs value by value.
- **Why it is true** — whichever value `y` takes, at most `might` variables can
  equal it.
- **Proof technique** — `RUP sequence` and `cases`, ours. For each `(v, X_i)`
  with `v ∈ D(y) \ D(X_i)`: `y ≠ v ∨ ¬eq_i` and `y ≠ v ∨ X_i ≠ v` under the
  reason. Then one `cases` line `n ≤ highest` under the reason, over `y`'s
  equality atoms, after all of those so that each branch has them; then the
  conclusion. Before, the split was `y ≠ v ∨ n ≤ highest` per `v`.
- **Reason** — the whole-scope `generic_reason`.
- **Assertion** — `n ≤ highest ∨ ¬reason`.
- **Hint** — `hints::Count`.
- **Offline reconstructibility** — `hinted`. Same shape as rule 1's assertion,
  so a reconstructor holding only the clause cannot tell which of the two ran.
  It need not: this rule's per-value procedure proves either assertion when it
  is true, because the variables rule 1 zeroes lack every value of `y`, so
  `might(v) ≤ |vars| − k` for every `v`. The converse fails. With two variables
  over `{1, 3}`, two over `{2, 4}`, `y ∈ 1..4` and `n ∈ 0..4`, every domain
  meets `y`'s, so rule 1's procedure proves only `n ≤ 4` and zeroes nothing,
  where this rule concludes `n ≤ 2`. In review, replacing that inference's 20
  supporting RUPs with tautologies made VeriPB reject its conclusion.
- **Proof size** — two lines per `(value of y, variable lacking it)`, plus one
  `cases` line over `|D(y)|` case atoms, then one RUP. In values;
  `O(|D(y)| · n)` worst case.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: count-array

(Rule 8, #996.)

- **Infers** — on unfixed array variables whose domain contains all of
  `D(y)`: remove `w`, the one surviving value of `y` that does not take every
  candidate; or remove every value outside `D(y)` (as ranges, the gaps between
  `y`'s values); or, with `y` fixed and `n` at its maximum, fix them to `y`'s
  value. (With `y` fixed, the domain condition is just that the variable can
  take `y`'s value.)
- **Fires when** — after the per-value loop, when no surviving value of `y`
  leaves room below its maximum count (every one "takes every candidate"), or
  exactly one does and it leaves no room above its minimum.
- **Strength** — `partial`; with rules 3–5 it gives `GAC` on the array, which
  is what #996 was.
- **Algorithm** — one more pass over the unfixed variables: per variable,
  `contains_all_of(D(y))`, then `each_interval_minus` for the gaps. In
  intervals. When `n` shares a variable with `y` or a position, or `y` with a
  position, directly or through a view, the survivor bookkeeping is first
  gathered again from the current state (`count.cc:426`, #1364): pushes made
  after the per-value loop can have moved what it was read from. Whether to
  regather is decided once, at install time.
- **Why it is true** — for `y = v`, a variable that can be `v` but is unfixed
  is supported at `v` iff `n` allows a count above `must(v)`, and at other
  values iff `n` allows one below `might(v)`. The two cases above are exactly
  where one side has no support for any `v`.
- **Proof technique** — `RUP sequence` and `cases`, ours, emitted once for the
  whole batch (`infer_all`). Per value `v` of `y`, and per pruning: the
  conditional count bounds `y ≠ v ∨ pruned ∨ n ≤ count_hi` and
  `… ∨ n ≥ count_lo`, when the count falls in a hole rather than off an end,
  after zeroing the flags of the variables lacking `v`. Then, with `y` unfixed,
  one `cases` line per pruning, `pruned` under the reason over `y`'s equality
  atoms. Each pruning is then RUP; with `y` fixed there is nothing to split and
  the RUP does it alone. Before, the split was `y ≠ v ∨ pruned` per value and
  pruning, and the RUP closed it over `y`'s domain.
- **Reason** — the whole-scope `generic_reason`.
- **Assertion** — one per pruned literal: `X_i ≠ c`, `X_i ∉ [lo, hi]` or
  `X_i = c`, each `∨ ¬reason`.
- **Hint** — `hints::Count`.
- **Offline reconstructibility** — `hinted`. Each assertion carries its own
  reason; the batching is an optimisation.
- **Proof size** — per value of `y`, per pruning, up to two lines, plus the
  flag zeroing once per value; then, with `y` unfixed, one `cases` line per
  pruning over `|D(y)|` case atoms. `O(|D(y)| · (n + prunings))`.
- **Gaps** — `None.` Until #1364 the rule itself was wrong when `n` and `y`
  were one variable, directly or through views: the per-value loop's
  bookkeeping it decided from could be made stale by pushes after it was
  gathered (that loop's later removals from `y`, and rules 6 and 7's pushes on
  `n`, which also move `y`), so it could remove supported values, with proofs
  off too, and VeriPB rejected the proof, correctly (#1304). The regathering
  above fixes it.
- **Tightness** — `Not shown.`

### Rule: among-lower

(Rule 9.)

- **Infers** — `n ≥ k`, where `k` variables have domains inside `S`.
- **Fires when** — every `Among` call; changes something when a variable has
  just lost its last value outside `S`.
- **Strength** — `partial`; with rule 10, `GAC` on `n` (its supports are an
  interval, so bounds are enough).
- **Algorithm** — the scope is copied and partitioned into must-not-match,
  must-match and can-be-either by `domain_intersects_with(S)` and
  `domain_is_subset_of(S)`: `O(n)` interval questions.
- **Why it is true** — each variable confined to `S` contributes one.
- **Proof technique** — `pol` then `RUP`, ours: the `sum ≤ n` half plus, per
  must-match variable that is not a constant, the tracker's at-least-one naming
  the values of `S` it still has. After the reason zeroes the rest, the sum
  collapses to `n ≥ k`. The comment says why the scaffolding is needed: RUP
  cannot re-derive an at-least-one over `S` from the bit encoding once a domain
  is wider than one value.
- **Reason** — `eager_reason(generic_reason(vars))`: every array variable's
  domain, materialised **every call**. Not minimal: only the must-match
  variables' domains are needed.
- **Assertion** — `n ≥ k ∨ ¬reason`.
- **Hint** — `hints::Among`.
- **Offline reconstructibility** — `hinted`: the must-match variables are those
  whose domain in the reason lies inside `S`, which the `.scp` gives.
- **Proof size** — one `pol` over `1 + k` rows, one RUP; the at-least-ones are
  cached by the tracker.
- **Gaps** — `None.` Until #1365 the steps ran after the push and read the
  state, so when `n` was itself a must-match position over a definition range
  wider than 100 values, VeriPB could reject the proof (#1308; see [Proof-time
  state](#proof-time-state)). With a proof being written the rule now goes
  through `infer_all`, which emits before it pushes.
- **Tightness** — `Not shown.`

### Rule: among-upper

(Rule 10.)

- **Infers** — `n ≤ |vars| − j`, where `j` variables miss `S` entirely.
- **Fires when** — every call; changes something when a variable has just lost
  its last value in `S`.
- **Strength** — `partial`; see rule 9.
- **Algorithm** — the rule 9 partition.
- **Why it is true** — each variable that cannot be in `S` contributes nothing,
  and each of the others contributes at most one.
- **Proof technique** — `pol` then `RUP`, ours: the `sum ≥ n` half plus, per
  variable that can still match, its root at-most-one over `S`. Omitted when
  `|S| = 1`, where one atom per variable needs no at-most-one.
- **Reason** — as rule 9.
- **Assertion** — `n ≤ |vars| − j ∨ ¬reason`.
- **Hint** — `hints::Among`.
- **Offline reconstructibility** — `hinted`, provided the reconstructor derives
  the per-variable at-most-ones itself. The ones in the proof are root lines
  known to the solver by number only.
- **Proof size** — one `pol` over up to `n + 1` rows, one RUP, plus the root
  initialiser's `n` `cases` lines once.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: among-exclude

(Rule 11.)

- **Infers** — for every can-be-either variable, `X_i ≠ v` for every `v ∈ S`.
- **Fires when** — the must-match variables already reach `n`'s upper bound,
  which the invariant makes `n`'s value. The propagator then disables itself
  until backtrack.
- **Strength** — `partial`; with rule 12, `GAC` on the array.
- **Algorithm** — one `infer_all` per can-be-either variable, of `|S|` literals.
  Bounded by `|S|`, not the domain.
- **Why it is true** — the count is already met, so no further variable may
  match.
- **Proof technique** — `pol` then `RUP` per literal, ours: the `sum ≤ n` half
  plus the must-match variables' at-least-ones, as rule 9. Assuming any extra
  match pushes the sum past `n`.
- **Reason** — the array's domains plus `n`'s two bounds.
- **Assertion** — `X_i ≠ v ∨ ¬reason`, one per `v ∈ S`.
- **Hint** — `hints::Among`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — one `pol` per variable, and one RUP per value of `S`.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: among-include

(Rule 12.)

- **Infers** — for every can-be-either or must-match variable, `X_i ∉ [lo, hi]`
  for every run of its domain outside `S`.
- **Fires when** — the must-match and can-be-either variables together only
  just reach `n`'s lower bound, again `n`'s value. The propagator then disables
  itself until backtrack.
- **Strength** — `partial`; see rule 11.
- **Algorithm** — per variable, `each_interval_minus(S)` over a copy of its
  domain. In runs; the `Among` row pins it `Clean`.
- **Why it is true** — every variable that can match must, to reach the count.
- **Proof technique** — `RUP sequence`, then `pol` and `RUP`, ours. For each
  `v ∈ S`, one order atom rules it out given the range (`X_i < lo` or
  `X_i ≥ hi + 1`, picking the side `v` is on), then `pol`: the `sum ≥ n` half
  plus the at-most-ones of every other variable that can match. The comment in
  `among.cc` says why the side has to be picked explicitly: a range pins no bits
  of `X_i`, so unit propagation needs the chain.
- **Reason** — the array's domains plus `n`'s two bounds.
- **Assertion** — `X_i ∉ [lo, hi] ∨ ¬reason`, one per run.
- **Hint** — `hints::Among`.
- **Offline reconstructibility** — `hinted`, with rule 10's caveat about the
  at-most-ones.
- **Proof size** — per run, `|S|` RUPs and one `pol` over up to `n` rows.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: nvalue-upper

(Rule 13.)

- **Infers** — `n ≤ |⋃_i D(X_i)|`.
- **Fires when** — every `NValue` call.
- **Strength** — `partial`: a bound on `n` only, and a weak one. It is the
  trivial upper bound, far below what published `NValue` propagators do; see
  [Prior art](#prior-art).
- **Algorithm** — a `std::set` of every value of every domain, rebuilt every
  call: `O(Σ |D(X_i)| log)` in **values**.
- **Why it is true** — the variables cannot take more distinct values than their
  domains hold between them.
- **Proof technique** — `RUP`: every `w_v` for a value in no domain is falsified
  by its `[r]` half, and the sum row bounds `n`.
- **Reason** — the whole-scope `generic_reason`.
- **Assertion** — `n ≤ u ∨ ¬reason`.
- **Hint** — `hints::NValue`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line; the cost is the per-value encoding (#843).
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: nvalue-lower

(Rule 14.)

- **Infers** — `n ≥ max(1, |{values of fixed variables}|)`, or `n ≥ 0` for an
  empty array.
- **Fires when** — every call.
- **Strength** — `partial`: weak in the same way as rule 13. Nothing prunes the
  array: when `n`'s upper bound equals the number of distinct fixed values,
  every unfixed variable must take one of those, and `NValue` does not say so.
- **Algorithm** — a `std::set` of the fixed variables' values, per call.
- **Why it is true** — distinct fixed values are distinct values taken, and a
  non-empty array takes at least one.
- **Proof technique** — `RUP`: fixed variables force their values' `w_v`.
- **Reason** — the whole-scope `generic_reason`.
- **Assertion** — `n ≥ l ∨ ¬reason`.
- **Hint** — `hints::NValue`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: gcc-closed-cover

(Rule 15.)

- **Infers** — `X_i ∉ [lo, hi]` for every run of `X_i`'s domain outside the
  cover.
- **Fires when** — the closed propagator, under `with_closed()`, finds a domain
  not inside the cover. `domain_is_subset_of` answers "nothing to do" without
  copying, which is every call after the first per variable.
- **Strength** — `partial`: the closed restriction alone.
- **Algorithm** — `each_interval_minus` against the cover's interval set, built
  once (#877). In runs.
- **Why it is true** — a closed variable takes a cover value.
- **Proof technique** — `RUP` against the variable's `<i>_al1` row: asserting
  `X_i ∈ [lo, hi]` walks the order chain past every cover value and falsifies
  the row.
- **Reason** — `NoReason`: the conclusion holds unconditionally.
- **Assertion** — `X_i ∉ [lo, hi]`, as a unit.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line per run.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: gcc-count-lower-by-fixed

(Rule 16; both arms.)

- **Infers** — `C_j ≥ must_j`, the number of variables fixed to `V_j`.
- **Fires when** — `must_j > lb(C_j)`.
- **Strength** — `partial`: part of `bounds(Z)` on the counts.
- **Algorithm** — one pass per cover value: `in_domain` and `has_single_value`
  per variable, `O(m · n)` per call. The reason is gathered only when this
  fires, in the same variable order and from the same state.
- **Why it is true** — each variable fixed to `V_j` is one occurrence.
- **Proof technique** — `RUP` against the `<j>_ge` row.
- **Reason** — `X_i = V_j` for each such variable. Minimal.
- **Assertion** — `C_j ≥ must_j ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: gcc-count-upper-by-candidates

(Rule 17; both arms.)

- **Infers** — `C_j ≤ can_j`, the number of variables that can still be `V_j`.
- **Fires when** — `can_j < ub(C_j)`.
- **Strength** — `partial`, as rule 16.
- **Algorithm** — the rule 16 pass.
- **Why it is true** — only variables that can take `V_j` can count towards it.
- **Proof technique** — `RUP` against the `<j>_le` row.
- **Reason** — `X_i ≠ V_j` for each variable that cannot take it. Minimal.
- **Assertion** — `C_j ≤ can_j ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line.
- **Gaps** — `None.`
- **Tightness** — `Not shown.`

### Rule: gcc-saturated-capacity

(Rule 18; bounds arm only.)

- **Infers** — `X_i ≠ V_j` for every unfixed `X_i` that can take `V_j`.
- **Fires when** — `must_j = ub(C_j)`: the value's capacity is used up by fixed
  variables.
- **Strength** — `partial`.
- **Algorithm** — the rule 16 pass; the inferences are one per candidate.
- **Why it is true** — any further occurrence would exceed the count's upper
  bound.
- **Proof technique** — `RUP` against the `<j>_le` row.
- **Reason** — the fixed variables' `X = V_j`, and `C_j ≤ ub`. Minimal.
- **Assertion** — `X_i ≠ V_j ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line per removal.
- **Gaps** — `None.` The flow arm has no equivalent. It gets the same removals
  from rule 29, by a cut `pol` rather than one RUP; see [Proof
  performance](#proof-performance).
- **Tightness** — `Not shown.`

### Rule: gcc-just-met-demand

(Rule 19; bounds arm only.)

- **Infers** — `X_i = V_j` (as range removals) for every unfixed `X_i` that can
  take `V_j`.
- **Fires when** — `can_j = lb(C_j) > 0`: every candidate is needed.
- **Strength** — `partial`.
- **Algorithm** — per candidate, `each_interval_minus({V_j})`: its domain minus
  the value, as ranges. That is two for a contiguous domain, and one more than
  the domain's interval count in general (#860).
- **Why it is true** — fewer occurrences than all the candidates would fall
  below the count's lower bound.
- **Proof technique** — `RUP` against the `<j>_ge` row, through the ge-atom
  chain.
- **Reason** — the absent variables' `X ≠ V_j`, and `C_j ≥ lb`. Minimal.
- **Assertion** — `X_i ∉ [lo, hi] ∨ ¬reason`, one per run.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `offline`.
- **Proof size** — one line per run.
- **Gaps** — `None.` The flow arm has no equivalent; see rule 18.
- **Tightness** — `Not shown.`

### Rule: hall-count-lower

(Rule 20; bounds arm.)

- **Infers** — `C_j ≥ confined − (cap − ub_j)` for `j` in a contiguous run
  `[a, b]` of the sorted cover, where `confined` variables have domains inside
  `V[a..b]` and `cap` is the sum of the run's count upper bounds.
- **Fires when** — that bound exceeds `lb(C_j)`, for any pair `a < b`.
- **Strength** — `partial`: part of the arm's `bounds(Z)`.
- **Algorithm** — for every pair `(a, b)`, a pass classifying every variable as
  confined (early-exit walk, bounded by `|H| + 1`) and potential. `O(m²)` pairs
  × `n` variables × `O(|H|)`, every call. This is #1028.
- **Why it is true** — the confined variables all take values in the run; the
  other run values can absorb at most `cap − ub_j` of them; the rest take `V_j`.
- **Proof technique** — `pol` then `RUP`, ours, a generalisation of JP 3.16's
  sum. For `v ≠ j` in the run, the `<v>_le` row resolved against `C_v ≤ ub_v`
  by `add_for_literal`; the at-least-one over the run's values each confined
  variable that is not a constant still has; and `<j>_le`. The result is
  `C_j − Σ_{non-confined} X=V ≥ lower`, closed by RUP.
- **Reason** — an `ExplicitReason` built before the push when a proof is
  being written (`infer_hall_before_push`, #1196; until then `LazyReasonOver`):
  each confined variable's bounds, plus one range per gap between consecutive
  run values inside them (#936), and `C_v ≤ ub_v` for the other run values.
- **Assertion** — `C_j ≥ lower ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`: the confined variables are those
  whose bounds the reason names, and the run is `j` plus the cover values whose
  count bounds it names, plus those inside the run with a constant count, which
  it omits. When such a value sits at an end of the run, the reason does not
  say where the run ends. A sufficient set can be read off without a search:
  the confined variables' reason-domains, the named values and `j` (see the
  catalogue preamble). It need not be contiguous, since it drops constant-count
  values outside every confined variable's bounds, and the `pol` does not need
  it to be.
- **Proof size** — one `pol` over `(b − a + 1)` count rows, a bound resolution
  for each of the `b − a` others whose count is not a constant, and one
  at-least-one per non-constant confined variable (cached); one RUP.
- **Gaps** — `None.` Until #1187 a constant among the confined variables
  aborted the proof (#1046), here and in rules 22 and 23, which ask for the
  same at-least-ones. Until #1196 this rule's steps ran after its own push,
  and so did those of rules 21, 23, 25 and 28–30, which VeriPB could reject
  under aliasing (#1191); see [Proof-time state](#proof-time-state).
- **Tightness** — `Not shown.`

### Rule: hall-count-upper

(Rule 21; bounds arm.)

- **Infers** — `C_j ≤ potential − (demand − lb_j)`, the dual of rule 20:
  `potential` variables can meet the run, and `demand` is the sum of the run's
  count lower bounds.
- **Fires when** — that bound is below `ub(C_j)`.
- **Strength** — `partial`.
- **Algorithm** — as rule 20.
- **Why it is true** — the other run values need at least `demand − lb_j` of
  the potential variables, and each variable is one occurrence at most.
- **Proof technique** — `RUP sequence` and `pol`, ours, JP 3.16's dual. Per
  potential variable that is not a constant, an at-most-one over the run's
  values as negated atoms `X ≠ v` (#1187), **recovered afresh by `recover_am1`
  at `Temporary`**: one `cases` line over the atoms, where `X = v` makes every
  other `X = w` false through the encoding. (Before, `C(b − a + 1, 2)` pairwise
  RUP lemmas folded by one `pol`, or `2(b − a − 1)` pair lemmas for the
  complementary-pair block scheme, #557.) Two or more `FalseLiteral` atoms
  cannot arise here since #1187: an atom `X ≠ v` is false only for a constant
  `X = v`, and constants get no at-most-one (see Gaps, #1046). Then the summing `pol` over those, the
  `<v>_ge` rows resolved against `C_v ≥ lb_v` for `v ≠ j`, and `<j>_ge`, and the
  closing RUP.
- **Reason** — an `ExplicitReason` built before the push when a proof is
  being written (#1196; until then `LazyReasonOver`): `X ≠ v` for every run
  value and every variable that cannot meet the run, and `C_v ≥ lb_v` for the
  others.
- **Assertion** — `C_j ≤ upper ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — `potential` `cases` lines, then a `pol` and a RUP. (Before
  the `cases` line, `potential · C(|H|, 2)` pairwise lines plus a fold each,
  quadratic in cover values, #944.)
- **Gaps** — `None.` Until #1187 a constant among the potential variables got
  an at-most-one over positive atoms, and `recover_am1` could write a bare
  `0 ≥ 1` that VeriPB rejected (#1046). Rules 24 and 25 built the same
  at-most-ones, and rules 27, 29 and 30 through `emit_gcc_demand_pol`. Until
  #1196, #1191 as in rule 20.
- **Tightness** — `Not shown.`

### Rule: hall-capacity-violator

(Rule 22; bounds arm. **Dead code.**)

- **Infers** — a contradiction, when more variables are confined to a run than
  its capacity.
- **Fires when** — `confined > cap`. **It never does.** The loop over
  `j ∈ [a, b]` just above it runs first and is never empty. With
  `confined > cap`, its first `j` computes
  `lower = confined − (cap − ub_j) > ub_j`, so rule 20's inference fails and the
  propagator leaves before this line. The audit's counters saw it fire on none
  of 30 seeds of `bounds_global_cardinality_test`, nor on the four GCC corpus
  models counted (`gbac` 2016, `lot-sizing` 2019, `blocks-world`, `mondoku`).
- **Strength** — `partial`.
- **Algorithm** — as rule 20.
- **Why it is true** — pigeonhole: more variables than the run's values can hold
  between them.
- **Proof technique** — `pol` then `RUP`, as rule 23 without a removal.
- **Reason** — rule 23's literals, but still `LazyReasonOver`: a
  contradiction pushes nothing first.
- **Assertion** — `¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — as rule 23.
- **Gaps** — the justification is never exercised by anything, so nothing shows
  it is right. The contradiction it would have reported is reported by rule 20,
  whose justification is exercised.
- **Tightness** — `Not shown.`

### Rule: hall-capacity-removal

(Rule 23; bounds arm.)

- **Infers** — `X_i ≠ v` for every run value `v` and every non-confined `X_i`.
- **Fires when** — `confined = cap`: the run is a Hall interval.
- **Strength** — `partial`.
- **Algorithm** — as rule 20, plus a pass over the non-confined variables.
- **Why it is true** — the confined variables use the run's entire capacity.
- **Proof technique** — `pol` then `RUP` per removal, ours, the analogue of JP
  3.17: every `<v>_le` row in the run resolved against `C_v ≤ ub_v`, plus the
  confined variables' at-least-ones, giving
  `Σ_{non-confined, v in run} X=v ≤ 0`.
- **Reason** — the capacity reason (rule 20's, for the whole run), an
  `ExplicitReason` built before the push when a proof is being written (#1196).
  **Built again per removal**: each removal is its own one-literal `infer_all`
  with its own reason, and nothing is shared across the batch. Until #1196 it
  was a `LazyReasonOver`, materialised after each push.
- **Assertion** — `X_i ≠ v ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — **one `pol` per removal**, not per Hall set: the `pol` is
  rebuilt for each `(X_i, v)`.
- **Gaps** — `None.` Until #1187, #1046 as in rule 20; until #1196, #1191 as
  in rule 20.
- **Tightness** — `Not shown.`

### Rule: hall-demand-violator

(Rule 24; bounds arm. **Dead code**, for the mirror reason.)

- **Infers** — a contradiction, when fewer variables can meet a run than its
  demand.
- **Fires when** — `potential < demand`. **It never does**: rule 21 runs first
  for every `j` in the run, computes `upper = potential − (demand − lb_j) < lb_j`
  and fails.
- **Strength** — `partial`.
- **Algorithm** — as rule 21.
- **Why it is true** — pigeonhole, the dual of rule 22.
- **Proof technique** — `RUP sequence` and `pol`, as rule 25 without a
  removal.
- **Reason** — rule 25's literals, but still `LazyReasonOver`, as rule 22.
- **Assertion** — `¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — as rule 25.
- **Gaps** — as rule 22.
- **Tightness** — `Not shown.`

### Rule: hall-demand-removal

(Rule 25; bounds arm.)

- **Infers** — `X_i ≠ w` for every value `w` outside the run, for every
  potential `X_i`.
- **Fires when** — `potential = demand`: every variable that can meet the run
  is needed by it.
- **Strength** — `partial`.
- **Algorithm** — `each_value_mutable(X_i)`, **one value at a time over the
  whole domain**, and one inference per non-run value. This is the
  `GlobalCardinality/hall` row's `KnownTrip`.
- **Why it is true** — the run's demand uses every potential variable.
- **Proof technique** — `RUP sequence` and `pol`, ours, the dual of rule 23. It
  uses the `<v>_ge` rows resolved against `C_v ≥ lb_v`, and per potential
  variable an at-most-one over the run's values, **plus `w` for the variable
  being pruned**, recovered afresh as in rule 21 (one `cases` line each), then
  the summing `pol` and the closing RUP.
- **Reason** — the demand reason, an `ExplicitReason` built again before each
  removal's push when a proof is being written (#1196; until then lazy,
  materialised after each push).
- **Assertion** — `X_i ≠ w ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — per removed **value**: `potential` `cases` lines, a `pol` and
  a RUP. Per value of a domain, so unbounded in width.
- **Gaps** — `None.` Until #1187, #1046 as in rule 21; until #1196, #1191 as
  in rule 20.
- **Tightness** — `Not shown.`

### Rule: flow-capacity-violator

(Rule 26; flow arm.)

- **Infers** — a contradiction, when the max flow with lower bounds leaves a
  variable unassigned.
- **Fires when** — the flow is infeasible and the violator search from an
  unassigned variable grows a set of cover values whose confined variables
  outnumber their capacity.
- **Strength** — `GAC` relative to the count bounds: infeasibility detection.
- **Algorithm** — Dinic's max flow on value and variable nodes with the
  lower-bound reduction, rebuilt every call. Then alternating growth from the
  unassigned variable over value adjacency and flow: `O(m · n)` per step. Régin
  (1996) for the flow.
- **Why it is true** — as rule 22, for the set found.
- **Proof technique** — `pol` then `RUP`, by `emit_gcc_capacity_pol`
  (`justify.cc`): the cut values' `<v>_le` rows, their count upper bounds, and
  the non-constant confined variables' at-least-ones over the cut values each
  still has.
  JP 3.16's shape with capacities.
- **Reason** — `gcc_capacity_reason`: confined variables' bounds and gap ranges
  (#936), and the cut values' count upper bounds.
- **Assertion** — `¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`: the confined variables and the cut
  values with variable counts are named by the reason; cut values with constant
  counts are not, but a sufficient cut can be read off without a search (see
  the catalogue preamble).
- **Proof size** — one `pol` and one RUP, plus cached at-least-ones.
- **Gaps** — until #1187 a constant among the confined variables aborted the
  proof (#1046), here and in rule 28, which shares `emit_gcc_capacity_pol`.
  If neither violator search finds anything, the arm throws
  `UnexpectedException` rather than emit an unjustified contradiction. For a
  closed constraint whose unassigned variable has no cover value left, it
  returns without inferring, and leaves the closed propagator (rule 15) to
  refute it.
- **Tightness** — `Not shown.`

### Rule: flow-demand-violator

(Rule 27; flow arm.)

- **Infers** — a contradiction, when some cover value cannot get its lower bound
  of flow.
- **Fires when** — the flow is infeasible, rule 26's search found nothing, and
  growth from an under-supplied value finds cover values whose demand exceeds
  the variables that can supply them.
- **Strength** — as rule 26.
- **Algorithm** — as rule 26, from the value side.
- **Why it is true** — as rule 24, for the set found.
- **Proof technique** — `RUP sequence` and `pol`, by `emit_gcc_demand_pol`: the
  cut values' `<v>_ge` rows and count lower bounds, and an at-most-one over the
  cut values per non-constant supplier, recovered afresh by `recover_am1` as in
  rule 21
  (one `cases` line; a supplier with one atom gets a single vacuous RUP line
  instead). Then the summing `pol` and the closing RUP.
- **Reason** — `gcc_demand_reason`: `X ≠ v` for every cut value on every
  variable that cannot meet the cut, and the cut values' count lower bounds.
- **Assertion** — `¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — `suppliers` `cases` lines, a `pol` and a RUP.
- **Gaps** — `None.` Until #1187 `emit_gcc_demand_pol` built the same
  positive-atom at-most-ones as rule 21, so a constant supplier could make the
  proof write a bare `0 ≥ 1` (#1046). #1046's sweep saw rejections only at
  `BC`. With the abort fixed, #1187's sweep also found rejections at `GAC`, and
  #1187 added the smallest such instance as a `GAC` test row.
- **Tightness** — `Not shown.`

### Rule: flow-capacity-cut

(Rule 28; flow arm.)

- **Infers** — `X_i ≠ V_j` for an edge with no flow between two strongly
  connected components of the residual graph, when the source is reachable from
  `X_i`.
- **Fires when** — after a feasible flow, for each such edge.
- **Strength** — `GAC` on the array relative to the count bounds (with rules 29
  and 30).
- **Algorithm** — an iterative Tarjan over the residual graph, rebuilt every
  call. Then, **per pruned edge**, a breadth-first reachability from the
  variable to extract the cut, and a pass classifying every variable as confined
  or not. `O(edges)` per pruning, in values.
- **Why it is true** — the cover values not reachable from the variable are
  full: every maximum flow saturates them, so no flow can route through this
  edge.
- **Proof technique** — `pol` then `RUP`, by `emit_gcc_capacity_pol` over the
  unreachable values and their confined variables; JP 3.17's shape.
- **Reason** — `gcc_capacity_reason`, an `ExplicitReason` built before the
  push when a proof is being written (#1196; until then lazy).
- **Assertion** — `X_i ≠ V_j ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`. The reason names the cut, apart
  from any cut values with constant counts, and a sufficient cut including
  `V_j` can be read off without a search (see the catalogue preamble). So a
  reconstructor need not rebuild the residual graph to find it.
- **Proof size** — one `pol` and one RUP per pruning. The cut is rebuilt per
  pruning and not shared across the edges it would explain.
- **Gaps** — `None.` Until #1187, #1046 as in rule 26; until #1196, #1191 as
  in rule 20.
- **Tightness** — `Not shown.`

### Rule: flow-demand-cut

(Rule 29; flow arm.)

- **Infers** — `X_i ≠ V_j` for a no-flow edge between components, when the
  source is **not** reachable from `X_i`.
- **Fires when** — as rule 28.
- **Strength** — as rule 28.
- **Algorithm** — as rule 28; the cut is the cover values reachable from the
  variable.
- **Why it is true** — the cover values in the cut are at their lower bounds and
  need every variable that can supply them, this one included.
- **Proof technique** — `RUP sequence` and `pol`, by `emit_gcc_demand_pol` as
  rule 27, with the pruned variable's at-most-one extended by the pruned value.
- **Reason** — `gcc_demand_reason`, an `ExplicitReason` built before the
  push when a proof is being written (#1196; until then lazy).
- **Assertion** — `X_i ≠ V_j ∨ ¬reason`.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — per pruning, `potential` `cases` lines, a `pol` and a RUP
  (`potential · C(|cut|, 2)` pairwise lines plus folds before the `cases`
  line). **This is the rule that makes the flow arm's proofs large.** On `frequency_square 12 --all` all 4,916 of the arm's prunings are
  this rule. The bounds arm makes the same prunings with rules 18 and 19, at one
  RUP each.
- **Gaps** — `None.` Until #1187, #1046 as in rule 27; until #1196, #1191 as
  in rule 20.
- **Tightness** — `Not shown.`

### Rule: flow-non-cover-removal

(Rule 30; flow arm.)

- **Infers** — `X_i ≠ w` for every non-cover value `w` of an open constraint's
  variable, when the variable cannot route through the dummy value.
- **Fires when** — the dummy edge carries no flow and crosses components.
- **Strength** — as rule 28.
- **Algorithm** — reachability for the cut, then
  `each_value_mutable(X_i)`, **one value at a time over the whole domain**,
  removing each non-cover value (#876's unbounded site). **This is also where
  #1026 lived**: the cover test was a binary search over a cover only sorted
  under `BC`, so a cover value could be taken for a non-cover one and removed.
- **Why it is true** — the cut's cover values need this variable, so it cannot
  take a value outside the cover.
- **Proof technique** — `RUP sequence` and `pol` per value, by
  `emit_gcc_demand_pol` as rule 29, with the pruned value added.
- **Reason** — `gcc_demand_reason`, an `ExplicitReason` built again before
  each value's push when a proof is being written (#1196; until then lazy).
- **Assertion** — `X_i ≠ w ∨ ¬reason`, per value.
- **Hint** — `hints::GlobalCardinality`.
- **Offline reconstructibility** — `hinted`.
- **Proof size** — rule 29's per removed **value**, over a whole domain.
  Unbounded in width. Removing the non-cover values as runs, with one
  derivation for the batch, would fix both halves.
- **Gaps** — `None.` Until #1187, #1046 as in rule 27; until #1196, #1191 as
  in rule 20. Before #1030 the rule removed cover values on
  an unsorted cover, and VeriPB rejected the justification. That was a
  soundness bug in the propagator, which the proof caught; not a gap in the
  logging.
- **Tightness** — `Not shown.`

## Evidence

### Tests

**What exists.**

| Lane | Harness | Checked consistency | Covers |
|---|---|---|---|
| `count_constraint` | `solve_for_tests_checking_consistency` | `y` `GAC`, `n` `BC`, array `GAC` | random rows over `y` variable and constant; #254's degenerate rows; `run_dup_count_test` (a repeated array variable) and `run_count_result_in_array_test` via plain `solve_for_tests`; from #1205, `count_test`'s own `run_aliased_count_test` (eight rows: `n` as `y` or a view of it, `y` among the positions, `n` among the positions, with constants; plain `solve_for_tests`, no consistency check, under the harness's branching and then the default one), and from #1364 three more rows reaching #1304 |
| `count_constraint_view_mixed`, and from #1208 `…_view_mixed_late` | as above, positions wrapped in views; the late lane registers every view after the constraint | as above | |
| `among_constraint` | `solve_for_tests_checking_consistency` | `n` `GAC`, array `GAC` | random `S` in `[−10, 10]`; #254's rows; `run_dup_among_test`, `run_self_ref_among_test`; from #1365, `run_aliased_among_test` (nine rows: `n` among the positions over value-list domains wider than 100 values, directly and through views, and one control at exactly 100; plain `solve_for_tests`, under the harness's branching and then the default one) |
| `among_constraint_view_mixed`, `…_view_mixed_late` | as above | as above | #1208's PR reports the late lane failing on the proof code before it (#1200) |
| `n_value_constraint` | plain `solve_for_tests` | **none** | random rows; constant arrays; `run_dup_n_value_test`; from #1109, `n_value_test`'s `run_aliased_count_test` (`n` an array position or a view of one, three rows needing a second run), not the `count_test` function of the same name |
| `n_value_constraint_view_mixed`, `…_view_mixed_late` | as above | none | |
| `bounds_global_cardinality_constraint` | `solve_for_tests_checking_consistency` | array and counts `BC` | fixed rows (Hall sets, holes, spans across zero, #557), #254's rows, 24 random rows; from #1187, #1046's two models and a separate block of 24 random rows mixing constants into the array; from #1196, `run_aliased_views_test` (two fixed and 16 random rows over a variable and views of it) and `run_magic_sequence_test` (`n` = 4–7, open and closed); from #1199, `run_aliased_counts_test` (three rows); these three by plain `solve_for_tests`, with no consistency check, under the harness's branching and then the default one |
| `gac_global_cardinality_constraint` | as above | array `BC`, counts none (#413) | the same shapes at `GAC`, the aliased and magic-sequence lanes likewise unchecked; from #1030 also three unsorted-cover rows, and random rows with shuffled covers; from #1187 a third fixed constant row, the smallest instance a sweep found reaching a constant's at-most-one at `GAC` |
| `view_registration` (from #1208) | its own | — | #1200's `GlobalCardinality` instance at `BC` and `GAC` with a linear row over its view posted after it, and `maximise(x)` / `minimise(−x)` with `Among` over `−x` among others |
| `scp_chain_*` (14) | `run_scp_chain.bash` | — | see [Cake conformity](#cake-conformity) |
| `xcsp_count`, `xcsp_count_among`, `xcsp_n_values`, `xcsp_cardinality{,_occvars,_intervals,_repeated}` | cached solution counts | — | the XCSP3 bindings |
| `minizinc-{count,countops,among,nvalue,globalcardinality,…closed,…lowup,…repeated,…repeatedclosed}` | `run_minizinc_test.bash`, against Gecode | — | the MiniZinc bindings |
| `minizinc-{countaliased,countaliasedboth,countaliasedvoi}` (#1205), `minizinc-countaliasedsurvivor` (#1364), `minizinc-amongaliased` (#1365), `minizinc-globalcardinality{constant,constantclosed}` (#1187), `minizinc-globalcardinalitymagic` (#1196) | as above, with proofs and `--fzn-pattern` | — | #1201's, #1304's, #1308's, #1046's and #1191's MiniZinc shapes |
| `large_domain_audit` rows | guard build only | — | see [Interval efficiency](#interval-efficiency) |

The harness's `BC` is `bounds(Z)`: a support need only lie within its partners'
bounds. VeriPB runs in every data-driven lane whenever it is on the path, for
the `proofs = true` half of each instance list. Every lane is seeded
(`establish_and_announce_seed`) and byte-reproducible with `--seed=N`.

**Runtime caps.** The suite-wide default caps (300 solutions, 1,500 search nodes
per solve, `GCS_TEST_CAP_DEFAULTS`) apply to every lane here, and none of this
family's lanes sets or clears one. **They fire.** Measured with a local-only
print in `solve_for_tests_with_callbacks`, the caps passed in the environment,
over three reseeded runs: `count_constraint` 16, 14 and 14 solves truncated;
its view lane 10, 12 and 8; `among_constraint` 4, 2 and 4; its view lane 2, 2
and 4; `n_value_constraint` 4, 2 and 8; its view lane 4, 4 and 6; both GCC
lanes 0. A truncated solve checks soundness and a partial proof only. The
figures in this document come from a build with `-DGCS_TEST_CAP_DEFAULTS=OFF`,
where every solve runs to completion: 43/43 of the family's lanes pass at
`347e2f8c` with MiniZinc 2.9.7, `cake_pb_cp` and `opbdiff` on the path, and
925/925 of the whole suite on #1030's branch.

**Real instances ported:** none. The corpus models used below live outside the
tree.

**Tightness:** no mutation lane exists for any rule; see the catalogue
preamble.

**Rules the tests reach.** Counted by a local-only counter at every rule site,
seed 1, at `347e2f8c`, before the rows added since; not re-counted.
`count_test` reaches all eight of `Count`'s rules (rule 5 16 times, rule 6 16
times); `among_test` all four; `n_value_test` both;
`gac_global_cardinality_test` rules 15–17 and 26–30. `bounds_global_cardinality_test`
reaches 15–21, 23 and 25, **and never 22 or 24, over 30 seeds**. Those two are
unreachable; see their entries.

**What the tests do not cover**, which is the point of this section:

- **An unsorted cover under `GAC`**, until #1030 added rows for it. Every test
  row built its cover ascending, from a `std::set` or by hand. That is how #1026
  survived from `55783337` in July to this audit. A random differential found
  it in its first 2,000 instances.
- **A constant among `GlobalCardinality`'s variables**, until #1187. At the
  audit, and at `00797a97` where #1046 was found, both GCC tests used constants
  only in rows where every variable is a constant, which are decided at the
  root with no Hall justification. No row mixed a constant with variables,
  which is how #1046 got past this audit. #1030 added one such row to the
  `GAC` test; whether it reached a justification involving the constants was
  not checked. In #1046's random sweep at `00797a97`, with about a third of the
  variables constant, 127 of 300 proof-logged runs aborted, 8 more were
  rejected by VeriPB, and 165 verified. #1187 added #1046's two models to both
  tests, a third row to the `GAC` one, a block of 24 random mixed rows to
  each, and two MiniZinc lanes.
- **`GlobalCardinality` over repeated variables or views**, until #1196 and
  #1199. This audit's differential (6,000 instances against brute force, 600
  with VeriPB) found nothing, and was not in the tree; #1191 and #1197 were
  found later. Both tests now post aliased views, aliased counts and the magic
  sequence. There is still no GCC `_view_mixed` lane, so no rule is run with
  every position wrapped.
- **`Count` with `y` inside its own array**, until #1205. The audit's
  differential (3,000 plus 300 verified, as itself, an offset view or its
  negation) was clean and not in the tree; #1201 was found later, with `n` as
  `y`. `run_aliased_count_test` now posts `y` among the positions as itself
  only, `n` among the positions, and `n` as `y` or a view of it; until #1364
  none of its rows with `n` as `y` hit #1304, and #1364 added three that do.
  Until #1365 no `Among` lane posted `n` among the positions over a range wider
  than 100 values (#1308); `run_aliased_among_test` now does, directly and
  through views.
- **`NValue` has no consistency check at all**, and no test would notice if it
  pruned less. It prunes little enough that this is not much of a gap.
- **The flow arm's scale.** At the audit every `GAC` test instance had at most
  four variables and three cover values; the random rows, at most three and
  two. The rows added since reach seven of each (the magic sequence at
  `n = 7`), and the mixed-constant rows four variables and five cover values.
  `frequency_square` is still the only larger `GAC` caller, and it is an
  example, not a ctest lane.
- **`|S|` and `m`.** The widest `S` any lane posts is a handful of values, and
  the largest cover seven (the magic sequence; three at the audit). Both are
  where this family's costs are.
- **`Count`'s constant-`y` shape** is tested, but nothing measures its
  per-call cost or its wake count. #1029 had to find it from the corpus.
- **The MiniZinc shape lanes of #1006** cover `all_different`'s globals only.
  Step 3, which includes `global_cardinality*`, has not started.

### Benchmarks and examples

- **`examples/frequency_square`** is the family's own benchmark: a
  `GlobalCardinality` over every row and column of a partially filled square,
  cover `1..n`, with `--consistency bc|gac` (default `gac`). The defaults finish
  in milliseconds, and `--all` beyond `12` explodes. The right sizes:
  - for **CPU**: `12 --holes 5 --all --seed 2` (27,759 recursions, 2.7 s at
    `GAC`) and `12 --holes 5 --lambda 3 --all` (41,913 recursions, 2.6 s);
  - for **proofs**: `12 --all` (569 recursions, 282 solutions, 86,014 proof
    lines at `GAC`, VeriPB 0.8 s).
- **MiniZinc Challenge models**, one instance of each, flattened with our
  `mznlib`: `Count` in 30 models, `GlobalCardinality` in 23, `NValue` in 5,
  `Among` in none. The `Count`-dominated ones are `league`,
  `on-call-rostering`, `gfd-schedule`, `ptv`, `jp-encoding` and `roster`; only
  `roster` (2011, 2015 and 2023) finishes inside a minute. The GCC ones that
  are usable to the Nth solution are `gbac` (2016, 2017, 2020), `lot-sizing`
  2019, `chessboard` 2023, `community-detection` 2024 and `mondoku` 2025.
- **No example posts `Count`, `Among` or `NValue`.**

Never run `frequency_square --all` above size 12 uncapped.

### CPU performance

All figures in this section: `347e2f8c` plus two local-only switches in
`fzn_glasgow.cc` (not on any branch), Release, GCC 15.2.0, `-DGCS_WERROR=ON`,
fataepyc-09 (2 × EPYC 7643, boost off, flat 2.3 GHz), `taskset`-pinned with
memory bound to the core's node, 2026-09-23. The corpus runs are **one run
each**; the `frequency_square` runs are the minimum of three.

**Where the family is the cost.** Share of propagation time
(`GCS_PROPAGATOR_STATS=time`, 20 s, unpinned survey):

| Model | Class | Share of calls | Share of time |
|---|---|---|---|
| 2012 league | `Count` | 58.9% | 96.4% |
| 2019 ptv | `Count` | 54.4% | 99.9% |
| 2018 on-call-rostering | `Count` | 27.8% | 91.4% |
| 2016 gfd-schedule | `Count` | 18.4% | 87.4% |
| 2017 jp-encoding | `Count` | 3.3% | 86.1% |
| 2015 roster | `Count` | 72.6% | 78.2% |
| 2019 lot-sizing | GCC bounds | 1.7% | 77.9% |
| 2022 gfd-schedule | `NValue` | 0.9% | 41.9% |
| 2015 gfd-schedule | `NValue` | 0.4% | 30.8% |

**Measured in #1109's pull request, not in this audit**, so not to be put in a
table with the figures here: at a fixed search prefix with identical nodes,
failures and solutions, #1109's change (no wake on `n`, plus the idempotence
claim, which also spares a run being re-woken by inferences it had already
seen) cut `NValue` calls by 26% on
`gfd-schedule` 2015, 27% on 2022 and 20% on `physician-scheduling` 2021, and
`instructions:u` by 5.0%, 7.9% and 0.1%. Wall clock was not measured. The two
`NValue` shares above are from before it.

**The wrapper A/B.** Each constant-valued `Count` posted as itself, as
`Among({c})`, or as a one-value `GlobalCardinality` at `BC` and at `GAC`.
Solution sequences agree under all four on every model, over the solutions
each run found; on 2018 `gfd-schedule` no run found one, and on `ptv` the GCC
`GAC` run found none, so there the comparison is empty. The node counts are
identical on the two that finish (`roster` 2011: 1,812; 2015: 2,605). That is
what was checked: the trees were not compared node by node,
and different failed subtrees could give the same solutions and totals. Nodes
explored in 30 s:

| Model | `Count` | `Among({c})` | GCC `BC` | GCC `GAC` |
|---|---|---|---|---|
| 2012 league | 55,373 | 96,080 | 93,633 | 23,466 |
| 2013 on-call-rostering | 129,169 | 166,264 | 239,959 | 52,533 |
| 2018 on-call-rostering | 248,305 | 337,704 | 485,182 | 104,631 |
| 2016 gfd-schedule | 17,704 | 33,011 | 65,634 | 5,033 |
| 2018 gfd-schedule | 58,929 | 65,133 | 168,103 | 14,863 |
| 2019 ptv | 3,035 | 1,939 | 9,991 | 770 |
| 2014 jp-encoding | 137,266 | 156,186 | 120,339 | 83,423 |
| 2017 jp-encoding | 23,330 | 35,696 | 32,253 | 11,558 |
| 2019 lot-sizing | 81,204 | 85,204 | 91,140 | 57,088 |

`perf` on `league` under `Count`: `optional_single_value` 16.8%, `in_domain`
14.2%, the propagator 11.2%, `domains_intersect` 4.0%. That is the four passes
per call #1029 describes. On `ptv`, `Among` is slower than `Count`, because of
its per-call reason and scope copy; only the GCC `GAC` spelling is slower
still. The 2014 `jp-encoding` row, where the GCC
is slower than `Count`, is a single run and wants repeating.

**The one-value cover reverses the two GCC arms.** In every row the `BC`
spelling explores more nodes than the `GAC` one, from 1.4 times (`jp-encoding`
2014) to 13 times (`gfd-schedule` 2016 and `ptv`). The likely reason, not
profiled: a one-value cover has no pair of cover values, so `BC`'s Hall
search, which is its cost below, does nothing, while the flow arm still builds
its network every call. The headline
that `GAC` is faster holds for the multi-value covers measured next, not for
this shape. #1028's experiments need one-value and small-cover controls for
that reason.

**The two GCC arms over covers of several values**, time to the Nth solution.
The node counts are equal except on `frequency_square`, where `GAC` prunes a
little more, and the solution sequences agree; the trees were not compared node
by node:

| Instance | N | nodes (`BC` / `GAC`) | `BC` | `GAC` |
|---|---|---|---|---|
| `frequency_square 12 --holes 5 --all --seed 2` | all 13,608 | 27,779 / 27,759 | 11.70 s | 2.67 s |
| `frequency_square 12 --holes 5 --lambda 3 --all` | all 20,543 | 41,921 / 41,913 | 6.00 s | 2.58 s |
| 2016 gbac | 15 | 969 | 1.20 s | 1.07 s |
| 2017 gbac | 23 | 7,717 | 1.82 s | 1.54 s |
| 2019 lot-sizing | 29 | 26,919 | 10.60 s | 2.93 s |
| 2020 gbac | 92 | 143,714 | 27.58 s | 20.94 s |
| 2023 chessboard | 10 | 147,934 | 12.53 s | 9.38 s |
| 2024 community-detection | 46 | 573 | 10.99 s | 11.28 s |
| 2025 mondoku | all | 20,367 | 2.83 s | 2.27 s |

Only on `frequency_square` does `GAC` prune more, by 20 and 8 recursions. At
fixed time, where the node counts cannot be compared, the gaps widen with the
cover: `oocsp_racks` (cover 30) 6,357 against 133,784 nodes,
`evm-super-compilation` (cover 54) 2,346 against 121,910. A synthetic `m`
variables over `[1, m]` with cover `1..m`, root to first solution, proofs off:
0.38 s against 0.017 s at `m = 40`, 9.58 s against 0.13 s at 80, 275 s against
1.17 s at 160. This is #1028.

**What these benchmarks do not exercise.** From the rule counters:

- `Count`'s constant-`y` models reach rules 1, 2 and 8 only. `ptv` reaches just
  1 and 2. `amaze`, with a variable `y`, adds 3 and 7. **Rules 4, 5 and 6 are
  reached by no corpus model**, only by the test.
- `frequency_square` at `GAC` reaches rule 16 and **rule 29 alone** (4,916
  prunings); at `BC`, rules 16, 18, 19, 23 and 25, mostly 18 and 19.
- The GCC corpus models reach 16–21, 23 and 25 at `BC`. `blocks-world` reaches
  only 16–18.
- `NValue`'s two models reach both its rules; they are all it has.
- Nothing reaches rules 22 and 24, which cannot fire.

A per-inference cost quoted from any of these is an average over those rules.

**Cross-solver.** `Not measured.` #868 is open for the whole arc; for this
family, the right target is `frequency_square` against Gecode's
`count`/`gcc` with `ICL_DOM`.

### Proof performance

`347e2f8c`, same machine, VeriPB 3.0.2.

**`frequency_square 12 --all`**, both arms, with the same recursion and
solution counts (569 and 282):

| Arm | OPB rows | proof lines | size | VeriPB | solve | `rup` / `pol` / `del` | at `inferences`: lines, GCC assertions |
|---|---|---|---|---|---|---|---|
| `GAC` | 4,321 | 86,014 | 3.7 MB | 0.80 s | 0.13 s | 36,001 / 17,009 / 30,149 | 8,040, 4,919 of 5,770 |
| `BC` | 4,321 | 10,966 | 1.2 MB | 0.45 s | 0.28 s | 5,817 / 899 / 1,216 | 7,951, 4,830 of 5,681 |

**Re-measured at `0a5b4ec6`** (fataepyc-10, pinned, one run each): OPB rows,
proof lines, the `rup` / `pol` / `del` counts and the `inferences`-level
columns are identical under both arms, and so are the recursions and
solutions. The proofs are 3,693,423 and 1,183,863 bytes, still 3.7 and 1.2 MB,
and VeriPB took 0.77 s and 0.44 s. The solve times were not re-taken. So
#1187, #1196 and #1208 changed nothing in these two proofs' line counts.

`GAC`'s proof has about 7.8 times as many lines as `BC`'s, is about 3.1 times
the size in bytes, and takes about 1.8 times as long to check. Those are three
different outcomes, and "eight times" below always means lines.

**Own against shared.** In the OPB the family is small: 288 of the 4,321 rows
are the 24 constraints' count rows, and 4,032 are the literal definitions. In
the proof it is the other way round. The search counts and the search lines are
the same under both arms, and the inference counts at `inferences` differ by 2%.
So the difference between the arms, about 30,000 `rup`, 16,000 `pol` and
29,000 `del` lines, is the flow arm's own justifications: rule 29's per-pruning
at-most-ones, recovered afresh (#944). At `inferences` the GCC assertions are
85% of the proof's assertions under both arms.

**The same constraint under three spellings** (`roster`, finishes):

| | OPB rows | proof lines | VeriPB |
|---|---|---|---|
| 2011, `Count` / `Among({c})` / GCC | 18,975 / 10,407 / 10,407 | 74,582 / 62,778 / 57,111 | 11.9 / 7.4 / 7.1 s |
| 2015, `Count` / `Among({c})` / GCC | 21,072 / 11,552 / 11,552 | 60,268 / 44,378 / 40,903 | 14.0 / 7.7 / 7.2 s |

All six verify. `Count`'s extra rows are its three flags per position, which
are cake's encoding, so #1029 does not touch them.

**`Among`'s root scaffolding** is the table under
[Initialisation](#initialisation-and-global-data): 3,009,120 lines, 120 MB, at
`|S| = 1,000` over three variables. It was quadratic in `|S|`, and doubled by a
proof comment per pair; since `recover_am1` became a `cases` line it is one
line per variable.

**The test lanes at both assertion levels** (seed 1, every proof kept; at
`347e2f8c`, and not re-measured; every lane here but `among_test` has gained
rows since, from #1030, #1109, #1187, #1196, #1199 and #1205):

| Lane | proof lines, `Off` | proof lines, `inferences` | family assertions |
|---|---|---|---|
| `count_test` | 104,562 | 62,912 | 2,245 |
| `among_test` | 26,818 | 15,654 | 986 |
| `n_value_test` | 37,565 | 30,354 | 2,448 |
| `bounds_global_cardinality_test` | 6,302 | 2,123 | 374 |
| `gac_global_cardinality_test` | 5,261 | 1,714 | 350 |

Every family assertion is bare. The others, which in the `Count` lane outnumber
the family's (13,054 `backtrack` and 6,527 `solx_block` against 2,245), are
search and enumeration lines, and in the GCC lanes `in` from the holey
variables the tests build.

**Too large to verify:** none found, but `Among` comes close for its size. At
`|S| = 1,000` over three variables the proof verifies, and VeriPB takes
**4 min 30 s** on an instance solved in four search nodes, all of it the root
initialiser. The flow arm's proofs at `m = 40` (1.1 million lines to the first
solution) were not checked.

## Status, gaps, and next steps

### Proof-logging gaps

`None` is known, as at `0a5b4ec6`. The one found between, #1308, rule 9's
lower bound on `n` when `n` is a position over a range wider than 100 values,
is fixed by #1365 (see [Proof-time
state](#proof-time-state)). #1304's rejected proofs were not a gap: the pruning
itself was wrong there, and VeriPB was right to refuse it, until #1364 (see
[Rule: count-array](#rule-count-array)). Five found after this audit and
before `0a5b4ec6` are fixed: #1046 (a constant in `GlobalCardinality`'s array,
#1187), #1191 and
#1197 (`GlobalCardinality` under aliasing, #1196 and #1199), #1200 (a view
registered by a later constraint, #1208) and #1201 (`Count` under aliasing,
#1205); see [Variable kinds and views](#variable-kinds-and-views) and
[Proof-time state](#proof-time-state). Every inference in the family is
justified, nothing is asserted, and no propagator changes strength when proofs
are on. #1193 is not a gap in this sense: the proofs verify against our OPB,
and fail only workflow 2's check against cake's (see [Cake
conformity](#cake-conformity)). Besides the route `Count`'s and GCC's
pushing rules, and since #1365 `Among`'s lower bound, take (`infer_all` when a
proof is being written; see [Proof-time state](#proof-time-state)), the one thing a proof changes is
whether `Among`'s root initialiser runs, and that initialiser only adds
scaffolding.

Two qualifications. Rules 22 and 24 have justifications that nothing has ever
run, because the rules cannot fire; they are not gaps, since the
contradictions they would report are reported, with exercised justifications, by
rules 20 and 21. And two comments still say otherwise:
`bounds_global_cardinality.cc`'s "These two true facts are asserted" and
`gac_global_cardinality.cc`'s "Demand-driven infeasibility … is still
asserted". Both date from before `ce47d70a` (2026-06-04), which removed the
family's last assertion. A third stale comment, in the flow arm's
closed-deferral branch, says "the per-variable In constraint certifies this";
no `In` has been posted since `76c8eeab`, and it is the closed propagator
(rule 15) that does. All three corrected by #1396.

### Known limitations

- **Workflow 2 fails on a {0,1} variable** (#1193): `GlobalCardinality`'s Hall
  `pol`s over one with both its values in the set, and `Among`'s `pol`s over a
  sum row holding one with both its values in `S`, verify against our OPB but
  not against cake's.
- **`GlobalCardinality`'s default is slow on large covers.** Posting it at
  `consistency::GAC` from C++ is faster or level on every multi-value cover
  measured, but gives proofs with about eight times as many lines (#1028). On a
  one-value cover `BC` is the faster, by up to 13 times in nodes per second.
  Neither front end can ask for `GAC`.
- **`GlobalCardinality` at `GAC` is only arc consistent relative to the counts'
  bounds.** A count domain with holes is treated as its hull (#413), which is
  deliberate: full GAC there is NP-hard.
- **`Count` is slow on its most common shape**, a constant value of interest
  (#1029). It propagates correctly but costs 1.4 to 3.7 times what the same
  constraint does written as a one-value `GlobalCardinality`.
- **`NValue` propagates weakly**: bounds on the count from the union of domains
  and the fixed values, and nothing on the array. It is unusable on wide domains
  even with proofs off (#843).
- **A value of interest with a wide domain** makes `Count` walk every value of
  it, on every call.
- **No reified form** of any of the four.
- **XCSP3 `nValues` over an empty list** would get an empty count domain. Not
  checked whether the parser can produce one.

### Next steps

Ranked by what they buy for what they cost.

1. **#1046 — constants in `GlobalCardinality`'s array.** **Done by #1187**,
   which took one option from each pair: it keeps constants out of the sets
   the justifications sum, rather than giving the tracker's constant case an
   answer, and converts GCC's calls to the negated convention `recover_am1`'s
   shortcut assumes, rather than making the shortcut polarity-aware. It added
   the mixed rows to both tests, and two MiniZinc lanes. (Step 1 used to be
   #1030, which merged on 2026-09-23.)
2. **#1029 — make `Count` fast on a constant value of interest.** One pass for
   `must` and `might`, then the bounds and #996's pruning. Watch `n`
   `on_bounds` in that case. The one-value GCC shows 1.4–3.7 times as many nodes
   per second is available on seven of nine models, on the constraint the
   corpus uses most. Medium cost; the variable-value path stays as it is.
3. **#1028 — `GlobalCardinality`'s default arm.** Experiments at several scales,
   proofs on and off separately, including one-value and small covers, where
   `BC` is the faster. Three options, not exclusive:
   - flip to `GAC`, now that #1030 has merged;
   - give the `GAC` arm rules 18 and 19 first, so the prunings they make cost
     one RUP instead of a rule 29 cut (on `frequency_square` that is all 4,916
     of them);
   - replace rules 20–25 with a real bounds-consistent algorithm. Quimper et
     al. (2003) filter the assignment variables against fixed occurrence
     limits. The count variables here are filtered too, by rules 20 and 21: for
     `x1, x2 ∈ 1..2`, cover `{1, 2}`, `c1 ∈ 0..2` and `c2 ∈ 0..1`, both bounds
     of both `x`s have support, but rule 20 derives `c1 ≥ 1`. A replacement has
     to keep that, or say what strength it gives up and measure it. It also has
     to account for redoing the limits' preprocessing when the counts' bounds
     change.
4. **`NValue`, three small fixes, unfiled.** Build `_possible_values` in
   `define_proof_model`, not `prepare()`, which removes all its per-value work
   with proofs off. Take rule 13's count from an interval union rather than a
   `std::set` of values. The whole propagator was 31–42% of propagation time on
   `gfd-schedule` before #1109; how much of that the `std::set` is was not
   profiled, so no speedup is claimed. And say, in the class comment at least,
   how weak it is. #1053, filed by review, added two more, both done by #1109:
   it no longer wakes on `n`, and it claims idempotence. A real propagator
   (Bessiere et al.'s bounds, or Beldiceanu's pruning for the at-most side) is
   a project, not a fix; the encoding is #843.
5. **`Among`, two cheap fixes, unfiled.** Build the per-call reason lazily over
   a prebuilt `generic_reason`, as `Count` and `NValue` do, and stop copying the
   scope to partition it. On `ptv` with proofs off, `materialise_generic` is
   12.5% of the run and `memmove` 10.7%, but the profile does not say how much
   of the `memmove` is the scope copy and how much the reason's, so that is
   where the time goes, not what the fix would save. Then make the root
   initialiser lazy: it writes one `cases` line per variable whether or not
   rules 10 or 12 fire. (Its per-pair proof comments and pairwise at-most-ones
   went when `recover_am1` became a `cases` line.) `Among` is in no corpus
   model, so this is low priority.
6. **`GlobalCardinality` tidying, unfiled.** Delete rules 22 and 24, or reduce
   each to a comment saying why it cannot happen, and correct the three stale
   comments under [Proof-logging gaps](#proof-logging-gaps) (done by #1396). Make rules 23 and 28 one `infer_all` per Hall set or cut instead of
   one `pol` per removal.
   Make rules 25 and 30 remove ranges rather
   than values (#876, and the `GlobalCardinality/hall` `KnownTrip`); both need
   a range-shaped justification, which is why #860 left them.
7. **Tests.** Add a GCC view and aliasing lane: **partly done** by #1196 and
   #1199, whose aliased-view, magic-sequence and aliased-count lanes run inside
   both GCC tests, and by #1208's `view_registration`; there is still no GCC
   `_view_mixed` lane. Add `Count` rows with `y` in the array: **done by
   #1205**, as itself, not through a view. Still to do: large-domain rows for
   the `GAC` arm (#876), and a row varying `|S|` and `m`. The differentials in
   this audit are the templates. Consider `frequency_square` as a lane at
   `12 --all`: it is the only larger instance either arm sees.
8. **Gathering constant `Count`s over one array into one `GlobalCardinality`**
   would add Hall reasoning where `league`, `gfd-schedule` and
   `on-call-rostering` have none. Not measured. If it ever pays, it belongs in a
   presolver, which can certify the rewrite, never in a front end.
9. **#868** — cross-solver, against Gecode's `count` and `gcc` on
   `frequency_square`.

## Prior art

Not re-checked against the papers for this document; the attributions are the
standard ones.

- **`Among`** was introduced in CHIP (Beldiceanu and Contejean, 1994). GAC on
  it is polynomial and simple, which is what `among.cc` does (Bessiere et al.,
  *Among, common and disjoint constraints*, 2005).
- **`GlobalCardinality`**: Régin's flow-based GAC (AAAI 1996) is the flow arm.
  Quimper, van Beek, López-Ortiz, Golynski and Sadjad (CP 2003) gave the
  linear-time bounds-consistent algorithm, which the bounds arm is **not**. GAC
  that also respects the count variables' domains is NP-hard, which is why the
  flow arm works relative to the counts' bounds.
- **`NValue`**: Pachet and Roy (1999); Beldiceanu (2001) for pruning the
  at-most side; Bessiere, Hebrard, Hnich, Kiziltan and Walsh (*Constraints*,
  2006) for the NP-hardness of GAC and the bounds algorithms. Ours implements
  none of it.
- **Proof logging.** McIlree's thesis gives the encodings of `Count` and
  `NValue` (Encoding Procedures 3.7 and 3.8), and `AtMostInValues`, which is
  `Among`'s shape, as a smart-table decomposition (Encoding Procedure 4.12). It
  gives justification procedures for none of the four. The GCC Hall and flow
  justifications here generalise its JP 3.16 and 3.17 from matchings to flows
  with capacities, and the capacity/demand duality and the count-bound
  resolution are ours. Whether any earlier VeriPB or other certifying work
  covered a global cardinality constraint was not surveyed.

## Further reading

- [`all_different.md`](all_different.md): the Hall-set proofs this family's
  flow arm generalises, the tracker's cached at-least-ones, and why
  justifications reading `state` are safe under `infer_all`.
- [`constraints.md`](../constraints.md) (Justifications): when an `emit` that
  reads the state runs, before or after the push, on the single-literal and
  `infer_all` paths (#1165, #1191, #1201).
- [`justification-techniques.md`](../justification-techniques.md): JP 3.16 and
  3.17 and the unit-propagation facts under them.
- [`large-domains.md`](../large-domains.md): the H1c (`Count`), H2 and H2′
  (`NValue`) hazards, and `GlobalCardinality` as "the canonical
  counterexample" to defaulting to `BC`.
- [`optional-interior-pruning.md`](../optional-interior-pruning.md): what the
  `Holes affect` column is for.
- #413 on why the flow arm ignores count holes; #922 on repeated cover values;
  #966 and #996 on `Count`'s value-of-interest and array pruning.

## Developer commentary

**A comment stating an invariant is a claim about every path.** "`values` is
sorted and distinct (`GlobalCardinality::sort_cover_values`)" was true of the
path its author was on, since `sort_cover_values` runs in `clone()`, and false
of the other, since it runs there only under `BC`. The closed propagator, three
screens away, knew better and sorted a copy. Every test built its cover
ascending, so the suite could not disagree. What found it was a differential
that broke the invariant on purpose, reversing the cover, on its first run. For
any `binary_search`, `lower_bound` or `insert_at_end` over data the caller
supplies, that differential is cheap.

**"The specialised one is faster" wanted measuring, and was false.** `Count`,
`Among` and `NValue` were written first because they were easy.
`GlobalCardinality` came later, and was expected to be the heavy one. On the
shape the models use, the one-value GCC is faster than `Count`, smaller in the
OPB and quicker to verify, with the same solutions and node counts. And over
covers of several values, GCC's own "cheap" bounds arm is the slower of its
two. In both cases the reason is the same: recomputing too much per call, not
algorithmic weakness.

**Count rule firings before trusting a catalogue.** A local-only counter at each
rule site, printed at exit, took ten minutes to add. It found two rules that
cannot fire, and showed which rules each benchmark reaches, which the bare hints
cannot. It also showed that `frequency_square`'s `GAC` proof is one rule,
repeated 4,916 times. That turned "`GAC` proofs are bigger" into something
specific enough to fix. The recipe: a header with an `atexit` dump behind an
environment variable, and an `audit_rule("name")` call at each site, conditioned
on the inference changing something.

**CPU and proof size can point opposite ways, and the default is chosen on
CPU.** Over covers of several values, the flow arm is up to 235 times faster
and writes about eight times as many proof lines. The tree's policy is that
propagator defaults favour the no-proofs case, so the proof side is a thing to
fix (next step 3's second option), not a reason to keep the slow default.
