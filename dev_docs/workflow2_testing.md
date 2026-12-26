# Workflow-2 (cake_pb_cp chain) test coverage

The solver's *own* proofs are checked by veripb in CI for essentially every
constraint (workflow 1: the data-driven `*_test` binaries). This doc is about
**workflow 2** — `cake_pb_cp` independently re-derives the OPB from the `.scp`,
veripb checks the solver's proof against *that*, and `opbdiff --match-labels`
confirms the two OPBs agree by `@label`. Workflow 2 is what protects all the
encoding/label reconciliation (names, orientations, `@c`/`@i`/`@b` labels) from
silent regression.

## The `.scp` wire format

The `.scp` is versioned, and both ends of the chain check the version. A
document is exactly four tagged sections, in order:

```
(
  (version 1)
  (variables (X -3 3) (Y 0 3))
  (constraints (_1 abs X Y))
  (prob_type enumerate)
)
```

`prob_type` is the bare atom `decide` or `enumerate`, or the list
`(minimize var)` / `(maximize var)`. Anywhere a variable may appear, including
here, so may an integer constant or a view, written `(X + c)` or `(-X + c)`
with the offset always present; cake_pb_cp's grammar does not have view terms
yet, so a document with one is the solver's alone. `innards::write_scp` emits
this and `gcs::read_scp` consumes it, returning an objective as `ScpModel::objective`
(its variable and direction, mirroring `Problem::optional_objective()`) without
posting it, so that enumerating an optimisation document stays possible —
`glasgow_scp_solver` is the caller that hands it to `Problem::minimise()` or
`Problem::maximise()`. The objective is written exactly as it was posted, so
`maximise(X + 2)` is `(maximize (X + 2))`, not a minimisation of some negated
view.

For the chain to check an optimisation at all, the two ends have to agree on
how the objective is *encoded*, not just what it is. The solver writes every
objective (`ProofModel::write_preamble`) as `min:` or `max:`, as posted, over
the underlying variable's bits, with a view's offset as the objective's
constant: `(maximize (X + -2))` is `max: 1 i[X][b0] 2 i[X][b1] ... -2 ;`. An
objective never gets a proof-only bit vector of its own. One would be
invisible to cake, and the solver's proof would cite view-linking labels that
cake's OPB has no counterpart for. cake_pb_cp currently re-derives
`(maximize V)` as the `min:` of its negation, which VeriPB checks the solver's
proof against all the same, since it minimises a `max:` in negated form
anyway. It does not yet take a view as an objective, so until it does the
chain checks only objectives over a plain variable.

The reader rejects any version other than 1
outright rather than guessing at an unknown grammar, which is what makes a
future format change a clean failure instead of a misread. Upstream's reference
for the format lives outside this repo (cake's `SEXP_FORMAT.md`); the reader is
the authority for what we accept, and `cake_pb_cp` for what the verified encoder
accepts.

## Writer/reader symmetry is a requirement, not a nicety

`gcs::read_scp` must have a case for **every** keyword `Constraint::s_expr()`
can write. The chain runner's first step re-solves the `.scp` with
`glasgow_scp_solver`, so a keyword the reader has never heard of fails the chain
before `cake_pb_cp` is even invoked — and the failure looks like a solver bug,
not a coverage gap. This is not automatic: `s_expr()` is a per-constraint
override, so a new constraint can introduce a keyword and nothing notices.

Two checks enforce it, between them covering everything that writes a `.scp`:

- **Constraint tests, in process.** `verify_proof_and_dispose` calls
  `test_innards::check_scp_writer_reader_symmetry`, which reads the test's own
  `.scp` back and fails if a keyword has no case
  (`ScpUnsupportedConstraintError`) or if a case rejects what the writer put
  under it. A new constraint's own test is what catches the omission.
- **Examples, the `minicp_benchmarks`, and the `gcs/` tests registered through
  it.** `run_test_and_verify.bash` runs `glasgow_scp_solver --parse-only` over
  the `.scp` the run wrote. No frontend lane uses the script: the MiniZinc and
  XCSP3 tests have their own wrappers, which do not read the `.scp` back. That binary
  exits **2** for an unknown keyword, **3** for a shape it cannot rebuild (see
  below) and **1** for any other read failure, and everything but 0 and 3 fails
  the test. A 3 prints a `note:` line. No lane takes that branch today, and
  `regex-nondeterministic`, which took it until #1335, now fails on the note.
  The binary's path comes from `build/scp_solver_path`, which
  CMake generates beside the binaries, so no `add_test` registration needed
  changing; the check simply skips outside a build tree. This lane matters
  because some constraints are only ever posted by an example — `LexSmartTable`
  wrote the un-parseable keyword `lex` for months precisely because its only
  caller is `examples/smart_table_lex`.

Two narrower things neither check demands:

- **Not every instance need round-trip.** A shape the public constructors
  cannot rebuild raises `ScpUnrebuildableShapeError`, which both checks
  tolerate. There is none today: the one there was, a non-deterministic
  automaton, is rebuilt through `Regular`'s set-valued constructor since #1335.
  Any other read failure fails.
  Both lanes used to tolerate every read failure, because views were
  unreadable: in the constraint suite 10,046 test `.scp` files failed on a
  view, and `n_queens` was one of the examples. Once the reader learned view
  terms the 19 automata were all that was left in the suite, every example's
  `.scp` read back cleanly, and the checks were narrowed to automata.
- **Test-fixture constraints are exempt**, by the `test_...` naming convention
  (`test_tabulated_product`, `test_product_fragment`). Use that prefix for an
  ad-hoc Constraint that exists only to drive one piece of proof machinery.
- **Neither check can catch a reader that misreads a keyword it does have.**
  Both feed cake a `.scp` the *writer* produced: the chain runner's step 1
  re-emits the curated file through `glasgow_scp_solver`, and cake re-derives
  from the re-emission. So a reader that turns `lin_greater_equal` into an
  equality re-emits `lin_equals`, and every step after that agrees with itself.
  That is how `scp_chain_lin_greater_equal_unsat` passed for years with no
  reader arm for its keyword at all (issue #908). Meaning is checked by
  enumerating in `scp_reader_test` and *counting*, which is what a reader case
  for a new keyword owes. To check a reader arm against cake rather than
  against ourselves, run `cake_pb_cp` on the *hand-written* `.scp` and
  `veripb` our `.pbp` against that OPB; the runner cannot, because a
  re-emission is what it has.

Worth knowing what this caught when it was turned on: `difference` and
`cumulative_optional` had no reader case at all, and neither showed up in a hand
audit of `constraint_type()` overrides done a fortnight earlier. It also turned
up a genuine writer bug — `DifferenceConstraints::s_expr` rendered a
half-reified edge's condition with `s_expr_term_of(Literal)`, which collapses a
condition to the bare variable name, so `D >= 2` and `C = 1` were written
identically and the `.scp` described a different problem than the one solved.

Three related rules that fall out of the same principle — the `.scp` describes
the *constraint*, not how it was propagated:

- **A form with no keyword of its own is written as the constraint it
  enforces.** The negated reification kinds are the case in point: a
  `MustNotHold` comparison enforces the mirrored inequality — operands the
  other way round, strictness flipped, which together turn `less_than` into
  `greater_equal` over the same two terms — and a `MustNotHold` linear
  inequality enforces `lin_less_equal` of the negated sum against
  `-value - 1`. Both are written that way, and `NotIf` is the `_if` form of
  each. The reader rebuilds an *equivalent* constraint rather than the one that
  was posted, which is fine: the `.scp` is a description of the problem, and
  the row `define_proof_model` emits for these forms is exactly the row the
  mirrored spelling describes. Reaching for a keyword the verified encoder does
  not have would be the mistake (issue #908).
- **Alternative propagators share a keyword.** `Regular`, `RegularLegacy` and
  `RegularBacchus` all write `regular`. (Note the encodings do not all match:
  RegularLegacy's OPB is byte-identical to Regular's and chains, whereas
  RegularBacchus's upfront encoding labels rows cake has no counterpart for, so
  a proof *it* emits still fails against cake's OPB.)
- **Anonymous variables come back anonymous.** A variable created without a name
  is written `_N`, which is exactly the spelling `Problem::check_name()`
  reserves — so the reader recreates it unnamed rather than passing the name
  through, mirroring what `post_autonumbered` does for `_N` constraint labels.

`Constraint::s_expr()` is still allowed to throw, for an instance the grammar
genuinely cannot express, and `write_scp` renders the whole file into memory
before it opens it so that a throw leaves *no* `.scp` rather than one truncated
mid-`(constraints`. A partial file is the worst of the three outcomes: it parses
as far as it goes, and the complete `.opb` beside it gives no hint that anything
is missing. `scp_writer_test` pins that.

## What `cake_pb_cp` does not encode

Some constraints have no rule in the verified encoder at all, so they cannot
chain no matter what the solver does. **This document does not list them**, on
purpose: every enumerated version of that list in this repo went stale and was
then believed. Ask the tool instead —

```
cake_pb_cp <model>.scp        # `unsupported constraint: <keyword>` if it has no rule
```

— or `ctest -R scp_chain`, whose registered cases are by construction the ones
that do chain. A constraint with no case in `scp_cases/` is either an upstream
gap or an unwritten test, and running the chain over a hand-written `.scp` tells
you which in one command.

`in` used to have no rule — over a member list with two or more variables it
parsed on both sides but failed at VeriPB, because the solver's
`f[N][inlt/ingt/in]` flags were not cake's `x[id][i][ge/le/eq]` selectors
(#487). It is conformed now, and byte-matches. Two things that made it cheap,
both worth reaching for next time:

- **cake's `cencode_in` is literally `cencode_count_aux`**, the helper `count`
  uses, so the conform was the one already done for count in #354: the
  position-indexed `create_proof_flag_fully_reifying(ConstraintID, indices,
  annotation, ineq)` overload, `eq <=> ge & le` in place of `eq <=> ~lt & ~gt`,
  and the disjunction labelled `@c[id][al1]`.
- **The propagator needed no changes at all.** It only ever references the
  equality flag, whose meaning is unchanged; `ge = ~gt` and `le = ~lt` exactly.
  Check that property first — it is what separates a conform that is a rename
  from one that is a rewrite of every justification.

The other half was not a naming question. `In::prepare()` folded a candidate
whose *domain* was a singleton into the constant list, but `s_expr()` runs on
the stored constraint, before `prepare()`, so the `.scp` still named it as a
variable and cake still gave it a flag triple — shifting every later
candidate's index. `prepare()` now folds only *syntactically* constant
candidates, which the `.scp` renders as integers, so both sides agree.
`in_fixed_var_sat` is the regression test. Any constraint that normalises its
arguments in `prepare()` has this hazard; the general rule is that `prepare()`
may not rewrite anything the `.scp` distinguishes.

Two complementary mechanisms:

## Part B — curated `.scp` chain harness (built)

`verified_encodings/scp_cases/`: a MiniZinc-style table of small, curated `.scp`
files, one+ per cake-encodable constraint/form, driven by
`verified_encodings/run_scp_chain.bash`:

```
glasgow_scp_solver --all --prove <scp>          # re-emits scp (+ prob_type) + opb + pbp
cake_pb_cp <scp>                  -> verifiedopb # re-derive OPB (verified)
veripb verifiedopb pbp --elaborate corepb        # elaborate (VeriPB = untrusted translator)
cake_pb_cp <scp> corepb           -> "s VERIFIED" # verified checker re-checks the core
opbdiff opb verifiedopb --match-labels [mode]
```

The **verified checker has the last word** (step 4) — VeriPB is only an untrusted
elaborator, so this is the real workflow-2 trust story, not a VeriPB check.

One ctest per case. **Where `cake_pb_cp` is absent** (e.g. GitHub CI, where
building CakeML is awkward) the runner degrades to a workflow-1 self-verify
(`veripb` on the solver's *own* OPB/pbp) rather than skipping, so the case is
still exercised; it skips (`SKIP_RETURN_CODE 77`) only when `veripb` itself is
absent. To run the full chain locally rather than the fallback, put `cake_pb_cp`
on `PATH` (alongside `veripb`/`opbdiff`, e.g. symlinked into `~/.cargo/bin`) or
point `CAKE_PB_CP` at the built binary. The cases track a development cake, not
a release: since 2026-11-23 they need `cake_pb_cp` from CakeML `930601d6`
(CakePB `develop-cp` `62bdc7f`) or later. An older one fails the cases for
keywords it lacks at step 2 (`unsupported constraint`), and a few `strict` cases
at step 5, where its rows differ from the solver's. The `(prob_type enumerate)` `.scp`
section (so cake emits `preserved:`, which `decide` would not) means
**SAT cases verify by complete enumeration** — not just UNSAT — so the table can
exercise the naturally-satisfiable forms too.

Per-case `opbdiff` mode (3rd runner arg):
- `strict` — exact label match (abs, comparisons, lin_less_equal, …).
- `aux` — match modulo a same-polarity selector flag *name* (not_equals,
  lin_not_equals: cake names it `b[name][ne]`, the solver `f[N][gt]`).
- `none` — chain-only: all_different, whose selector has the *opposite* polarity
  to cake's and whose multiple identical-looking selectors defeat label matching
  (the deferred conform-the-solver item).

**Most domains are kept off the `{0,1}` boundary**, to keep the `strict` cases
byte-clean. The solver names a `{0,1}` variable's single PB variable `z[v]`
(see [`variable-encodings.md`](variable-encodings.md#names-in-the-pb-files)),
where cake_pb_cp, until it follows, still names it `i[v][b0]` and builds `ge`
and `eq` atoms beside it. Until then every case with a `{0,1}` variable fails
the full chain at the elaboration step, because the solver's proof names a
variable cake's OPB does not have. (Before that rename the two agreed on
`i[v][b0]`, from `9678233f` on, and all that was left was that we emit one
tautological row on `i[v][b0]` where cake emits labelled `lb` and `ub` rows, so
`opbdiff` reported cake's extra `ub` line and the case could not byte-match.)
`binary_less_equal_sat` and `binary_equals_unsat` are registered at `none` and
cover exactly this, along with the reified forms, whose `(C = 1)` condition
variable is `{0,1}`.

Adding a constraint to the harness is: drop a `.scp` in `scp_cases/` and add one
`add_scp_chain_test(<case> <mode>)` line.

## Part A — three-way proof check in the data-driven tests (sketch)

**Superseded in part.** What actually landed instead of the three-way enum below
is `gcs/constraints/innards/cake_probe.hh`: `verify_proof_and_dispose` calls
`cake_probe_chain`, which runs the whole chain over the test's own `.scp` and
logs a `CAKECHAIN <name> <outcome>` line. It is a *probe*, not an assertion — it
never fails a test — and is off unless `GCS_TEST_CAKE` is set, so it is a way to
measure coverage over the random instances rather than to gate on it. The
reader-symmetry check above is the part of this idea that is on by default,
because it is cheap and needs no external tools.

The remainder of this section is the original design sketch, kept for the gating
analysis (which still describes what would be needed to make the chain an
assertion over random instances).

The random/edge-case instances live in the `*_test` binaries, which already
thread a `proofs` bool into `solve_for_tests*(p, proof_name, …)` and loop
`for (bool proofs : {false, true})`. `proof_name` being set makes `solve_with`
emit the proof (`ProofOptions`); workflow-1 verification then runs externally.

The sketch: widen that bool to a **three-way mode**, so the same random
instances can also drive the cake chain (where they're eligible):

```cpp
enum class ProofCheck { None, SelfVerify, CakeChain };
// for (auto check : {ProofCheck::None, ProofCheck::SelfVerify, ProofCheck::CakeChain})
```

- `None`        — `proof_name = nullopt` (today's `proofs == false`).
- `SelfVerify`  — emit + veripb the solver's own proof (today's `proofs == true`).
- `CakeChain`   — emit, then run `cake_pb_cp` + veripb (+ opbdiff) on the `.scp`,
  i.e. workflow 2 over the random instance.

`CakeChain` is **gated** per instance; if any gate fails it falls back to
`SelfVerify` (or skips the cake step):
1. **cake-encodable constraint** — abs, all_different, equals/not_equals,
   comparison, linear (the families cake knows). The other constraints opt out.
2. ~~**bits-encoded domains**~~ — this gate is **obsolete**. It existed because a
   `{0,1}` variable was direct-encoded under a name cake did not use, and the
   differing OPB row counts broke the chain; `9678233f` renamed the single PB
   variable to cake's `i[v][b0]` and dropped the `f` rule. The `z[v]` rename
   breaks the chain for `{0,1}` models again until cake_pb_cp follows, but that
   is a naming mismatch to be fixed on cake's side, not a reason to gate:
   do not reintroduce it.
3. **tools present** — `cake_pb_cp` + veripb on PATH, else skip.

### Why it is still scaffolding

The whole point of Part A is the *edge cases* (small/awkward domains, views, dup
variables). The original blocker was gate (2), which no longer applies — so what
remains is gate (1): the random generator will happily build instances of
constraints cake has no rule for, and views, which cake does not parse. A `CakeChain`
arm would need to fall back per instance on those rather than fail.

### Hook points

- `gcs/constraints/innards/constraints_test_utils.hh` — `solve_for_tests*` /
  `solve_for_tests_with_callbacks`: where `proof_name` becomes `ProofOptions`.
  The `CakeChain` arm runs the chain after the solve writes `<name>.{scp,opb,pbp}`
  (via a helper mirroring `verified_encodings/run_scp_chain.bash`, or a `system()`
  call from a shared test utility).
- The per-test `for (bool proofs : {false, true})` loops become a three-way loop;
  cake-encodable tests opt their constraint into the `CakeChain` arm.
