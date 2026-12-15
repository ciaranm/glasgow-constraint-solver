# State and variables

This document describes how variables and their state are represented inside
the solver. It covers the variable-ID family, the `State` class that owns
all per-variable storage, the underlying `IntervalSet` representation,
chronological backtracking via epochs, and the inference paths through
which propagators modify variable domains.

For the user-facing model API see `gcs/problem.hh` and the top-level
README. For how propagators are wired up, see [constraints.md](constraints.md).

## The design rule: variables are identifiers, state is separate

A user-facing "variable" is just a lightweight handle. All actual state
(the current domain, whether the variable has been instantiated, etc.)
lives inside a `State` object owned by the search. This is deliberately
unlike a typical OO constraint solver where each variable is an object
with its own member-stored domain.

The handle/state separation buys us four things:

- **Cheap copy and pass-by-value.** A variable handle is a small `struct`
  (one `unsigned long long` for the simplest case). It can travel through
  expressions, vectors, hash sets, lambdas, etc. with no lifetime worries.
- **No object-lifetime puzzles.** You never need to ask "who owns this
  variable, and what happens to it on backtrack?" because there's nothing
  to own — the handle is value-typed and the state is owned by `State`.
- **Multiple `State`s, one set of handles.** The search creates a `State`
  per node when needed; the handles carry no per-state context, so they
  remain valid across cloning.
- **Solution callbacks see one consistent surface.** `solve()` hands the
  user a `CurrentState`, which exposes only the read-only operations
  needed in a callback — avoiding the question "is this the same object
  I had at modelling time, and what can I do to it now?".

## The variable-ID family

`gcs/variable_id.hh` defines a small family of handle types related by
`std::variant`:

```
IntegerVariableID          = variant<SimpleIntegerVariableID,
                                     ViewOfIntegerVariableID,
                                     ConstantIntegerVariableID>
DirectIntegerVariableID    = variant<SimpleIntegerVariableID,
                                     ConstantIntegerVariableID>
```

The three concrete handles:

- **`SimpleIntegerVariableID`** — a genuine variable, indexed by an
  `unsigned long long` into `State`'s storage. Created by
  `Problem::create_integer_variable`.
- **`ViewOfIntegerVariableID`** — a non-owning offset view over a
  `SimpleIntegerVariableID`: a `negate_first` flag and a `then_add`
  offset. Created with `var + 5_i` or `-var`. Lets constraints write
  `state.bounds(x + 1_i)` without anybody needing to materialise a
  separate variable for `x + 1`.
- **`ConstantIntegerVariableID`** — a constant value masquerading as a
  variable. Holds an `Integer` directly; never indexes into `State`.
  Created with `42_c` or `gcs::constant_variable(42_i)`. Lets constraints
  uniformly accept "a variable" without needing constant-vs-variable
  overloads.

The two variant types:

- **`IntegerVariableID`** — the user-facing top of the family. A variant
  over the three above. Most public APIs accept this.
- **`DirectIntegerVariableID`** — used internally after a view has been
  resolved: a variant over `Simple` and `Constant` only. Constructed by
  `deview()` (see below).

Two concepts in `gcs/innards/variable_id_utils.hh` constrain templated APIs:
`IntegerVariableIDLike` (anything convertible to `IntegerVariableID`) and
`DirectIntegerVariableIDLike` (the same for `DirectIntegerVariableID`).

### `deview()`: from any handle to (actual variable, view offset)

Every operation that touches state starts by calling the file-local
`deview()` helper in `gcs/innards/state.cc`. It returns
`tuple<actual_var, negate_first, then_add>`:

| Input handle                | Returned `actual_var`                |
|-----------------------------|--------------------------------------|
| `SimpleIntegerVariableID`   | same `SimpleIntegerVariableID`       |
| `ViewOfIntegerVariableID`   | underlying `SimpleIntegerVariableID` |
| `ConstantIntegerVariableID` | same `ConstantIntegerVariableID`     |
| `IntegerVariableID`         | a `DirectIntegerVariableID` variant  |

The `negate_first` and `then_add` fields capture the view's offset (zero
for non-view inputs). After deview, callers either query/mutate the
actual variable in its own coordinate system and then transform the
result back via `(negate_first ? -v : v) + then_add`, or pass an
adjusted `value` argument computed the same way.

The `visit_actual()` helper in the same file is a set of three function-
template overloads. The `SimpleIntegerVariableID` and
`ConstantIntegerVariableID` overloads dispatch directly to the relevant
lambda; the `DirectIntegerVariableID` overload defers to `std::visit`.
Constants short-circuit the entire state lookup — nothing in `State::Imp`
is touched for a `ConstantIntegerVariableID` query.

## `State` storage

`gcs/innards/state.hh` declares the `State` class. The implementation in
`gcs/innards/state.cc` keeps every variable's domain in one member of
`State::Imp`:

```cpp
vector<IntervalSet<Integer>> domains;
```

It is indexed by `SimpleIntegerVariableID::index`, and each element is the
current domain of one variable. There is only ever one copy of it: search
changes it in place, and backtracking puts back what changed from a trail
(see below). Constraint state lives the same way, in one
`vector<ConstraintState>`.

`allocate_integer_variable_with_state(lower, upper)` appends a new
`IntervalSet<Integer>` with the single interval `[lower, upper]` and
returns its index as a `SimpleIntegerVariableID`. Only the root epoch may
allocate one: a variable created inside an epoch would outlive it, still
holding whatever its domain had become, so this throws
`UnexpectedException` instead. (Before trailing, such a variable went into
the top epoch's copy alone, and the epochs below it were one short.) There is
no separate "I'm a constant" path within `State` —
`ConstantIntegerVariableID`s are handled entirely by short-circuiting in
the entry points and never reach storage.

### `IntervalSet` representation

`gcs/interval_set.hh` (public API, since it is returned by
`CurrentState::copy_of_values()`) defines `IntervalSet<Integer>` as a sorted
sequence of disjoint closed intervals. The set `{1, 2, 3, 4, 8, 9, 10}`
is stored as the two intervals `[1..4]` and `[8..10]`. This is the only
representation used for variable domains.

The underlying container is `gch::small_vector<pair<Int_, Int_>, 2>` —
inline storage for up to 2 intervals (the dominant case is a single
contiguous interval; one hole takes 2). Only fragmented domains spill to
the heap. The inline capacity is tuned for the workloads in
[benchmarking.md](benchmarking.md); see issue #134 for the rationale.

The class has the operations propagators care about: `lower()`, `upper()`,
`contains(value)`, `contains_any_of(other)`, `has_holes()`, `size()`,
`empty()`, plus mutators `erase(value)`, `erase_less_than(value)`,
`erase_greater_than(value)`, `clear()`, `insert_at_end(value)`. Iteration
is via `each()` (per-value) and `each_interval()` (per-interval pair).
For set-difference idioms (yield each maximal interval present in
`*this` and absent from another set), there's
`each_interval_minus(other)` — a merge walk that's strictly cheaper
than per-value membership testing. Yielded `(l, u)` pairs are *closed*
intervals, matching `each_interval()`'s convention. The corresponding
in-place set-intersection is `intersect_with(other)`, which retains
exactly the values present in both sets via the same merge walk.

`has_holes()` is allowed to over-approximate: a `false` return guarantees
no holes, but a `true` return doesn't guarantee any. The current
implementation happens to be exact (`intervals.size() > 1`), but code
must not rely on that.

## Epochs and backtracking

`State` supports chronological backtracking by **trailing**: the first time a
domain or a piece of constraint state is about to change in an epoch, its old
value is pushed onto a trail, and `backtrack()` pops the trail down to the
epoch's mark, putting each old value back. `new_epoch()` only records where
each trail stands, so entering an epoch costs nothing, and leaving one costs
what changed in it.

How a slot knows it has been saved already: each domain and each constraint
state slot carries the serial of the epoch that last saved it (`domain_saved_in`,
`constraint_state_saved_in`), and the save is a comparison with the current
epoch's serial. A trail entry keeps the slot's previous serial as well as its
previous value, and backtracking restores both, so a write after a backtrack
into an epoch that already saved the slot is correctly not saved again. Serials
are never reused: a second sibling at the same depth must not mistake its
predecessor's stamps for its own. The root epoch has serial 0, which every slot
starts with, so writes at the root are never saved; nothing backtracks past the
root.

The two kinds of state are saved at different points:

- **Domains** are saved by each `change_state_for_*` immediately before its
  first mutation, after the `NoChange` early returns. That includes the
  mutations that end in `Contradiction`: the bound and range erasers empty
  the set first and test it afterwards, and the search backtracks out of the
  contradiction, so the emptied domain has to come back too.
- **Constraint state** is saved on the first `get_constraint_state` in the
  epoch. A propagator reaches its state through a mutable reference from a
  `const State &`, so a read cannot be told from a write. The reference stays
  valid, because the live value is not moved; only a copy goes on the trail.
  A slot that nothing reaches in a node costs nothing there.

What this replaced, and why: until trailing, every epoch was a whole copy of
every domain and every constraint state slot, taken at every node (#1113 then
kept popped epochs' storage for reuse, #1063). Instrumenting that showed a
typical node changing 10–40% of the domains it copied (one in 10,000 on a
long chain), and the copies made peak memory depth × variables: 1.65 GB on
`magic_series --size=300`, 5.5 GB on a 10,000-deep chain.

`Timestamp` (returned by `new_epoch`, accepted by `backtrack`) records
the epoch index plus a count of guesses, so the guess list is also
restored on backtrack.

`on_backtrack(callback)` registers a callback to run when this epoch is
backtracked off, after the trail has been restored; useful for constraints
that need to undo non-domain state. For longer-lived per-constraint state
that should be restored automatically on backtrack, use
`add_constraint_state` — see the "Backtrackable propagator state" section in
[constraints.md](constraints.md).

`clone()` gives a new `State` that starts at a root of its own, holding the
live domains and constraint state with an empty trail. Its callers clone
`Problem`'s initial state (a root already) and snapshot a `CurrentState` for
reading, and neither backtracks the clone.

## Inference: `change_state_for_*` and the `NoChange` rule

Mutating a variable's domain goes through the public `infer_*` family:

- `infer_equal(var, value)` → variable must equal `value`
- `infer_not_equal(var, value)` → variable must not equal `value`
- `infer_less_than(var, value)` → variable must be `< value`
- `infer_greater_than_or_equal(var, value)` → variable must be `≥ value`
- `infer_not_in_range(var, lo, hi)` → variable must avoid the interval
  `[lo, hi]` (a single inference for a whole hole-run; see
  [range_literals_spec.md](range_literals_spec.md))

Each `infer_*` method:

1. Calls `deview()` to get the actual variable and view offset.
2. Adjusts the `value` argument into the actual variable's coordinate
   system (and swaps `<` and `≥` if `negate_first`).
3. Dispatches via `visit_actual` to either:
   - `change_state_for_*` for a `SimpleIntegerVariableID` (mutates the
     `IntervalSet`), or
   - `infer_*_on_constant` for a `ConstantIntegerVariableID` (read-only
     comparison).

Each call returns an `Inference`:

| Value                     | Meaning                                              |
|---------------------------|------------------------------------------------------|
| `NoChange`                | nothing was changed                                   |
| `BoundsChanged`           | the lower or upper bound moved                        |
| `InteriorValuesChanged`   | a hole was created without changing the bounds       |
| `Instantiated`            | the domain is now a single value (and changed to be) |
| `Contradiction`           | the requested change would empty the domain          |

### The `NoChange` invariant

`Inference::NoChange` is **load-bearing**. The propagation queue uses
the return value to decide whether to re-trigger watching constraints.
Returning anything stronger than `NoChange` when the domain didn't
actually move can cause infinite re-propagation.

The rule each `change_state_for_*` follows is:

1. Read the *before* state from the `IntervalSet` (`lower()`, `upper()`,
   `contains(value)`).
2. Decide `NoChange` or `Contradiction` from (1) **before** any mutation —
   return immediately if so.
3. If a mutation is going to happen, save the domain onto the trail
   (`save_domain`), then do it.
4. Decide between `Instantiated`, `BoundsChanged`, and
   `InteriorValuesChanged` from the post-mutation state combined with
   what was true before.

Concretely:

- **`infer_equal(value)`** → `NoChange` if the domain is already
  singleton equal to `value`; `Contradiction` if `value` is not in the
  domain; otherwise the domain becomes `{value}` and the result is
  `Instantiated`.
- **`infer_not_equal(value)`** → `NoChange` if `value` is already absent
  from the domain; `Contradiction` if the domain is the singleton
  `{value}`; otherwise the value is erased and the result is
  `Instantiated`/`BoundsChanged`/`InteriorValuesChanged`. The "already
  absent" test must be performed by an explicit `contains()` check
  before any mutation — checking `lower()/upper()` after-the-fact is not
  a substitute, since the value may legitimately fall in the interior.
- **`infer_less_than(value)`** → `NoChange` if `upper() < value`; else
  the domain is restricted, and we report `Contradiction` /
  `Instantiated` / `BoundsChanged` accordingly.
- **`infer_greater_than_or_equal(value)`** → mirror of less-than, on
  `lower()`.

Do not derive `NoChange` from "post-state has `lower() == upper()`".
That post-state is also true when the call instantiated the variable —
the right answer there is `Instantiated`, not `NoChange`. The
distinction is made by reading the before-state.

## `CurrentState`: the public read-only view

`gcs/current_state.hh` defines `CurrentState`, the read-only handle
that the variable-facing `SolveCallbacks` entries receive — `solution`,
`trace`, `branch`, and `after_proof_started` (the argument-less
`completed` callback does not). It wraps a reference to a `State`
and exposes only the queries — `lower_bound`, `upper_bound`, `in_domain`,
`has_single_value`, `domain_size`, `each_value` / `each_value_reversed`,
`copy_of_values`, and the `operator()` that returns the unique value (or
throws) for an instantiated variable. It cannot mutate the underlying
`State`.

This is the type a typical user-supplied solution callback receives; in
the typical pattern you call `s(my_var)` to read out the value the
solver assigned.

## Public read-only queries

All of these accept any `IntegerVariableIDLike` and short-circuit on
constants:

- `lower_bound(var)`, `upper_bound(var)`, `bounds(var)`
- `in_domain(var, value)`, `domain_has_holes(var)`
- `optional_single_value(var)`, `has_single_value(var)`,
  `domain_size(var)`, `operator()(var)`
- `test_literal(literal)` — answers `DefinitelyTrue`, `DefinitelyFalse`,
  or `Undecided` for a `Literal` or `IntegerVariableCondition`. Useful
  in propagators that want to ask "do I already know the answer to this
  reified question?" without committing to enforce it.
- `each_value_immutable(var)`, `each_value_mutable(var)` — generators
  yielding each value in the domain. The two have a contract
  difference: `_immutable` requires the caller to leave the domain
  alone for the lifetime of the generator; `_mutable` permits mutation
  and guarantees the generator keeps yielding the pre-modification
  values. The current implementation snapshots in both cases (it copies
  the `IntervalSet` into the coroutine frame), so they are
  behaviourally interchangeable today — but `_immutable` callers must
  not rely on that, since it is allowed to be optimised in future to
  avoid the copy. `CurrentState` exposes a single `each_value` (forward)
  and `each_value_reversed` (descending) for callback-time consumers.
- **Ascending means ascending in the variable's own values, views
  included** — and that is worth spelling out because it was not true
  until #890. A view's values are produced by applying the view to the
  underlying domain as it is walked, and a *negated* view reverses the
  order while doing so, so an ascending walk of the stored intervals
  handed a negated view's values out largest first. The four entry
  points now walk the stored set backwards when `negate_first` is set,
  which costs nothing; `copy_of_values()` was already re-sorting, so it
  and `each_value_reversed()` (built on it) were right all along, and it
  was the cheap path that disagreed with them. The symptom was
  `value_order::smallest_first()` yielding the largest value first, and
  being indistinguishable from `largest_first`.
- `for_each_value_immutable(var, cb)`, `for_each_value_mutable(var, cb)` —
  the same two contracts, delivered by calling `cb(value)` in ascending
  order rather than returning a generator. A `cb` returning `bool` stops
  iteration on `false`; one returning `void` runs to completion (that is
  `IntervalSet::for_each`'s contract, selected with `if constexpr`).
  These skip the coroutine frame, the `std::function` the view
  application needs in the generator version, and the `IntervalSet`
  copy, so they are the right default inside a propagator — see
  [propagator-performance.md](propagator-performance.md), and note that
  the `_immutable` one does **not** snapshot (below).
- `copy_of_values(var)` — full snapshot as an `IntervalSet<Integer>`.
- `domain_intersects_with(var, IntervalSet)` — does the variable's
  domain share any value with the given set? The common case
  (SimpleIntegerVariableID, no view offset) walks the stored interval
  set against the given set without copying either side. Cheaper than
  `set.contains_any_of(state.copy_of_values(var))`.
- `domains_intersect(var1, var2)` — same shape, but for two variables.
  The common case of two SimpleIntegerVariableIDs with no offsets walks
  both stored interval sets in merge order — no copy of either side.
  Useful in overlap-detection propagators (`Equals`, `Count`).

Each one applies the view offset (and bound-swap for `negate_first`)
after computing the answer in the actual variable's coordinate system.

## Things to be careful of

- **Don't conflate "is a constant" with "is instantiated".** A
  `SimpleIntegerVariableID` whose domain has been reduced to a single
  value is *instantiated*; it is **not** a `ConstantIntegerVariableID`.
  Test with `has_single_value` or `optional_single_value`, not with
  `holds_alternative<ConstantIntegerVariableID>` or `is_constant_variable`.

- **Don't return a stronger Inference than is true.** See the
  `NoChange` invariant above.

- **Don't keep references to `IntervalSet`s across calls that might
  mutate `State`.** `state_of(var)` returns a reference into the
  domain vector; allocating a new variable can invalidate that
  reference (the `vector` may resize), and `backtrack()` assigns the
  saved value back over it.

- **Pick `_immutable` vs `_mutable` by intent, not by what works.**
  Calling `each_value_immutable` with the intention of modifying the
  domain during iteration happens to work today (both generator
  variants snapshot) but is not guaranteed to work in future. Use
  `_mutable` if you intend to mutate, `_immutable` if you don't.

  **For the callback forms this is not a future-proofing point but a
  live hazard.** `for_each_value_mutable` copies the `IntervalSet`
  first; `for_each_value_immutable` walks the stored one directly. So
  inferring a removal from inside a `for_each_value_immutable` callback
  mutates the container being iterated — undefined behaviour now, not
  merely unsupported later. If the callback can reach `inference.infer`
  on the variable being iterated, it must be `_mutable`.
