# Connectivity: encoding and proofs

The design note for `Reachable` / `DReachable` (issue #637), the propagators
behind MiniZinc's `reachable`, `dreachable`, `connected` and `dconnected`, and
for the rest of `globals.graph` that is built on the same encoding: `Subgraph`,
the tree and path family, and `Dag` (issue #791), which is not a connectivity
constraint at all but wants this encoding with the root taken out.

The short version: connectivity is not hard to proof-log, but which encoding it
is logged *against* decides everything. Against a breadth-first unfolding of
reachability, every inference the propagator makes is a plain RUP, because unit
propagation over that encoding *is* the breadth-first search the propagator ran.
Against the stdlib's arithmetic distance labelling, none of them are. The price
of the unfolding is size: it is `Θ(nodes × (nodes + edges))` rows, where the
labelling is `O(edges)`.

## What the constraint says

`dreachable(from, to, r, ns, es)` takes a fixed graph, a 0/1 variable per node
and per edge saying whether it is in the selected subgraph, and a root variable.
It holds when

* every selected edge has both endpoints selected (MiniZinc's `subgraph`);
* the root node is selected — so the subgraph is never empty; and
* every selected node is reachable from the root along selected edges.

`reachable` is the same with each edge followed either way. `connected` and
`dconnected` are these two with the root existentially quantified, which is
literally how the stdlib spells them, so they need no separate propagator — see
"The root is an argument" below.

## Why the stdlib encoding is the expensive one

`fzn_dreachable` encodes reachability as a spanning tree with distances:
`parent[n]` and `dist[n]` integer variables, with `dist[n] = dist[parent[n]] + 1`
and `parent[n]` constrained to be an in-neighbour along a selected edge.

That is compact, and it is a correct statement of reachability, but consider what
a checker has to do with it to conclude that some node is *unreachable*. Let `U`
be a set of nodes with no selected edge entering it from outside. If some `n ∈ U`
were selected, it would have a parent in `U` at distance `dist[n] - 1`, which
would have a parent in `U` one lower again, and so on — an infinite descent,
contradicted only because distances are bounded below. That argument is an
induction, and unit propagation does not do induction: it would have to case-split
over which node is the parent. So the inference is not RUP, and neither is
anything else the propagator would want to say.

This is not a hypothetical cost. `examples/hitori`'s `--connectivity decomposition`
reproduces exactly this encoding, and on the 5×5 Challenge instance `h5-1` it
searches 113 671 nodes and writes 815 MB of proof that takes 796 s to verify —
against 19 nodes and 98 KB for the same model with connectivity dropped
altogether. The connectivity scaffolding was not part of that benchmark; it was
essentially all of it.

## The encoding that makes it RUP

`define_proof_model` writes a breadth-first unfolding instead. With `n` nodes,
`levels = n - 1`, and one *arc* per direction an edge may be followed:

```
    reach[v][0]     ⇔  root = v                        (a fully reified flag)
    Σ_v reach[v][0] =  1
    reach[v][0]     →  ns[v] = 1                       (the root is selected)

    arc[a][k]       ⇔  es[edge(a)] = 1  ∧  reach[from(a)][k-1]
    reach[v][k]     ⇔  reach[v][k-1]  ∨  ⋁_{a into v} arc[a][k]

    ns[v] = 1       →  reach[v][levels]
    es[e] = 1       →  ns[from(e)] = 1  ∧  ns[to(e)] = 1
```

`levels = n - 1` because a walk in an `n`-node graph never needs more steps than
that, so the last level is reachability itself rather than an approximation of it.

The point of the level index is that it turns the fixpoint into an explicit
chain. Unit propagation over these rows, started from "the root is not any of
these nodes" and "these arcs are unusable", falsifies `reach[·][0]` for the nodes
outside the region, then `reach[·][1]`, and so on — which is breadth-first search,
one level per round. So whatever region the propagator's own search reached, the
checker reaches the same region, and the inference follows.

Note that this is the *same* labelling idea as the stdlib's, only unary instead of
arithmetic. The distance is spread across `levels` Boolean flags rather than packed
into one integer, and that is exactly what removes the induction.

### The root is an argument, and one-hot in the proof

`Reachable` takes the root as an ordinary problem variable. It does not allocate
one, because search only branches on variables created on the `Problem`, and
nothing determines a root by propagation; an internally-allocated root would sit
unfixed at a "solution". `connected` is therefore posted by creating a root
variable and posting `Reachable` against it, which is what `fzn_connected`'s
`let { var index_set(ns): r }` does anyway, and what `examples/hitori` and the
`mznlib/` overrides both do.

In the proof the root is *also* represented one-hot, as the `reach[v][0]` flags
with `Σ_v reach[v][0] = 1` over them. That row is what lets a proof step conclude
something from "the root has to be *somewhere*", and it holds whatever encoding
the root variable itself has — an integer variable wider than 0/1 is bits-encoded,
and unit propagation cannot enumerate a bits-encoded domain. `prepare` defines the
root's bounds to be node numbers (via `Propagators::define_bound`, so it is a row
in the OPB and a RUP at search start, not a precondition on the caller), which is
what that row stands on.

## The inferences, and what each one costs

Every rule below is one `rup` line whose entire content is its reason. The reasons
are cuts: the literals that shut the border of the region the propagator's search
reached, which is the smallest honest statement of why the search stopped there.

| inference | reason | cost |
|---|---|---|
| a selected edge's endpoints are selected, and an edge at an unselected node is not | the one literal | 1 line |
| the root is not an unselected node; a fixed root is selected | the one literal | 1 line |
| **the root is not `ρ`**, because selected node `m` cannot be reached from `ρ` | the literals shutting the border of "what can reach `m`", plus `ns[m] = 1` | 1 line, for *all* such `ρ` at once |
| **node `v` is not selected**, being unreachable from every candidate root | the literals shutting the border of the reached region, plus "the root is not any node outside it" | 1 line |
| two selected nodes in different components | none of its own — the root's domain empties one value at a time by the rule above, and the framework raises the contradiction | 1 line per candidate root |

The third rule is worth a note: it is stated by searching *backwards* from the
selected node rather than forwards from each candidate root. That is not just
cheaper — one search instead of one per candidate — it also makes the reason
independent of `ρ`, so every candidate root that fails is ruled out under the same
cut.

## What consistency this reaches

**The propagator is generalised-arc-consistent**, in both spellings, and the test
suite checks it: `reachable_test.cc` runs every case through
`solve_for_tests_checking_gac`, which asserts at every search node that every
value left in every domain has a support. (The aliased `dup` runs, which repeat a
node variable, use plain `solve_for_tests`.)

That did not come free, and the shape of what was missing is worth keeping. Write
`G` for the residual graph (live nodes, live edges), `M` for the selected nodes,
and `C` for the component of `G` that contains `M` and meets the root's domain.
Working out what each literal needs — remembering that a solution may select
*every* live edge inside the set it selects, so there is nothing tree-shaped to go
looking for — gives:

| literal | supported iff | rule |
|---|---|---|
| `ns[v] = 1` | `v ∈ C` | the unreachable-node rule |
| `es[e] = 1` | both endpoints in `C` | the same, through `subgraph` |
| `r = ρ` | `ρ ∈ C` | the root-filtering rule |
| `ns[v] = 0` | `M` lies in one component of `G − v` that still meets the root's domain | the cut-vertex rule |
| `es[e] = 0` | `M` lies in one component of `G − e` that still meets the root's domain | the bridge rule |

The first three were always there. The last two are the forcing rules, and they
are the *whole* of the difference: every other way of strengthening this
propagator is already subsumed. So **cut vertices and bridges are not a heuristic
strengthening on the way to GAC — undirected, they are exactly the rest of it.**

Undirected they are also cheap. One Tarjan pass over `C` yields the articulation
points and the bridges together, and "does removing it separate `M`" is a count of
selected nodes per DFS subtree in the same pass, so the whole thing is
`O(nodes + edges)` per call.

Two things make that less tidy than it sounds.

**It is the residual graph, not the input graph.** A 2-connected input becomes
1-connected as soon as search excludes a node, so this fires constantly rather
than only on graphs that look fragile. The `triangle` case in `reachable_test.cc`
is 2-connected and still failed a GAC check before the forcing existed: by the time
the check runs one of its three nodes is out, and the remaining edge is a bridge
between the other two.

**Directed is messier, and is not the dominator tree you would first reach for.**
The analogue of a cut vertex is a dominator, but the root is existentially
quantified, so GAC asks: for *every* candidate root `ρ`, does `v` lie on every
path from `ρ` to *some* selected node? The witnessing selected node may differ
from one `ρ` to the next. Adding a super-root with an arc to each candidate and
taking one dominator tree does **not** capture that — it asks for a single witness
good for all `ρ` at once, which is strictly weaker, and is usually vacuous anyway,
since every candidate root reaches itself. So there is no one-pass version, and
`Reachable` does not pretend otherwise: for the directed spelling it asks the
question directly, one search per candidate root per node and per edge. That is
exact, and it is why `with_cut_forcing()` exists as a switch rather than being
unconditional.

The proof side mostly follows the propagation side here: every removal is a single
RUP, and so is every forcing wherever the root is fixed. Only a forcing made while
the root is still open needs the case split of the next section — and that is the
one case where this gets expensive, measured below.

## What is not one RUP

The forcing rules of the previous section force *cut vertices* and *bridges*: if
removing node `j` would separate two selected nodes, `j` must be selected.

The shape of that proof is the obvious one, and it is worth saying what it is
*not*. It is not a counting argument. `CircuitSCC` compares the size of a
transitive closure against a number of steps because Hamiltonicity is a covering
property — the paths are still there, they just fail to hit everything, so
something has to be counted. Connectivity fails by there being *no* path, so the
proof is only ever "assume the node is out, show the constraint is violated,
conclude it is in": assume `ns[j] = 0`, let unit propagation walk outwards, and
have it arrive at a selected node it cannot reach. The step levels in the encoding
are there so that walk can happen at all, not to count anything.

Whether that is **one** RUP turns on one thing only: whether unit propagation has
somewhere to start. It starts at the root.

* **Root fixed** — one RUP, exactly as above. This is the whole of `dreachable`
  and `reachable` as MiniZinc usually calls them, where `r` is a constant, and it
  is also every `connected` once search has decided the root.
* **Root still open** — not one RUP, because "the constraint is violated" is now
  quantified over the root: for candidates on one side of `j` the far selected
  node becomes unreachable, and for those on the other side the near one does, and
  unit propagation cannot case-split to see it. The fix is to split on the root:
  one `cases` line over the candidate roots' equality atoms, whose branch for
  each candidate is the fixed-root RUP (see
  [`veripb-facts.md`](veripb-facts.md#the-cases-rule)). Its case list shrinks
  as search narrows the root. Before VeriPB had the `cases` rule the split was
  written out: one extended-reason line per candidate root reifying "the root
  is not `ρ`" under the reason *plus* `ns[j] = 0`, then a closing RUP.

Note that this is an artefact of anchoring the encoding at a root, not of
connectivity. A pairwise encoding has no root and would make both regimes one RUP;
it just costs `O(n³ log n)` to write down (see below).

All of this was measured rather than assumed, on a 3×3 grid against VeriPB 3.0.2:
the cut-vertex and bridge forcings verify as a single RUP with the root fixed on
either side of the cut, are refused as a single RUP with the root open, and verify
with the case split added. The same harness confirmed that four unsound variants of
the rules above are refused, so none of the acceptances are vacuous.

The rule is implemented (081be4c0, #784), and on by default as
`with_cut_forcing()`. With it, the undirected spelling is GAC for one linear-time
pass, as the previous section says. Without it, the five rules in the inference
table are still a checker at every leaf — a full assignment that violates the
constraint is always caught — and enough to cut `hitori`'s search by three
orders of magnitude. The proof for each forcing is a single RUP wherever the root
is fixed, which is the common case; with the root open each forcing is a
`cases` line over the candidate roots, and the `hitori` measurements below are
that regime, from when it was a line per candidate root.

## The cost: encoding size

The unfolding is `Θ(nodes × (nodes + edges))`. Measured on `examples/hitori`'s
grid graphs, where the whole `.opb` is dominated by this constraint:

| grid | nodes | edges | `.opb` |
|---|--:|--:|--:|
| 5×5 | 25 | 40 | 0.65 MB |
| 11×11 | 121 | 220 | 16.4 MB |

For a grid that is `O(n⁴)` in the side length, and it is the limit on where this
encoding is usable: 20×20, the largest `hitori` Challenge instance, would be a
couple of hundred megabytes of `.opb` before the search writes a line. The
stdlib's labelling is `O(edges)` and does not have this problem — it has the other
one.

There is no third option known to us that is both compact and unit-propagatable.
The pairwise "walk of length ≤ k" encoding that the Glasgow Subgraph Solver uses
for maximum common *connected* subgraph (`gss/innards/proof.cc`,
`create_connected_constraints`) builds transitive closure by repeated squaring and
also makes its connectivity inference a bare `rup`
(`not_connected_in_underlying_graph`) — but it is `O(n³ log n)`, which is fine at
the pattern sizes that solver sees and worse than the unfolding here.

## Measured against the decomposition

`examples/hitori --connectivity decomposition|propagator|propagator-no-cuts|none`
posts the same requirement four ways, so the comparison is one instance in
one binary. On `h5-1` (fataepyc-10, VeriPB 3.0.2):

| `h5-1` | `decomposition` | `propagator` | `propagator-no-cuts` | `none` (relaxation) |
|---|--:|--:|--:|--:|
| recursions | 113 671 | **24** | 38 | 19 |
| `.opb` | 1 038 149 B | 649 792 B | 649 792 B | 68 327 B |
| `.pbp` | 815 217 012 B | 246 783 B | **129 545 B** | 97 774 B |
| solve (with proof) | 12.46 s | 0.04 s | **0.04 s** | — |
| veripb | 796.28 s | 0.14 s | **0.09 s** | 0.01 s |

Against the decomposition that is 3 300× on proof size and 5 700× on verify time,
landing just above the `none` relaxation on both — the propagator has taken
connectivity from being the whole benchmark to being nearly free on this instance.
`none` is not a solving mode: it drops connectivity and reports objective 36 rather
than 17. It is in the table because it is the floor.

`propagator` against `propagator-no-cuts` is the cut-vertex and bridge forcing on
its own, and the two columns disagree about which is better. The forcing is a
straight win on search — 24 nodes against 38 here, and 1 932 against 4 920 on
`h11-1` — and a straight loss on proof: 1.9× the bytes here, **7.2×** on `h11-1`
(679 MB against 93.7 MB, and 1 485.3 s against 626.7 s to
check). The reason is entirely the open-root case split of the previous section: `connected` leaves the root existentially quantified, hitori's
branching decides it last, so essentially every forcing in this model is made in
the expensive regime, which then paid a line per candidate root (it is now one
`cases` line).

The forcing is nevertheless **on by default**, because a propagator's default
should be what behaves best with proofs off, and there it is unambiguously better.
The proof cost is a thing to fix rather than a reason to propagate worse — and it
is a good specimen to fix things *with*: most of it is the large-database RUP
penalty measured below, which is exactly what VeriPB's forthcoming label groups
are meant to remove. `--connectivity propagator-no-cuts` keeps the control for
measuring that.

`h5-1` is small enough that the decomposition finishes at all. On `h11-1` it does
not solve inside **900 s even without proofs**, while the propagator solves it in
0.26 s (1 932 recursions), or 0.36 s and 4 920 without the forcing. Both settings
verify: 93.7 MB in 626.7 s without the forcing, 679 MB in 1 485.3 s with it — 7.2×
the bytes for 2.4× the check, so the lines the forcing adds are individually
cheaper than the average line of the smaller proof, though still a clear loss
overall. Proof-logging the decomposition here is not a comparison anyone can run.

That 626.7 s against 93.7 MB is worth noticing on its own, and the relaxation run
below makes the point cleanly, because it is the same instance and the same solver
with only the encoding taken away:

| `h11-1`, with proof | `.opb` | `.pbp` | veripb | s per `.pbp` MB |
|---|--:|--:|--:|--:|
| `propagator-no-cuts` | 16.4 MB, 141 506 rows | 93.7 MB | 626.7 s | 6.7 |
| `none` | 0.67 MB | **9.65 GB** | 779.9 s | **0.08** |

The relaxation's proof is 103× the size and takes only 1.24× as long to check. All
of that difference is the database every RUP is checked against: the unfolding's
141 506 rows make each proof line roughly eighty times more expensive to verify.
This is the `veripb_time = displacement × DB-tax` shape of
[`decision-diagram-proof-strategies.md`](decision-diagram-proof-strategies.md) with
the encoding's size as the tax, and it is why the `Θ(nodes × (nodes + edges))`
limit bites on checking time well before it bites on disk. (`h5-1`, at 6 118
rows, checks at about 0.7 s per megabyte.)

**And `--connectivity none` inverts between the two instances, which matters for
how #637 was sized.** On `h5-1` the relaxation is the floor: 19 recursions and
98 KB, against the decomposition's 113 671 and 815 MB, which is what justified
"connectivity is very nearly the whole benchmark". On `h11-1` the same relaxation
takes **446 479 recursions, 86 s, and 9.65 GB of proof** (verifying, at 779.9 s,
for an objective of 323 against the real 232) — two orders of magnitude of proof
worse than solving the real problem with the propagator in its `-no-cuts` setting
(one order against the default's 679 MB). Dropping connectivity
makes hitori's *objective* much harder, because far more shadings become feasible,
and at `h11-1` that dominates whatever the connectivity encoding costs. So the
attribution argument is an `h5-1` fact, not a hitori fact: at that size
connectivity is pure overhead, and by `h11-1` it is load-bearing for search.

Two things that table does *not* say, and should not be read into it. The
propagator is not competing with the decomposition on strength alone: 24 recursions
against 113 671 is mostly the decomposition's distance labelling being a bad thing
to search over, not the propagator being clever — the rules it implements are the
straightforward ones. And `h5-1` is, as issue #637 says, a connectivity benchmark
wearing a puzzle costume; a model that also does other things will not see ratios
like these.

## The tree and path family, on top of this

`Tree`, `DTree`, `Path` and `DPath` are the rest of MiniZinc's `globals.graph`
ladder, and none of them needs a new encoding or a new proof idea. Each posts
*one* of the reachability encodings above, a linear cardinality equality, and a
handful of counting rows of its own:

| constraint | reachability child | its own rows |
|---|---|---|
| `Tree` | `Reachable` from the root | — |
| `DTree` | `DReachable` from the root | at most one selected edge into each node |
| `Path` | `Reachable` from the start | degree at most two, at most one at each end, none at all when the ends coincide, and the end is selected |
| `DPath` | `DReachable` from the start | in- and out-degree at most one, none in at the start, none out of the end, and the end is selected |

Each also posts `sum(es) = sum(ns) - 1`, as a `LinearEquality` child.

Why this is enough, in one line each. A connected subgraph with one fewer edge
than nodes is a tree, and conversely. Directed, "every selected node is reached
from the root" gives each non-root node an edge coming in, "at most one" makes it
exactly one, and the count then leaves the root with none — an arborescence. A
tree whose degrees are all at most two is a path, and its ends are the nodes of
degree one. Directed, out-degree at most one means the walk from the start cannot
branch, so reaching everything from the start makes the selected subgraph one
walk, and nothing leaving the end stops it there.

The `start = end` case is the one that needs saying out loud, and it is where a
first attempt was wrong. "At most one edge at each end" admits the start joined to
one more node when the two ends are the same variable value: that is a path of
length one, not a path from a node to itself. `Path` therefore also carries, per
node, a row saying that when *both* ends are that node it has no incident selected
edge at all — reachability then makes the subgraph that node alone. `DPath` gets
this for free, because nothing in and nothing out already isolates the node.

### One reachability encoding, not two

The stdlib reaches the same family by doubling every undirected edge and then, for
`dpath`, asking for two spanning trees — one on the graph and one on its reverse.
Doubling the edges does not grow the unfolding, since undirected `Reachable`
already follows each edge both ways as two arcs; it adds the doubled arcs' own
variables, the rows channelling each edge to its two arcs, and the directed
rules. A second spanning tree does double the encoding, which is
`Θ(nodes × (nodes + edges))`. The counting rows cost `O(edges)` in total, so the
whole family stays on one unfolding.

### Why the counting rows are this constraint's own, and not more children

`Tree` could not be written as "post `Reachable`, then post a linear constraint per
node", even though that is what it means. Two OPB rows may not share a
`c[id][role]` label, a child constraint builds its label from its own id and its
own role, and every plain `LinearLessThanEqual` uses the same empty role — so a
second linear child under the parent's id is refused by `ProofModel`, with a
message that says exactly what the rule is: *a role must name everything that
varies*. One reachability child and one linear child coexist because their roles
differ; anything past that has to be rows the constraint writes itself, with roles
naming the node and the degree they are about (`indeg7`, `startdeg7`). That is what
`gcs/constraints/innards/graph_rules.hh` is: the rows, and a propagator that
enforces them forwards (a full rule pushes the rest out) and backwards (a rule that
cannot hold rules out the one condition still open, which is how "nothing enters the
start" removes a node from the start variable's domain).

Every inference is a plain RUP against exactly the row its rule wrote, for the same
reason the reachability ones are: the row is a cardinality bound over decided
literals, and the reason is those literals.

### These are not GAC

`Reachable` is generalised-arc-consistent and the cardinality equality is
generalised-arc-consistent, and their conjunction is not — the general point
[`constraints.md`](constraints.md) makes about decompositions. Concretely, nothing
here notices that a selected edge would close a cycle until the cardinality count
runs out of room. That is not the only gap: `Path` and `DPath` have no degree
lower bound, so they never force an edge in from a node's degree (#1313), and
most of `DTree`'s gap on small graphs is that nothing says no selected edge
enters the root (#1314). The tests say so by using `solve_for_tests` rather than
`solve_for_tests_checking_gac`, and the class documentation says so too, because
these sit next to a constraint that does claim GAC. A union-find cycle check is the
obvious later strengthening, and this decomposition is the baseline to measure it
against.

### Measured, on a grid Steiner tree

`steiner` is `tree` plus a weighted sum, so it reaches `Tree` through the stdlib's
own wrapper. On a 3 × 3 grid with five terminals and edge weights 1–5, one solver,
the same model, and the same optimum of 12 — the only difference being whether
`minizinc/mznlib/fzn_tree_*.mzn` is present:

| `steiner`, 3 × 3 grid | stdlib decomposition | `Tree` |
|---|--:|--:|
| nodes | 4 135 | **91** |
| `.opb` | 326 118 B | 69 135 B |
| `.pbp` | 39 689 062 B | **238 799 B** |
| veripb | 4.87 s | **0.01 s** |

166× on proof size and 487× on checking time, at nine nodes and twelve edges.

The same pair on a 4 × 4 grid, proofs off, again both closing at 20:

| `steiner`, 4 × 4 grid | stdlib decomposition | `Tree` |
|---|--:|--:|
| nodes | 7 506 461 | **3 209** |
| solve | 164.49 s | **0.029 s** |

As with the hitori table above, most of that gap is the distance labelling being a
bad thing to search over rather than these rules being clever: they are the
straightforward ones.

## Acyclicity: the same unfolding, without a root

`Dag` is MiniZinc's `dag` (#791), and it is on this page rather than on one of
its own because it needs no new encoding idea: it is the unfolding above with
`reach[v][k]` replaced by

```
    lev[v][k]  --  there is a selected walk of exactly k edges ending at v
```

and the root taken out. #791 expected the ladder's answer not to transfer,
"because acyclicity is not a reachability property and there is no root to
unfold from". There is indeed no root — and it turns out that a root is not what
the unfolding was for. **Acyclicity needs nothing to unfold from**, because a
walk of as many edges as the graph has nodes visits some node twice and so
contains a cycle. The constraint is just that no such walk exists, and the
unfolding can start everywhere at once. What the unfolding was always for is the
other thing: spreading a distance across a flag per level instead of packing it
into one integer, which is what removes the induction, and that transfers
untouched.

### What the constraint says, and where it differs from the decomposition

`dag(from, to, ns, es)` takes a fixed directed graph and a 0/1 variable per node
and per edge. It holds when every selected edge has both endpoints selected
(MiniZinc's `subgraph`) and the selected edges contain no directed cycle. An
all-zero assignment is a solution.

That first half is where `Dag` and MiniZinc's own decomposition part company, and
it is worth knowing before reading any comparison below. `fzn_dreachable` ends
with `subgraph(N, E, from, to, ns, es)`; **`fzn_dag` does not**, and its distance
labelling only forces a selected edge's *head* to be selected. So on a two-node
graph with the single edge 0 to 1 the decomposition admits
`ns = [false, true], es = [true]` and `Dag` does not — six solutions against
five, measured, not deduced. Chuffed's native `dag` agrees with neither and gives
four, enforcing `subgraph` and requiring weak connectivity too. The documented
meaning is "the subgraph `ns` and `es` ... is a DAG", so `Dag` follows the
documentation and its siblings here. [`minizinc.md`](minizinc.md) has the
consequences for testing; the short version is that a differential lane has to
post `subgraph` alongside, and a benchmark comparison has to pin every node in.

### Why the stdlib encoding is the expensive one, again

`fzn_dag` is a distance labelling, and it fails to be RUP for the same reason
`fzn_dreachable` does: concluding "these edges cannot all be selected" from
distances is an induction round the cycle, and unit propagation does not do
induction. It also carries a second cost this family did not have. To make the
distances *fixed* rather than merely consistent, it adds

```
dist[n] = max([0] ++ [(dist[from[e]] + 1) * es[e] | e in EDGE where to[e] = n])
```

which is a variable-by-variable product per edge — an `int_times` each. Flattened
over a 20-node, 380-edge digraph that is 380 of them, out of 1 978 constraints.

The unfolding does not need them at all, and that is the point rather than a
happy accident: the levels are proof-only, so nothing has to pin them to a
number. Unit propagation determines them anyway, from `ns` and `es` alone and in
the one direction, which is what `solx` needs of a proof-only variable.

### The encoding

For a set of nodes `S` with `levels = |S| - 1`:

```
    lev[v][0]      ⇔  ns[v] = 1                          (a walk of no edges)
    arc[e][k]      ⇔  es[e] = 1  ∧  lev[from(e)][k]
    lev[v][k+1]    ⇔  ⋁_{e into v} arc[e][k]

    es[e] = 1      →  ¬ lev[from(e)][levels]              (no walk of |S| edges)
    es[e] = 1      →  ns[from(e)] = 1  ∧  ns[to(e)] = 1
```

`levels = |S| - 1` is exactly right rather than generous: the longest simple path
inside `S` has that many edges, so a DAG may reach the top level, and one more
edge from there cannot be added without repeating a node. Taking a level away
makes the encoding *reject valid DAGs*, which was checked by enumeration at
`|S| = 4, 5, 6` rather than argued.

### Only the strongly connected components need levels

A cycle is strongly connected, so it lies inside one strongly connected component
of the *input* graph. An edge between two components can therefore never sit on a
cycle of any selected subgraph, and needs no level rows at all — only the two
subgraph ones. `define_proof_model` runs Tarjan's algorithm over the input and
unfolds each non-trivial component separately, with that component's node count
as its level bound.

This is free to do and sometimes most of the encoding. On the five
`2016/maximum-dag` instances:

| instance | nodes, edges | components | whole graph | per component |
|---|---|--:|--:|--:|
| `25_01` | 25, 78 | 14 | 8 372 rows | **1 024** |
| `25_04` | 25, 76 | 11 | 8 174 rows | **1 488** |
| `31_02` | 31, 95 | 8 | 12 677 rows | **5 719** |

It also makes the constraint cost nothing on an input digraph that is already
acyclic, which is the case where a modeller posts `dag` to say "and check", and
it is why a single node with a self loop needs no levels: the top row and the
subgraph row rule its edge out between them.

### The inferences, and what each one costs

| inference | reason | cost |
|---|---|---|
| a selected edge's endpoints are selected, and an edge at an unselected node is not | the one literal | 1 line |
| **edge `e` is not selected**, because the selected edges already run from its head back to its tail | the selected edges of that path | 1 line |
| a self loop is not selected | nothing at all — the rows say it alone | 1 line |
| the selected edges already hold a cycle | the same as the second rule, which infers a 1 to be 0 | 1 line |

Every one is a plain `rup` whose whole content is its reason, with no case split
anywhere — unlike `Reachable`, whose cut-vertex forcing is a `cases` line over
the candidate roots while the root is open. There is no root here to be open.

Unit propagation replays the second rule by walking the cycle: the reason fixes
the path's edges, the subgraph rows select their endpoints, `lev[·][0]` follows,
and then each round of propagation advances one level round the cycle until the
top row is contradicted. That is `|S|` rounds, not a search.

This was measured before it was implemented, against VeriPB 3.0.2 on hand-written
encodings: the rule verifies as a single RUP on a 3-cycle, on a 4-cycle through a
chord, on a Hamiltonian cycle at 8 nodes, on a self loop, and on a self loop
sitting inside a larger component. Four unsound variants are refused — a reason
missing one path edge, the conclusion flipped, an edge that closes nothing, and
an attempt to force a node *in*. The `dag_mutation_*` ctest lanes keep the first
of those honest against the real propagator, and add a reason missing its
subgraph endpoint (`dag_mutation_path`, `dag_mutation_endpoint`).

### GAC, and cheaply

**`Dag` is generalised-arc-consistent**, and `dag_test.cc` checks it with
`solve_for_tests_checking_gac`. The reason it is cheap is a property `Reachable`
does not have: acyclicity is **downward closed**, so a subset of an acyclic
selection is acyclic.

That settles the whole question. Nothing is ever forced *in* except through the
subgraph rows. And leaving every undecided edge out is always a support, so:

| literal | supported iff | rule |
|---|---|---|
| `es[e] = 0` | always, given the state is consistent | — |
| `ns[v] = 1` | always | — |
| `ns[v] = 0` | no selected edge is at `v` | the subgraph rule |
| `es[e] = 1` | the selected edges do not run from `e`'s head to its tail | the cycle rule |

So one reachability question per candidate edge is not a step towards GAC — it is
the whole of it. No cut vertices, no dominators, no super-root. The propagator
groups the candidate edges by head and runs one search per head, which is at most
one per node.

That claim was checked by brute force before it was coded: over 2 856 random
graphs and random partial domains, comparing the propagator's fixpoint against
the projection of the real solution set, there were no GAC violations and no
missed failures.

### Measured against the decomposition

Maximum acyclic subgraph — every node selected, maximise selected edges — posted
through the global, with `minizinc/mznlib` on the include path or not. Same
binary, same model, same instance, same optimum; only the redefinition differs.
Random digraphs, release build, VeriPB 3.0.2, one run at a time on an otherwise
idle machine --- a loaded verify time cannot be scaled back down, only discarded.

Both directions verify, at the same optimum:

| maximum acyclic subgraph, with proof | 8 nodes, 20 edges | | 12 nodes, 35 edges | |
|---|--:|--:|--:|--:|
| | decomposition | `Dag` | decomposition | `Dag` |
| optimum | 16 | 16 | 27 | 27 |
| search nodes | 1 509 | **527** | 98 511 | **15 487** |
| solve (with proof) | 0.25 s | **0.00 s** | 39.49 s | **0.56 s** |
| `.opb` | 139 369 B | **23 063 B** | 301 748 B | **97 801 B** |
| `.pbp` | 77 130 238 B | **2 100 139 B** | 11 598 879 850 B | **215 007 212 B** |
| veripb | 1.45 s | **0.04 s** | 321.89 s | **4.67 s** |

At twelve nodes and thirty-five edges that is **11.6 GB of decomposition proof
against 215 MB**, 54× the bytes and 69× the checking time, for a graph small
enough to draw. The search is only 6.4× better; almost all of the difference is
per-node proof size, which is the labelling being a bad thing to *write about*
rather than only a bad thing to search over.

The `.opb` column is where this differs from `Reachable`, and it is worth a
paragraph because the asymptotics point the other way. There, the unfolding is
`Θ(nodes × (nodes + edges))` against an `O(edges)` labelling, and the encoding is
strictly the larger. Here it is smaller, because `fzn_dag`'s labelling drags in a
bit-encoded `dist` per node and an `int_times` per edge, and each of those is
several OPB rows of its own.

The asymptotics do win in the end, and where they start to is measured rather
than guessed. One strongly connected component, nineteen edges per node, nothing
but the constraint in the model:

| nodes, edges | `Dag` `.opb` | decomposition `.opb` |
|---|--:|--:|
| 20, 380 | **1.92 MB**, 18 288 rows | 3.65 MB, 22 845 rows |
| 40, 760 | **7.59 MB**, 68 568 rows | 8.36 MB, 47 192 rows |
| 60, 1 140 | 17.08 MB, 150 848 rows | **12.55 MB**, 70 790 rows |

The row count crosses over between 20 and 40 nodes and the byte count between 40
and 60, the unfolding's rows being individually shorter. So on a dense graph past
about fifty nodes the encoding *is* the price again, exactly as it is for
`Reachable` --- and the component restriction is what decides which regime a
given input is in, which is why the sparse corpus instances above are nowhere
near this.

On the corpus instances the proofs are out of reach for either direction --- the
propagator's would be tens of gigabytes at five million search nodes --- so these
are with proofs off, capped at 900 s:

| `2016/maximum-dag`, proofs off | `25_01` (25, 78) | | `31_02` (31, 95) | |
|---|--:|--:|--:|--:|
| | decomposition | `Dag` | decomposition | `Dag` |
| `.opb` rows | 4 018 | **1 140** | 4 909 | **4 316** |
| `.opb` | 611 126 B | **86 472 B** | 748 088 B | **379 970 B** |
| search nodes | 12 365 704 | **4 877 311** | 9 181 248 | **1 412 837** |
| solve | > 900 s | **46.35 s** | > 900 s | **15.84 s** |
| best found | 71 | **71, proved optimal** | 89 | **89, proved optimal** |

The decomposition finds the same value on both and cannot prove it in fifteen
minutes. Note also the two `.opb` columns: `25_01`'s input graph has fourteen
strongly connected components and `31_02`'s has eight, which is why the first
gets a seven-fold saving from the restriction and the second under two.

To reproduce: a model that posts `dag(tails, heads, ns, es)` with every `ns[n]`
true and maximises `sum(es)`, flattened twice --- once with
`-I minizinc/mznlib` and once without --- and each `.json` handed to the same
`fzn-glasgow`. Pinning the nodes in is what makes the two directions comparable
at all, given the divergence above.

### The demand, honestly

#791 is right that this is a thinner case than `SubCircuit`'s: **no model in the
MiniZinc Challenge corpus calls `dag`**. What is there is `2016/maximum-dag`,
five instances at 25 to 31 nodes, which is exactly this problem written out by
hand — its core constraint is the stdlib's own `dist[n] = max(...)` line — so an
`mznlib/` override does not reach it. It reaches `Dag` after a two-line change to
the model, which is what the corpus rows above are.

Two things about that model are worth knowing if you use it. It has no `ns` array
at all: every node is in and only the edges vary, which is the shape the
divergence above cannot arise in. And it exempts its root from the labelling, so
it is only correct because no instance has an edge into node 1 — which is true of
all five, checked.

## See also

- [`constraints.md`](constraints.md) — the structural pattern, the reason and
  justification APIs, and the mutation-testing discipline the
  `reachable_mutation_*` and `dag_mutation_*` lanes follow.
- [`minizinc.md`](minizinc.md) — the `mznlib/` overrides sit on
  `fzn_reachable_int` / `_enum` and `fzn_dreachable_int` / `_enum`, so `connected`
  and `dconnected` reach the propagator through the stdlib's own wrappers, and on
  `fzn_subgraph`, `fzn_tree`, `fzn_dtree`, `fzn_path` and `fzn_dpath`, which
  `steiner`, `dsteiner`, `bounded_path`, `bounded_dpath` and both
  `weighted_spanning_tree` spellings ride in turn. `fzn_dag` is overridden on its
  own, there being no `_int` / `_enum` pair for it, and that page also carries the
  divergence between what `dag` is documented to mean and what its decomposition
  enforces.
- [`proof-benchmarks.md`](proof-benchmarks.md) — `mzn_hitori` and the Group C
  decomposition-against-propagator controls.
