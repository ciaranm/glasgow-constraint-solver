The Glasgow Constraint Solver
=============================

This solver is a work in progress, with no stable API or design. The code that is here should mostly
work, but there is a lot missing.

Please contact [Ciaran McCreesh](mailto:ciaran.mccreesh@glasgow.ac.uk) with any queries.

Contents
========

- [Getting Started](#getting-started)
  * [Compiling](#compiling)
  * [Using the XCSP Solver](#using-the-xcsp-solver)
  * [Manually Solving a Constraint Optimisation Problem](#manually-solving-a-constraint-optimisation-problem)
  * [Proof Logging](#proof-logging)
- [Navigating the Source Code](#navigating-the-source-code)
- [Developer Documentation](#developer-documentation)
- [How Do We Know It's Correct?](#how-do-we-know-its-correct)
- [Licence](#licence)
- [Acknowledgements](#acknowledgements)

Getting Started
===============

This section describes how to build the solver, and how to create and solve a simple problem.

Compiling
---------

### Dependencies

**Required:**
- A C++23 compiler. GCC 13 (Ubuntu 24.04) is the oldest tested; GCC 15 and Clang 21
  are the primary development compilers. Clang on macOS uses libc++ rather than
  libstdc++, which affects which C++23 features are available natively. MSVC (Visual
  Studio 2022) also works on an experimental basis — see [Platform support](#platform-support).
- CMake 3.21 or later.

**Fetched automatically by CMake** (no manual installation needed):
- [Catch2](https://github.com/catchorg/Catch2) — test framework (tests only)
- [cxxopts](https://github.com/jarro2783/cxxopts) — command-line parsing (examples and
  MiniZinc frontend only)
- [nlohmann/json](https://github.com/nlohmann/json) — JSON parsing (MiniZinc support only)
- [fmt](https://github.com/fmtlib/fmt) — string formatting, fetched only when the
  compiler's standard library lacks ``<format>`` (e.g. Clang with libc++ on macOS)
- A ``<generator>`` polyfill, fetched only when the compiler's standard library lacks
  ``std::generator`` (e.g. Clang with libc++ on macOS)
- [gch::small_vector](https://github.com/gharveymn/small_vector) — small-buffer-optimised
  vector container, used internally for variable domain storage

**Optional external tools:**
- [VeriPB](https://gitlab.com/MIAOresearch/software/VeriPB) — proof checker, required
  to run the full test suite. Written in Rust; install with ``cargo install --path .``
  after cloning. Use a clone of `main` from 4 December 2026 or later: the solver's
  proofs use VeriPB's `cases` rule, which the 3.0.2 release and older builds reject,
  and older builds reject some other correct proofs too (see `dev_docs/veripb-facts.md`).
- libxml2 — required for XCSP support (``libxml2-dev`` on Ubuntu, ``libxml2`` via Brew).
  XCSP support can be disabled with ``-DGCS_ENABLE_XCSP=OFF``.
- [MiniZinc](https://www.minizinc.org) — required to use the MiniZinc frontend
  (``minizincide`` via Brew on macOS). The frontend can be disabled with
  ``-DGCS_ENABLE_MINIZINC=OFF``.
- [Doxygen](https://www.doxygen.nl) — required to generate API documentation.

### Platform support

Linux and macOS are the fully supported platforms and are covered by CI on every
change.

**Windows support is experimental.** The library, its full test suite, and the XCSP3,
MiniZinc and Python frontends build with MSVC (Visual Studio 2022) and pass CI on
`windows-2022`, but the platform is much less exercised than Linux and macOS, so rough
edges are to be expected. It is best-effort and community-maintained: **bug reports and
patches are very welcome**. The [`.github/workflows/windows.yml`](.github/workflows/windows.yml)
lane is the reference for building everything on Windows — notably, libxml2 (for XCSP)
is supplied via [vcpkg](https://vcpkg.io) and MiniZinc via its official bundle installer,
and the bash-based test wrappers are run through Git Bash.

### Build types

Three build types are supported, selected via `CMAKE_BUILD_TYPE`. The easiest way to use
them is through the named presets in `CMakePresets.json`:

```shell
cmake --preset release  && cmake --build --preset release  --parallel $(nproc 2>/dev/null || sysctl -n hw.logicalcpu)  # optimised, -march=native
cmake --preset debug    && cmake --build --preset debug    --parallel $(nproc 2>/dev/null || sysctl -n hw.logicalcpu)  # -O0, full debug info
cmake --preset sanitize && cmake --build --preset sanitize --parallel $(nproc 2>/dev/null || sysctl -n hw.logicalcpu)  # AddressSanitizer + UBSan
```

Each preset configures its own build directory (`build/`, `build-debug/`,
`build-sanitize/`), so all three can coexist on disk.

If you prefer not to use presets, the release build is just:

```shell
cmake -S . -B build
cmake --build build --parallel $(nproc 2>/dev/null || sysctl -n hw.logicalcpu)
```

The sanitize build runs the code under [AddressSanitizer](https://clang.llvm.org/docs/AddressSanitizer.html)
and [UndefinedBehaviourSanitizer](https://clang.llvm.org/docs/UndefinedBehaviorSanitizer.html),
which catch memory errors and undefined behaviour at runtime. It is roughly 2× slower than
release and is run automatically on every check-in. `sanitizers_enabled_test` fails if a
Sanitize build was somehow compiled without them, because a sanitizer build that quietly
stops sanitizing is worse than not having one.

### Running the tests

If you have ``veripb`` installed (see below), run the tests with:

```shell
ctest --preset release          # using presets
{ cd build ; ctest ; }          # without presets
```

For a sanitizer test run, use the preset:

```shell
ctest --preset sanitize
```

It sets `ASAN_OPTIONS` and `UBSAN_OPTIONS` so that the first error halts the process with a
useful backtrace rather than continuing.

The `xcsp_*` tests additionally run with `lsan_suppressions.txt`, which exists for one
thing: the XCSP3 parser we fetch from upstream never frees the variables it allocates, so
without it those tests report a leak in code we do not own and cannot fix. Leak detection
stays on for everything else, including the rest of those same test runs.

### Optional features

XCSP and MiniZinc support are enabled by default but can be turned off to reduce
build dependencies (see the Dependencies section above for what each requires):

```shell
cmake -S . -B build -DGCS_ENABLE_XCSP=OFF -DGCS_ENABLE_MINIZINC=OFF
cmake --build build --parallel $(nproc 2>/dev/null || sysctl -n hw.logicalcpu)
```

The XCSP3 frontend covers the full XCSP3-core (v3.2) constraint vocabulary, with
the four families that have no propagator yet (`noOverlap`, `cumulative`,
`binPacking`, `mdd`) reporting `s UNSUPPORTED`. The MiniZinc frontend is more
limited and routes most predicates through the stdlib decomposition; only a
selected set of globals reaches a dedicated propagator.

To generate API documentation with Doxygen:

```shell
cmake -S . -B build -DGCS_ENABLE_DOXYGEN=ON
cmake --build build --parallel $(nproc 2>/dev/null || sysctl -n hw.logicalcpu)
cmake --build build --target docs
```

There are more switches than these — ones that change what the test suite
checks, a large-domain tripwire, a warnings-as-errors setting for one CI lane.
Those are developer-facing rather than user-facing, and are catalogued in
[`dev_docs/building.md`](dev_docs/building.md), along with the reasoning behind
each build type's flags and the supported-toolchain matrix.

Using the XCSP Solver
---------------------

To use the XCSP solver on an XCSP3 instance, run:

```shell
./build/xcsp_glasgow_constraint_solver instance.xml
```

Useful options:

- `--all` — enumerate every solution (CSP only; ignored on COP).
- `--branch <heuristic>` — branching heuristic: `dom-then-deg` (the default), or `dom-wdeg[:VARIANT]` with `VARIANT` one of `classic`, `ia`, `ca`, `id`, `cd`, `ca.cd`, `chs`.
- `--difference-logic` — lift difference-shaped constraints (`x - y <= d`) into one global difference-logic propagator, alongside their own propagators. Off by default: the wins are concentrated on scheduling models. `--difference-logic-simplify off` turns off the root simplification stage that comes with it.
- `--prove` — emit OPB and VeriPB proof artefacts under `xcsp.{opb,pbp}` for external verification.
- `--restarts [<scale>]` — restart on a Luby schedule with the given conflict scale (`100` if given bare), learning nogoods across restarts. Sound for finding one solution or optimising, not with `--all`.
- `--timeout <seconds>` — abort search after the given wall-clock time and report `s UNKNOWN` (or `s SATISFIABLE` for a partial COP solution).

For developer documentation on the XCSP3 frontend (the callbacks layer,
the intension tree walker, the testing flow with cached expected outputs
and ACE cross-checking, and the recipe for adding a new constraint
binding), see [`dev_docs/xcsp.md`](dev_docs/xcsp.md). Which constraints
each frontend reaches is recorded per constraint family, in the frontend
coverage table of each document indexed by
[`dev_docs/constraints/README.md`](dev_docs/constraints/README.md).

Using the MiniZinc Solver
-------------------------

Building generates a solver configuration next to the solver, `build/glasgow.msc`, which runs
exactly that build from any working directory:

```shell
minizinc --solver build/glasgow.msc -a -s cake.mzn
```

To use it by name, add a symbolic link to it in your user solver directory, which you can find
by running `minizinc --config-dirs` and looking for `userSolverConfigDir`. For example:

```shell
ln -s $HOME/glasgow-constraint-solver/build/glasgow.msc $HOME/.minizinc/solvers/glasgow.msc
```

Alternatively, `cmake --install build --prefix <prefix>` installs `fzn-glasgow`, its predicate
library, and a configuration in `<prefix>/share/minizinc/solvers`, which MiniZinc finds if that
directory is in `MZN_SOLVER_PATH`. Either way, you can then run

```shell
minizinc --solver glasgow -a -s cake.mzn
```

Beyond the standard flags, the solver configuration declares `--prove`
(with `--proof-files-basename`), `--restarts`, and `--difference-logic`
(with `--difference-logic-simplify on|off`), which does the same thing as
its XCSP3 counterpart above. For developer documentation on the MiniZinc
frontend, see [`dev_docs/minizinc.md`](dev_docs/minizinc.md).

Manually Solving a Constraint Optimisation Problem
--------------------------------------------------

Let's start by <a
href="https://www.minizinc.org/doc-2.5.5/en/modelling.html#an-arithmetic-optimisation-example">making
some cakes</a>. This example is based upon ``examples/cake/cake.cc``. We start by
including the header file and namespace,

```cpp
#include <gcs/gcs.hh>

using namespace gcs;
```

Here ``<gcs/gcs.hh>`` is a convenience header that pulls in the entire public API. The programs in
the ``examples/`` directory instead use granular includes, such as ``<gcs/problem.hh>`` and
``<gcs/solve.hh>``; either style works.

Now, we need a `Problem` instance. A constraint satisfaction problem consists of a number of
variables, each of which has a domain of possible values, together with a set of constraints which
must be satisfied. We can also have an objective variable, to maximise or minimise. Here, the
variables are the number of banana and chocolate cakes that we're going to bake, and their values
are between 0 and 100. (The ``0_i`` and ``100_i`` syntax turns a numeric literal into an `Integer`
instance, which is a simple wrapper class used for type safety.)

```cpp
Problem p;
auto banana = p.create_integer_variable(0_i, 100_i);
auto chocolate = p.create_integer_variable(0_i, 100_i);
```

Next, we need to define some constraints. For this example, all of our constraints are linear
inequalities.

```cpp
p.post(WeightedSum{} + 250_i * banana + 200_i * chocolate <= 4000_i);
p.post(WeightedSum{} + 2_i * banana <= 6_i);
p.post(WeightedSum{} + 75_i * banana + 150_i * chocolate <= 2000_i);
p.post(WeightedSum{} + 100_i * banana + 150_i * chocolate <= 500_i);
p.post(WeightedSum{} + 75_i * chocolate <= 500_i);
```

The first of these says that 250 times the number of banana cakes, plus 200 times the number of
chocolate cakes, is less than or equal to 4000. The remainder of these constraints impose further
similar restrictions. Here we are making use of some convenience overloads; we could also be more
verbose, and have written these constraints like:

```cpp
p.post(LinearLessThanEqual{WeightedSum{{{250_i, banana}, {200_i, chocolate}}}, 4000_i});
```

Next, we need to define our profit variable, which we want to maximise because capitalism. If we get
400 moneys for each banana cake, and 450 moneys for each chocolate cake, we could say:

```cpp
auto profit = p.create_integer_variable(0_i, 107500_i, "profit");
p.post(WeightedSum{} + 400_i * banana + 450_i * chocolate == 1_i * profit);
p.maximise(profit);
```

We can now ask for a solution.

```cpp
solve(p, [&](const CurrentState & s) -> bool {
    cout << "banana cakes = " << s(banana) << ", chocolate cakes = "
         << s(chocolate) << ", profit = " << s(profit) << endl;
    return true;
});
```

The second argument here is a lambda, or callback function. It will be called every time the solver
finds a new candidate solution, and the last time it is called will be when an optimal solution has
been found. To get the actual value of a variable inside this callback, we use the ``s`` argument as
if it were a function. We return ``true`` from our callback to say that we want the solver to keep
going and try to find a better solution.

Finally, it is often a good idea to tell the solver which variables it should use for making
decisions. In this case, the banana and chocolate variables are our decision variables, so we could
instead use the ``solve_with`` function to specify a search strategy. The ``branch``
parameter here can also be a callback, but there are some common options available using the
``branch_with`` function, and the functions in the ``gcs::variable_order::`` and
``gcs::value_order::`` namespaces.

```cpp
solve_with(p,
    SolveCallbacks{
        .solution = [&](const CurrentState & s) -> bool {
            cout << "banana cakes = " << s(banana) << ", chocolate cakes = "
                 << s(chocolate) << ", profit = " << s(profit) << endl;
            return true;
        },
        .branch = branch_with(
            variable_order::dom_then_deg(vector<IntegerVariableID>{banana, chocolate}),
            value_order::largest_first())
    });
```

The ``examples/`` directory contains example programs that show how to use the solver as a program
author. It is probably best to start with ``examples/cake/cake.cc`` for a complete version of this
example, ``examples/crystal_maze/crystal_maze.cc`` and ``examples/sudoku/sudoku.cc`` for everyone's
favourite first two constraint programming problems, and ``examples/money/money.cc`` for sending
more money.

Proof Logging
-------------

The key feature of this solver is the ability to produce proof logs. Currently we are using the
VeriPB 3.0 format. You can find out more here:

* VeriPB from https://gitlab.com/MIAOresearch/software/VeriPB

VeriPB is now written in Rust and can be installed via the default Rust build tool `cargo`. 
After cloning the repository:
```bash
cd ./VeriPB
cargo install --path .
```
To try out proof logging, run your favourite example program with the ``--prove`` command line
option. Or, for your own problem, pass an additional argument to ``solve()`` or ``solve_with()``:

```cpp
solve_with(p,
    SolveCallbacks{
        .solution = [&](const CurrentState & s) -> bool {
            cout << "banana cakes = " << s(banana) << ", chocolate cakes = "
                 << s(chocolate) << ", profit = " << s(profit) << endl;
            return true;
        },
        .branch = branch_with(
            variable_order::dom_then_deg(vector<IntegerVariableID>{banana, chocolate}),
            value_order::largest_first())
    },
    make_optional<ProofOptions>("cake"));
```

This will produce a ``cake.opb`` file containing a low-level description of the model, as well as a
``cake.pbp`` file containing the associated proof. To verify the proof, use ``veripb cake.opb
cake.pbp``.

Environment Variables
---------------------

A few runtime knobs are read from the environment, so they can be changed (or swept by an
autotuner) without recompiling. Each is read once, on first use.

* ``GCS_ASSERTION_LEVEL``: sets the default assertion level for proof logging, used when the
  ``ProofOptions`` passed to ``solve_with()`` does not set one explicitly (an option set in code
  takes precedence). Accepts ``Off``, ``Definitions``, ``Links``, ``Inferences``, or
  ``Backtracking`` (case-insensitive), or the numeric values ``0`` to ``4``; an unrecognised
  value is ignored with a warning. It applies to every proof the solver writes, including
  those from ``fzn-glasgow``, the XCSP3 and ``.scp`` solvers and ``gcspy``, none of which
  sets a level itself. Every level other than ``Off`` is work in progress and is not
  expected to work in every case yet (see ``AssertionLevel`` in ``gcs/proof.hh``).

* ``GCS_VERBOSE_LOGGING``: if set to anything, every proof log line is preceded by comment lines
  giving a C++ stacktrace of the solver code that emitted it, which is very useful for figuring
  out where an unexpected line in a ``.pbp`` file came from. Only the solver's own frames are
  shown, and resolving their names and source locations needs debug information, so the build
  keeps enough of it even in release builds (``-g1`` on GCC/Clang, ``/Z7`` plus linker ``/DEBUG``
  on MSVC) to keep this useful. Only available when the compiler provides ``<stacktrace>`` (so not
  on Apple's libc++, for example).

* ``GCS_LINEAR_INCREMENTAL_THRESHOLD``: the number of terms at or above which a linear equality
  uses the incremental propagator, which folds instantiated terms out of the sum at the cost of
  some backtrackable bookkeeping (default: 8). The test suite runs in both modes by setting
  this. A value that is not a whole non-negative number is ignored with a warning, as for the
  other thresholds below, and an empty value counts as unset.

* ``GCS_CLAUSE_WATCH_THRESHOLD``: the number of literals at or above which a clause (an ``Or``, or
  an ``And`` whose reification is fixed false) watches two of its literals rather than scanning
  them all on every wake (default: 128). The test suite runs the logical constraints with it at 0.
  A malformed value is ignored with a warning.

* ``GCS_PROPAGATOR_STATS``: adds a per-constraint-type propagator breakdown to the statistics ---
  how many constraints of each type there are, how many propagators they installed, and how many
  times those propagators were called, changed a domain and contradicted. ``calls`` (or ``1``) is
  one increment per propagator run, so a run with it on is comparable with a run without;
  ``time`` (or ``2``) additionally times each run, which costs two clock reads per propagator call
  and so makes the run's own wall clock and nodes-per-second incomparable with an untimed one ---
  read shares and per-call figures off it, not throughput. An unrecognised value is ignored with a
  warning. The breakdown appears as ``%%%mzn-stat:`` lines from ``fzn-glasgow -s``, as
  ``d PROPAGATOR CALLS ...`` lines from ``xcsp_glasgow_constraint_solver``, and as a summary
  line in the default ``Stats`` output. See ``dev_docs/propagator-performance.md``.

* ``GCS_TABULATION_THRESHOLD``: under ``consistency::Auto``, a constraint tabulates itself for
  generalised arc consistency when the product of its variables' domain sizes is no bigger than
  this (default: 100). A variable that is functionally determined by the others (say, the result
  of an arithmetic constraint) is left out of the product, since its level of the enumeration is
  skipped. Bigger values give stronger propagation on more constraints, at the cost of set-up
  work and proof size that grow with the domain sizes. A malformed value is ignored with a
  warning.

Navigating the Source Code
==========================

The ``gcs/`` directory contains the user-facing part of the API. The ``Problem`` class in
``gcs/problem.hh`` is your starting point, and you will want ``Problem::create_integer_variable``.
This returns an ``IntegerVariableID``, which is a light-weight handle which you can pass around by
value. For type-safety and avoiding overflow problems, the solver does not accept raw ``int`` and
similar types directly, and anywhere you use a numerical value you must create an ``Integer``.

For the same reason there is a limit on the values you may give the solver: domain bounds,
constants, view offsets and constraint parameters must all lie within
``Integer::min_bounded_value()`` and ``Integer::max_bounded_value()``, which is an eighth of the
range of the underlying type in each direction (about ±1.15 × 10¹⁸). Anything outside it
throws an ``IntegerOverflow``. The headroom that leaves is what lets the solver's internal
arithmetic, and the coefficients it writes into a proof, stay within range. Arithmetic itself is
not held to the same limit, so a constraint whose own arithmetic cannot fit, such as a product of
two very wide variables, also throws ``IntegerOverflow`` rather than giving a wrong answer.

You will also want some constraints. These can be found in the ``gcs/constraints/`` directory. Once
you construct a constraint, you can add it to a problem instance using ``Problem::post``.

Finally, you probably want to solve your problem. The ``solve`` function in ``gcs/solve.hh`` will do
this. It accepts a callback function as its second, which is called every time a solution is found.
The callback is given a ``CurrentState`` instance, and you can get a variable's value by using the
function call operator on the state.  If the callback function returns ``false``, no more solutions
will be found. If you are optimising something, via ``Problem::minimise``, this function will be
called every time a better incumbent is found, and ``true`` means "keep going and try to find
something better".

The contents of the ``gcs/innards/`` directory, and anything in the ``gcs::innards`` namespace, are
the solver's innards. These are probably not useful for end users, and if they are, they should
probably be turned into a cleaner API rather than exposed directly.

Developer Documentation
=======================

In-depth notes on individual subsystems live in the ``dev_docs/`` directory. These are aimed at
developers (human or AI) working on the solver itself, not at end users. See ``dev_docs/README.md``
for an index; [`dev_docs/building.md`](dev_docs/building.md) and
[`dev_docs/code-style.md`](dev_docs/code-style.md) are the two to read before making any change,
whatever it touches.

Before submitting a contribution, please read ``CONTRIBUTING.md``. It covers the policy on
AI-assisted contributions and the formatting (clang-format), build, and test requirements.

How Do We Know It's Correct?
============================

We have a problem, we run the solver, we get an answer. Why should we believe it's correct? For
satisfiable decision instances this isn't such a problem (although it's not trivial either), but for
unsatisfiable decision instances and for optimisation problems, we know that some solvers are, uh,
not entirely accurate all of the time. Unfortunately, conventional testing seems to be at best
minimally effective in establishing solver correctness, and correct-by-construction formal methods
seem to be far too expensive to work even for naive implementations of simple constraints like
all-different. The approach we take here is proof logging. The idea is as follows:

- The solver converts the high level constraint problem given into a low-level pseudo-Boolean
  model, written out in the standard OPB format (by default, using an extension that allows for
  flexible variable names).

- If the instance is satisfiable, the solver gives a witness, in the corresponding pseudo-Boolean
  form. If the instance is unsatisfiable, we provide a proof in VeriPB format that the
  pseudo-Boolean instance is unsatisfiable. For optimality and finding all solutions, we effectively
  do both (the VeriPB format knows about optimisation and enumeration).

- The user can then feed the OPB file and the VeriPB proof file to the VeriPB checker, which
  verifies that the supplied proof is valid.

So, this reduces the problem of trusting the solver down to two smaller problems: believing that the
OPB file we produce is actually representative of the high level constraint model, and trusting the
VeriPB checker. The latter we take on faith, although the VeriPB format is intentionally simple
enough that you should probably be able to write your own proof checker if you prefer.

For how each constraint produces its OPB encoding and how we test that the encoding matches the
constraint's semantics, see the [developer documentation](dev_docs/).

Licence
=======

The Glasgow Constraint Solver is dual licensed under either of

- the Apache License, Version 2.0 ([LICENCE-APACHE](LICENCE-APACHE), or
  <https://www.apache.org/licenses/LICENSE-2.0>), or
- the MIT License ([LICENCE-MIT](LICENCE-MIT), or <https://opensource.org/licenses/MIT>),

at your option: you may use, modify and redistribute the solver under the terms of
whichever of the two suits you, and you do not have to satisfy both. In SPDX terms, that
is `MIT OR Apache-2.0`. See [COPYRIGHT](COPYRIGHT) for the full statement.

Unless you explicitly state otherwise, any contribution you intentionally submit for
inclusion in this work, as defined in the Apache License, Version 2.0, shall be dual
licensed as above, without any additional terms or conditions.

Acknowledgements
================

This work is supported by the Advanced Research + Invention Agency, and by a Royal Academy of
Engineering Research Fellowship. Part of this work was done while the author was participating in a
program at the Simons Institute for the Theory of Computing.

<!-- vim: set tw=100 spell spelllang=en : -->

