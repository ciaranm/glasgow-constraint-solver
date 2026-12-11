# Variable encodings: state, OPB, and proof

There are several ways to bring an integer variable (or a Boolean flag) into
existence, and they differ along two independent axes: whether the variable has
**solver state** (a domain that propagation reads and writes) and whether its
encoding is **asserted in the OPB** (`.opb`) or only **introduced inside the
proof** (`.pbp`). This document is the map of those mechanisms, so you can pick
the right one and see that they are complementary rather than duplicated.

For the state side in isolation — the `IntegerVariableID` family, the `State`
class, epochs — see [state-and-variables.md](state-and-variables.md). This
document is about the *proof-encoding* side and how it composes with state.

## The mechanisms

| Mechanism (how to create) | User-visible? | Has state? | In OPB? | Usable in PBP? |
|---|---|---|---|---|
| `Problem::create_integer_variable` | **Yes** | Yes | Yes (`@i[v][lb/ub]`) | Yes |
| `State::allocate_integer_variable_with_state` (alone) | No | Yes | No | No¹ |
| ` … ` + `ProofModel::set_up_integer_variable` | No | Yes | Yes (`@i[v][lb/ub]`) | Yes |
| ` … ` + `ProofModel::register_state_variable_bits_in_proof` + `ProofLogger::introduce_bits_of` | No | Yes | No | Yes² |
| `ProofModel::create_proof_only_integer_variable` (`Bits`/`DirectOnly`) | No | No | Yes (unlabelled) | Yes |
| `ProofModel::create_proof_only_integer_variable` + `CakeBitNaming` | No | No | No | Yes |
| `ProofModel::create_proof_only_integer_variable_in_proof` + `ProofLogger::introduce_bits_of` | No | No | No | Yes² |
| `NamesAndIDsTracker::need_view` (a view variable) | No | No | link only⁴ | Yes |
| `ProofModel::create_proof_flag` / `_reifying` / `_fully_reifying` | No | No | reification only³ | Yes |

¹ A state variable with no proof encoding is fine only if it is *never referenced
in a proof step* — in particular never narrowed by a logged inference. Give it an
encoding (one of the two rows below it) the moment it appears in the proof.

² Registered means the bits are *nameable*; the variable only becomes *meaningful*
once its `introduce_bits_of` (or lazy-atom channel) runs — see "Ordering" below.

³ A bare `create_proof_flag` asserts nothing. `create_proof_flag_reifying` emits
its reification at a `ProofLevel` (in the PBP); the position/value-indexed
`create_proof_flag_fully_reifying` emits labelled reification lines to the OPB.

⁴ A view variable goes through `create_proof_only_integer_variable_in_proof`, so
the OPB gets its `V − sX = c` link pair (`@w[X][c][le]` and `@w[X][c][ge]`) and
nothing else. Its bound lines are one `pol` apiece over that pair and the
underlying's bound rows, derived at the top of the proof rather than asserted,
which is why it is this row and not the `create_proof_only_integer_variable` one.

## Names in the PB files

What a variable's bits and atoms are called in the `.opb` and `.pbp` is part of
the contract with cake_pb_cp, which writes its own OPB from the `.scp` alone, so
a name may depend only on what the `.scp` says. `NamesAndIDsTracker::pb_base_of`
is the one place that decides it, and the bits (`[b0]`, `[sign]`), atoms
(`[ge5]`, `[eq5]`, `[in3_7]`) and their definition labels (`@…[ge5][r]`) all
hang off the base it gives:

| Variable | Base | For example |
|---|---|---|
| a real variable `X` | `i[X]` | `i[X][b0]`, `i[X][ge5]`, `@i[X][lb]` |
| a real variable `B` declared `0..1` | `i[B]`, but its one bit is `z[B]` | `z[B]`, `i[B][ge1]`, `@i[B][ge1][r]` |
| a view `X + c` or `-X + c` | `w[X][c]`, `w[-X][c]` | `w[X][2][b0]`, `w[-X][0][sign]`, `@w[X][2][ge5][r]`, link rows `@w[X][2][le]` / `[ge]` |
| any other proof-only variable | `p[index_name]` | `p[3_subpos][b1]`, labels `@po[3][…]` |

A real variable declared `0..1` has no vector of bits: its single PB variable is
the variable, and is its `= 1` atom, so it is named `z[B]` rather than `i[B][b0]`.
Its order atoms are ordinary reified atoms over that bit (issue #554), named
like any other variable's. The rule goes by the declared bounds alone: a view
whose bounds are `0..1` is still a view, with a bits encoding of its own.

A view's name says which view it is, never when it was registered: the offset is
always written, so `X + 0` is `w[X][0]`, and `+` is not legal in a VeriPB name,
which is why the sign goes on `X`. Other proof-only variables are named by
creation index, which is fine because cake never sees them, or by cake's own
flag scheme (`CakeBitNaming`) where it does. cake's flags use `b[`, `x[`, `v[`
and `n[`, and its rows `c[`, so none of those letters is available for a
variable.

Transcripts in the per-constraint documents quote the names as they were when
they were measured, and those from before this scheme spell a view
`p[<index>_view_of_X_plus_c]`, its atom-definition labels `@po[<index>][…]`
(so `@po[0][eq4][r]` for an atom now labelled `@w[X][c][eq4][r]`), and its link
rows `@c[view_of_X_plus_c][viewle]`.

## The two axes, and the one primitive underneath

**Has state?** is set by *who allocates the ID*: `allocate_integer_variable_with_state`
(and `Problem::create_integer_variable`, which wraps it) mint a
`SimpleIntegerVariableID` with a domain in `State`; `create_proof_only_*` mint a
`ProofOnlySimpleIntegerVariableID`, which has no state and exists only for the
proof.

**In OPB?** is set by *which encoder you call*, and every path shares one private
primitive:

- `register_bits_variable_encoding(id, lo, hi, name, [cake])` — allocate and name
  the bit literals and record the bounds, **emit nothing to the OPB**.
- `set_up_bits_variable_encoding` = `register_bits_variable_encoding` **plus** the
  `>= lo` / `<= hi` bound lines in the OPB (labelled `@i[name][lb/ub]` for a state
  variable, unlabelled for a proof-only one).

So "set up" is exactly "register + assert bounds in the OPB". `set_up_integer_variable`,
`create_proof_only_integer_variable`, `register_state_variable_bits_in_proof`, and
`create_proof_only_integer_variable_in_proof` are all thin wrappers choosing (a)
whether to mint a fresh proof-only ID or take an existing state ID, and (b) whether
to go through `set_up_*` (OPB) or `register_*` alone (in-proof). The `CakeBitNaming`
overloads are the same register-only path with cake's `x[]/v[]` bit names instead
of the default `i[name][b]` / `p[index][b]`.

That is why the two "…`_in_proof`" rows and `register_state_variable_bits_in_proof`
look almost identical: they *are* the same primitive, differing only in the state
axis. `register_state_variable_bits_in_proof` is the state-backed analogue of
`create_proof_only_integer_variable_in_proof` — it fills the `(has state, not in
OPB)` cell that was otherwise empty, not a duplicate of an existing function.

## Why "not in OPB" is a first-class option

The `.pbp` proof is checked against **two** OPBs: our own (workflow 1) and the one
`cake_pb_cp` re-derives from the `.scp` (workflow 2, the chain — see
[workflow2_testing.md](workflow2_testing.md)). A proof that references a variable
only *our* OPB defines will fail against cake's. So any variable that is ours alone
— internal auxiliaries with no counterpart in cake's encoding — must **not** be an
OPB axiom; it must be introduced *inside* the proof as a conservative extension
(`introduce_bits_of`, which defines the variable equal to a linear form in `2m`
redundancy steps), so the proof stays valid against either OPB. `In OPB = No` is
what makes a variable **chain-portable**.

For a pure proof helper (a magnitude, a rank, a witness) that is naturally
`create_proof_only_integer_variable_in_proof`. The wrinkle that motivated
`register_state_variable_bits_in_proof`: an auxiliary that must *also* drive
propagation. `Divide` and `Modulus` filter the magnitudes `|q|` and `|y|` (for
`Modulus`, `|q|` is the free quotient magnitude), so those need real state, yet
cake's divide and modulus OPBs have no variables for them, only the magnitude bits
their channel rows name. That is the `(has state, not in OPB)` cell, and neither
`set_up_integer_variable` (state but in OPB) nor
`create_proof_only_integer_variable_in_proof` (in-proof but no state) provides it.
Registered with a `CakeBitNaming`, the bits are cake's own `x[id][axis_*][bin]`
(`product_enc::emit_magnitude_channel`). The first user was the product
`w = q·y` that `mult_bc::propagate` read, before #448's rewrite (`5c61f920`)
removed both.

## Footguns for an in-proof-encoded state variable

The two in-proof rows share a rule — the variable is meaningless until introduced
— and the state-backed one adds a second:

- **Ordering.** `introduce_bits_of` must run *before* any proof step references the
  variable — and for a state variable, before the first *logged inference narrows
  it*, because the eager tracker will try to justify that bound change over bits
  whose meaning is not yet established. Do the introduction in an
  `install_initialiser` (runs once at proof start, before propagation); see
  `disjunctive.cc` for the pattern and the shared cache for the returned lines.
- **Boundary-literal derivability.** A free bit-sum with no OPB bound lines cannot
  RUP-derive its own `v >= lo` / `v <= hi` boundary literals. If the proof needs
  them, register the variable's bounds as not-trivially-derivable
  (`note_bounds_not_trivially_derivable`, as ArgSort's free signed bit-sums do) and
  derive the bounds once, explicitly, from the introduction.
- **The target's range must cover the form in full.** `introduce_bits_of` defines
  the target *equal* to the linear form, so a target that cannot represent every
  value the form can take leaves the top-step redundancy goals plain false, and
  veripb rejects the proof at the first `le` step. Give the target
  `[min over the form, max over the form]` and let it be **signed** when the lower
  end is negative — do not floor it at `0` because the modelled quantity "obviously"
  cannot be negative. It is the *form's* range that matters, not the quantity's:
  issue #553 was exactly this, Cumulative's `end = s + l` proxy pinned to a lower
  bound of `0` while `unison`'s inactive tasks sit at `s = -1, l = 0`, making the
  first proofgoal `s + l >= 0` genuinely false. See
  [cumulative-proof-logging.md](cumulative-proof-logging.md) for that case written
  out. A signed target is fully supported: the construction is the same one shifted
  by `2^S`, with `¬sign` as the top bit.

  A target spanning exactly `[0, 0]` is the degenerate end of the same rule and is
  also supported (issue #969). It has no bits at all — `BinEnc` is the empty sum —
  so the pair returned is the form's own two bound lines, derived by `pol` over the
  operands' bound rows, rather than the construction's `red`s. Note what that costs
  in checking: on the ordinary path veripb verifies every returned line, so a caller
  that mis-declared its target's range is caught at check time, whereas these two
  `pol` lines hold whatever the target was. `introduce_bits_of` therefore checks the
  claim itself, summing the operands' `tracked_bounds()` and throwing unless the form
  really does span `[0, 0]`. (It always will when every operand with a non-zero
  coefficient is fixed, which a `[0, 0]` form implies and nothing else does.)

## Rule of thumb

- User model variable → `Problem::create_integer_variable`.
- Internal aux that appears in *our* OPB and needs propagation →
  `allocate_integer_variable_with_state` + `set_up_integer_variable`.
- Internal aux that must be **chain-portable** and needs propagation →
  `allocate_integer_variable_with_state` + `register_state_variable_bits_in_proof`,
  introduced with `introduce_bits_of` in an initialiser.
- Pure proof helper → `create_proof_only_integer_variable_in_proof` (chain-portable)
  or `create_proof_only_integer_variable` (asserted in our OPB), `CakeBitNaming` when
  its bits must match cake's.
- A proof-only Boolean → `create_proof_flag` and its reifying variants.
