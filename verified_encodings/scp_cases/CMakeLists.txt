# Workflow-2 regression harness. Each curated .scp is solved and --proved by
# glasgow_scp_solver, re-derived by cake_pb_cp, checked by veripb (UNSAT *or*
# complete enumeration -- (prob_type enumerate) makes cake emit `preserved:`),
# and the two OPBs are compared by opbdiff --match-labels. Each test skips (77)
# when cake_pb_cp / veripb are absent. Most domains are bits-encoded on purpose,
# to keep the strict-opbdiff cases byte-clean; the binary_* cases below
# deliberately use a {0,1} model variable to exercise the binary b0 encoding
# (verified via the chain, not opbdiff -- see their `none` note).

set(_scp_chain_runner ${CMAKE_CURRENT_SOURCE_DIR}/../run_scp_chain.bash)

# add_scp_chain_test(<case> <opbdiff-mode> [<solver-option>...])  -- mode: strict | aux | none
function(add_scp_chain_test case mode)
    add_test(NAME scp_chain_${case}
        COMMAND ${GCS_BASH} ${_scp_chain_runner} $<TARGET_FILE:glasgow_scp_solver>
            ${CMAKE_CURRENT_SOURCE_DIR}/${case}.scp ${mode} ${ARGN})
    set_tests_properties(scp_chain_${case} PROPERTIES SKIP_RETURN_CODE 77)
endfunction()

# strict: the solver's OPB matches cake's by label, exactly. Each family carries
# both a refutation (UNSAT) and a complete-enumeration (SAT) case where it can,
# since those are different proof shapes; the strict ops, multi-constraint and
# negative-domain cases widen the encoding paths exercised.
add_scp_chain_test(abs_unsat                strict)
add_scp_chain_test(abs_sat                  strict)
add_scp_chain_test(equals_unsat             strict)
add_scp_chain_test(equals_sat               strict)
add_scp_chain_test(less_equal_sat           strict)
add_scp_chain_test(less_equal_unsat         strict)
add_scp_chain_test(less_than_sat            strict)
add_scp_chain_test(less_than_unsat          strict)
# less_than X X: its row is 0 >= 1, and the propagator's contradiction is RUP
# against it (#1047, which XCSP3's lt(x,x) reached).
add_scp_chain_test(less_than_aliased_unsat  strict)
add_scp_chain_test(greater_equal_unsat      strict)
add_scp_chain_test(greater_equal_sat        strict)
add_scp_chain_test(greater_than_unsat       strict)
add_scp_chain_test(greater_equal_neg_unsat  strict)  # two's-complement negative domains
add_scp_chain_test(lin_equals_unsat         strict)
add_scp_chain_test(lin_equals_sat           strict)
add_scp_chain_test(lin_equals_neg_coeff_sat strict)  # negative coefficient
add_scp_chain_test(lin_equals_3var_sat      strict)  # wider sum (3 terms)
add_scp_chain_test(lin_less_equal_unsat     strict)
add_scp_chain_test(lin_less_equal_sat       strict)
# lin_greater_equal is the one keyword here the writer never produces: a `>=` is
# normalised into the `<=` of the negated sum before it is written. So this case
# is the only thing exercising the reader's arm for it -- and, on its own, not
# much: step 1 re-emits the .scp and cake re-derives from *that*, so a reader
# that misread the keyword would still agree with itself all the way down the
# chain. It did, for as long as the arm was missing (issue #908). What actually
# checks the meaning is scp_reader_test, which counts solutions.
add_scp_chain_test(lin_greater_equal_unsat  strict)
# lin_less_than and lin_greater_than at the ends of the bounded range. The reader
# turns a strict bound into the non-strict one an integer step away, which there
# would leave the range; it moves the step into the sum as a constant instead.
# `2X < min` and `2X > max` hold for X near the same end, so the sat cases have
# three solutions each, and `X < min` has none.
add_scp_chain_test(lin_strict_lt_edge_sat     strict)
add_scp_chain_test(lin_strict_gt_edge_sat     strict)
add_scp_chain_test(lin_strict_lt_edge_unsat   strict)
add_scp_chain_test(multi_comparison_unsat   strict)  # two interacting comparisons
add_scp_chain_test(multi_mixed_unsat        strict)  # comparison + linear together

# strict: the third proof shape, optimisation. Every other case here is a
# refutation or a complete enumeration; these carry a `(prob_type (minimize X))`
# / `(maximize X)`, which glasgow_scp_solver posts as the objective, so the
# chain checks an `s VERIFIED BOUNDS` optimality proof rather than a
# `preserved:` enumeration. The solver writes a maximisation as `max: 1
# i[X][b0] ...` over X's own bits (ProofModel::write_preamble), where cake
# writes `min: -1 i[X][b0] ...`. opbdiff compares the two as the same objective,
# and VeriPB minimises a `max:` in negated form anyway, so the same proof checks
# against both.
add_scp_chain_test(lin_equals_minimize_opt      strict)
add_scp_chain_test(lin_equals_maximize_opt      strict)
add_scp_chain_test(lin_equals_maximize_neg_opt  strict)  # sign bit inside the objective

# strict: not_equals' single selector is now named b[id][ne] with cake's
# polarity (selector TRUE = gt half, FALSE = lt half), via the
# create_proof_flag(ConstraintID, annotation) overload -- the first consumer of
# the scalar `b[...]` aux-naming pattern (#354), the b[...] analogue of
# all_different for `x[...]`. The proof never references the selector by name
# (the propagator prunes by RUP / domain-disjointness), so this is a pure
# OPB-definition rename, and both the integer and linear forms (cake's shared
# `nev` selector) now byte-match cake. SAT enumerates both selector halves; the
# UNSAT cases (operands forced equal) exercise the refutation proof shape.
add_scp_chain_test(not_equals_sat       strict)
add_scp_chain_test(not_equals_unsat     strict)
# not_equals X X: both halves are 0 >= 1, one on each polarity of the selector.
add_scp_chain_test(not_equals_aliased_unsat strict)
add_scp_chain_test(lin_not_equals_sat   strict)
add_scp_chain_test(lin_not_equals_unsat strict)

# strict: all_different's per-pair selector is now named x[id][i_j] with cake's
# polarity (selector TRUE = "higher"), via the create_proof_flag(ConstraintID, role)
# overload -- the first consumer of the two-level aux-naming primitive (#354). The
# proof never references the selectors by name, so this is purely an OPB-definition
# conform and the encoding now byte-matches cake's.
add_scp_chain_test(all_different_unsat  strict)
add_scp_chain_test(all_different_sat    strict)
# The variables posted out of creation order, (Z X Y): cake indexes the pairs by
# position in the .scp, so the solver encodes them in the order posted, not in
# the sorted order its propagators use (x[id][0_1] is the Z, X pair on both sides).
add_scp_chain_test(all_different_unordered_sat strict)

# strict: all_equal. cake labels each consecutive-pair equality's two halves
# @c[id][<i>le] (vars[i+1] - vars[i] >= 0) and @c[id][<i>ge] (vars[i] - vars[i+1]
# >= 0); the solver's chain-step equality now emits those labels via the
# add_labelled_constraint equality overload (was an unlabelled add_constraint).
# all_equal is pure comparison (no eq/ge ladder), so labelling alone byte-matches
# cake -- no #358 involvement. The proof never references the lines by name (the
# propagator prunes by RUP), so it's a pure OPB-definition rename. Domains stay
# off the {0,1} boundary (sat 0..3; unsat uses disjoint 0..2 / 3..5).
add_scp_chain_test(all_equal_sat    strict)
add_scp_chain_test(all_equal_unsat  strict)

# strict: count, the second keystone consumer (#354) and a sterner test -- unlike
# all_different, its propagator references the per-position equality flag by name in
# its RUP steps. Its flags are now x[id][i][ge|le|eq] (created via the
# create_proof_flag_fully_reifying(ConstraintID, index list, annotation, ...) overload,
# with cake's [r]/[f] labelled halves), the equality is eq <=> ge & le (was ~gt & ~lt),
# and the sum is c[id][le|ge] -- matching cake's encoding exactly, so the propagator
# proof re-verifies against cake's OPB. count_sat also exercises the relative-line
# fix for lazily-introduced order literals (the chain-link `pol` was emitting absolute
# refs, which broke under cake's different constraint count -- the old count_sat gap).
# Domains are 0..2 (not 0..1) to stay off the binary {0,1} encoding (see below).
add_scp_chain_test(count_unsat  strict)
add_scp_chain_test(count_sat    strict)

# strict: plus. The propagator's sum line is now the two labelled halves
# @c[id][le] (the Z >= a + b half) and @c[id][ge] (the Z <= a + b half), via the
# add_labelled_constraint equality overload, matching cake's encode_plus exactly
# (the bound lines already agreed -- plus is pure bit-sum, no eq/ge ladder, so it
# never hit #358). Domains are 0..2/0..6 (not 0..1) to stay off the binary {0,1}
# encoding (see below). SAT enumeration + UNSAT.
add_scp_chain_test(plus_sat     strict)
add_scp_chain_test(plus_unsat   strict)

# strict: minus, conformed exactly as plus -- @c[id][le] (the a - b <= c half,
# -a + b + c >= 0) and @c[id][ge] (a - b >= c, a - b - c >= 0). cake encodes
# `minus a b z` as the same a - b = z equality, so once labelled it byte-matches;
# minus is also pure bit-sum (no eq/ge ladder, no #358). The earlier "minus SAT
# trips a RUP" note no longer holds -- it was the count_sat lazily-introduced
# order-literal gap, since fixed by relative line refs -- so SAT enumeration now
# verifies too. Domains are non-binary (Z 0..2 unsat / 0..4 sat) to stay off the
# {0,1} boundary-line encoding. SAT enumeration + UNSAT.
add_scp_chain_test(minus_sat    strict)
add_scp_chain_test(minus_unsat  strict)

# none (chain-only): element. cake uses the same lean strategy as the solver -- it
# reifies the per-entry equality (result = array[k]) on the *index variable's own*
# i[I][eqk] literal, no selector flags -- so there is nothing to conform on element's
# own side beyond labelling its equality halves. But byte-match is gated by a deeper,
# cross-cutting divergence: the solver's order/eq-literal *variable* encoding is lazy
# and lean (omits the trivial ge0/ge(n+1) boundary literals, defines eq0 <=> ~ge1,
# unlabelled), where cake's is eager and full (the whole ge ladder, eq0 <=> ge0 & ~ge1,
# all @i[I][...] labelled). That is shared variable-encoding machinery, not element --
# so element chain-verifies in workflow 2 (the solver's proof checks against cake's
# OPB; its eq literals are a semantically-equivalent subset of cake's) but cannot
# byte-match until that encoding is conformed. Tracked separately; gates the
# eq-literal / extensional family (element, among, table). SAT enumeration + UNSAT.
add_scp_chain_test(element_sat    none)
add_scp_chain_test(element_unsat  none)

# none (chain-only): nvalue, the first consumer of the value-indexed `v[...]`
# aux-naming pattern (#354) -- completing the x / b / v family trio. cake encodes
# nvalue with a per-value occurrence flag v[id][v] <=> (some var = v) (its `Values`
# / `elm`) summed to n_values; the solver now matches that exactly, via the
# create_proof_flag_values_fully_reifying overload (v[id][v][r]/[f] halves) and the
# count-style c[id][le]/c[id][ge] sum. nvalue's *own* encoding byte-matches cake
# (the v[...] flags + sum), but unlike count it references *every* value's eq
# literal -- including the domain max, whose eq is defined against the ge(ub+1)
# boundary literal -- so it trips the same lazy-vs-eager variable-encoding gap as
# element (#358) and is chain-only for now. SAT enumeration + UNSAT.
add_scp_chain_test(nvalue_sat    none)
add_scp_chain_test(nvalue_unsat  none)

# none (chain-only): negative-domain nvalue. cake_pb_cp renders negative values
# in its labels verbatim (@v[id][-N], @i[X][eq-N]/[ge-N]); VeriPB-dev #191 settled
# that '-' is legal in @labels (it was already legal in variable names), so veripb
# now parses cake's OPB. The solver previously spelled negatives "minus", which
# made its proof reference i[X][eqminusN] while cake's OPB defined i[X][eq-N] -- a
# different variable to veripb, so the elaboration failed. The solver now renders
# negatives `-N` everywhere (eq/ge literals and v[...] flags), so its proof and
# cake's OPB agree on the variables and the chain verifies. Stays `none` because
# byte-match is still gated by the lazy-vs-eager variable encoding (#358), as for
# the positive nvalue cases above.
add_scp_chain_test(nvalue_neg_sat none)

# strict: reified equality, all four modes of ReifiedEquals -- the b[...]
# family's reified consumer (#354). cake's encode_equal (-iff) splits the equality
# into @c[id][le]/@c[id][ge] half-reified on the condition, adds per-side selectors
# b[id][gt]/b[id][lt] half-implying the strict comparisons (cake's gtv/ltv via
# cvar_imply, labelled @b[id][..][r]), and an @c[id][al1] at-least-one over lt, gt
# and the condition; the -if drops the selectors, and the not_equals_if FULLY reifies
# the selectors with the condition negated. The solver now matches each exactly (the
# @c[...]/@b[...][r]/[f] lines byte-match), reusing the create_proof_flag(ConstraintID,
# annotation) b[...] overload. SAT enumeration over each reification mode (exercises
# both selector halves). All four byte-match cake (strict). not_equals_iff, too,
# fully reifies the selectors (it is the equality iff the negated condition, and
# cake writes the [f] halves there as for not_equals_if).
add_scp_chain_test(equals_if_sat        strict)
add_scp_chain_test(equals_iff_sat       strict)
add_scp_chain_test(not_equals_if_sat    strict)
add_scp_chain_test(not_equals_iff_sat   strict)

# none (chain-only): a {0,1} model variable is encoded as a single tautological
# line on i[v][b0], where cake emits two bound lines (lb + ub) on the same i[v][b0]
# -- so opbdiff sees cake's extra ub line ("only in B") and can't byte-match. The
# chain verifies regardless (the whole point of the relative-line work: VeriPB no
# longer pins the constraint count). Exercises the binary encoding both SAT
# (enumeration) and UNSAT.
add_scp_chain_test(binary_less_equal_sat  none)
add_scp_chain_test(binary_equals_unsat    none)

# none (chain-only): logical and/or chain-verify but don't byte-match. They use
# {0,1} variables, so they diverge on cake's eager per-variable lb/ub boundary
# lines (the binary-encoding subcase of #358, as for the binary_* cases above) --
# not a missing label, so a relabel alone wouldn't byte-match them.
add_scp_chain_test(and_sat      none)
add_scp_chain_test(or_sat       none)

# strict: the half-reified and_if / or_if, which are and / or's `pos` row alone.
# cake_pb_cp has encoded them since CakeML b4a1c2896 (#1100). Unlike and_sat and
# or_sat above, these are over 0..3 variables, so there is no {0,1} bound line to
# differ and the rows match by label. The sat cases enumerate both sides of the
# condition (34 and 58 solutions); the unsat ones hold the condition true and let
# a linear row contradict the literals.
add_scp_chain_test(and_if_sat    strict)
add_scp_chain_test(and_if_unsat  strict)
add_scp_chain_test(or_if_sat     strict)
add_scp_chain_test(or_if_unsat   strict)

# none (chain-only): parity (ParityOdd). cake's `parity (Xs) Y` encodes Y = XOR(Xs);
# the solver's bare odd-parity XOR(Xs)=1 is written as `parity (Xs) 1`. cake builds
# the same chain of arc-consistent XOR gadgets the solver does (seed + 4 clauses per
# input + final pin), and the propagator's RUP inferences verify against it directly
# (no pol scaffolding) -- it only fires with <=1 input free, so unit propagation
# threads through the chain. Inputs are {0,1}, so it diverges from cake only on the
# binary lb/ub boundary lines (the #358 subcase, as for and/or) -> none, not strict.
# parity_unsat forces the conflict over *free* vars (parity gives A!=B, equals gives
# A=B) rather than fixed domains, which would drag in the ge0 ladder for the pinned
# variable (also #358). SAT enumeration + UNSAT.
add_scp_chain_test(parity_sat    none)
add_scp_chain_test(parity_unsat  none)

# parity_system: one parity chain per row, which cake_pb_cp has encoded since CakeML
# 4dea5ec8f (#1417). The first two are strict. The other two are the shapes whose
# slack-row derivation cake's OPB used to reject, because it cancelled a literal by
# spelling: an eq atom over a {0,1} variable (#1193), and a constant literal, which
# the solver folds and cake writes as an atom. Those same spellings keep them from
# matching by label, so they are none.
add_scp_chain_test(parity_system_sat           strict)
add_scp_chain_test(parity_system_unsat         strict)
add_scp_chain_test(parity_system_zero_one_sat  none)
add_scp_chain_test(parity_system_constant_sat  none)

# none (chain-only): inverse channeling chain-verifies; it references the
# variables' own eq/ge literals, so it trips the same lazy-vs-eager variable-
# encoding gap as element (#358) (cake's full ge0 ladder + eq0 <=> ge0 & ~ge1),
# and its clauses are unlabelled vs cake -- so no opbdiff byte-match yet.
add_scp_chain_test(inverse_sat  none)
# The same with the two arrays numbered from different places, 0 and 5, so that
# the chain pins that cake reads each offset as its own list's first index, as we
# do. Inverse's value set once confused the two and failed at the root (#987).
add_scp_chain_test(inverse_offsets_sat  none)
# The same variable twice in X: each of its values asks one Y to name both
# entries, and the contradiction rules them out one at a time (#1047).
add_scp_chain_test(inverse_aliased_unsat  none)

# strict: inverse_injective, Inverse's form with X shorter than Y, which cake_pb_cp
# has encoded since CakeML 4dea5ec8f (#1417). X's domains reach one past Y's indices
# at each end on purpose, as min_distance's do below: an index at a variable's bound
# would make cake write that bound's ge-literal definition with a 0 coefficient
# where the solver writes 1 (#358). The solver leaves these rows unlabelled, so
# opbdiff pairs them with cake's by order. sat has 192 solutions: 12 injections, times the
# 16 values of the two Ys no X points at. unsat makes X0 = X1.
add_scp_chain_test(inverse_injective_sat    strict)
add_scp_chain_test(inverse_injective_unsat  strict)

# strict: `in` (membership). cake_pb_cp's parser takes the candidate list first
# then the variable -- (id in (values...) var). A constant candidate contributes
# the variable's own eq literal (which cake spells the same way); a variable
# candidate now contributes cake's per-position flag triple x[id][i][ge|le|eq]
# with eq <=> ge & le, summed under @c[id][al1]. That is the same conform count
# had in #354 -- cake's cencode_in *is* cencode_count_aux -- and, as there, the
# propagator needed no changes, because it only ever references the equality
# flag, whose meaning is unchanged (the solver previously reified the strict
# complements, eq <=> ~lt & ~gt).
#
# Two or more variable candidates were the shape that used to fail: the proof
# cited f[N][in<i>] flags cake's OPB has no counterpart for. in_two_vars_* are
# the regression tests for that, sat and unsat.
#
# in_fixed_var_sat guards the second half of the conform. In::prepare() folds a
# *syntactically* constant candidate into the value list -- cake reads it as a
# constant too, since it renders as an integer in the .scp -- but no longer folds
# a variable whose domain happens to be a singleton, which the .scp still names
# as a variable and cake still gives a flag triple. Folding that one shifted
# every later candidate's index, so the two sides named different things.
add_scp_chain_test(in_const_sat       strict)
add_scp_chain_test(in_two_vars_sat    strict)
add_scp_chain_test(in_two_vars_unsat  strict)
add_scp_chain_test(in_mixed_sat       strict)
add_scp_chain_test(in_fixed_var_sat   strict)
# These two keep the eq-literal variable-encoding residue (#358, wontfix): every
# `in` row matches, but a materialised ge0 boundary literal differs in its
# coefficient (1 vs cake's 0). in_var_sat is one variable candidate alongside a
# constant; in_unsat forces the domain empty (Y in {5} with Y in 0..3).
add_scp_chain_test(in_var_sat    none)
add_scp_chain_test(in_unsat      none)
# A constant var, the shape XCSP3's index-free element posts for an integer
# value (#1164, #1434), over variable candidates and over a list with a
# constant in it. They chain-verify, but strict fails on rows that are
# equivalent and not identical: the flags' reification rows carry a different
# big-M from cake's, and cake writes trivial rows for a constant candidate's
# own literals where we drop or fold them (dev_docs/constraints/in.md).
add_scp_chain_test(in_const_var_sat        none)
add_scp_chain_test(in_const_var_mixed_sat  none)

# none (chain-only): circuit. The writer emits cake's shape (id circuit
# (succ...)), the all_different clique is cake's (the #355 x[id][i_j] conform),
# and so is the position layer, bits x[id][i_b][bin], labels and row contents
# (#1459). What keeps these off strict is outside the family: cake writes a
# tautological half-reified row with a 0 coefficient on its literal where we
# write an equivalent tautology, and a {0,1} successor's eq atoms are its bit
# here (#1193). circuit_sat enumerates the two 3-node cycles; circuit_unsat
# confines successors to {0,1} so two of the four nodes are unreachable.
add_scp_chain_test(circuit_sat    none)
add_scp_chain_test(circuit_unsat  none)
# Four nodes over narrowed intervals, two tours, whose SCC proof derives
# pos[0] = 0 and reasons from it. Before #1459 that step was rejected against
# cake's OPB, which had none of the solver's p[k_pos0] bits; the cases above
# never reason about a position, so they passed either way.
add_scp_chain_test(circuit_position_sat   none)
# The same successor variable twice: the all_different pair rows for the two
# slots are a unit and its negation, which the root contradiction cites (#1047).
add_scp_chain_test(circuit_aliased_unsat  none)
# The empty successor array is vacuously a circuit, so the free A gives two
# solutions; it used to crash the solver, or overflow with --prove (#1307).
add_scp_chain_test(circuit_empty_sat      none)

# none (chain-only): array_min / array_max. cake now FULLY reifies the per-value
# selector x[id][i] <=> (var = result) (it used to half-reify, which left the
# at-least-one unpinnable at a solution -- that fix unblocks enumeration). The
# solver's encoding matches cake's exactly once its selector is named x[id][i]
# (the create_proof_flag(ConstraintID, {i}) two-level form, as for all_different)
# instead of the old f[idx][arrayminmax] -- the propagator's RUP steps reference
# it by name, so the names must agree for enumeration to verify. Stays none
# because the solver writes these rows unlabelled and in a different order from
# cake's, so opbdiff --match-labels falls back to position and fails;
# opbdiff --unordered finds the two OPBs equivalent.
add_scp_chain_test(array_min_sat    none)
add_scp_chain_test(array_max_sat    none)
add_scp_chain_test(array_min_unsat  none)

# none (chain-only): lexicographic comparison. cake reuses the scalar comparison
# keywords over two lists -- lex_{greater,less}_{than,equal}[_if|_iff] -- and the
# solver now emits that (the or-equal forms became lex_greater_equal /
# lex_less_equal, not ..._than_equal, and the reification condition is the
# (var op val) triple cake expects). The solver's prefix-equality and decision
# flags are renamed to cake's x[id][i][pref] and x[id][i][dec] (the greater
# direction) / x[id][i][inc] (the less direction), via the
# create_proof_flag(ConstraintID, {i}, stem) form -- the propagator's RUP steps
# reference them by name, so the names must agree for enumeration to verify. The
# single pref set is shared across both directions (as cake does), so the
# fully-reified _iff verifies too -- each direction redundantly defines the
# shared pref under its half of the condition. Stays none (the operands' eq/ge
# literal encoding still diverges, #358). All four directions verify plain (sat +
# unsat), half-reified (_if) and fully-reified (_iff). unsat confines the two
# lists to disjoint ranges so the comparison cannot hold; the reified cases
# enumerate both branches of the condition.
add_scp_chain_test(lex_greater_than_sat       none)
add_scp_chain_test(lex_greater_than_unsat     none)
add_scp_chain_test(lex_greater_equal_sat      none)
add_scp_chain_test(lex_greater_equal_unsat    none)
add_scp_chain_test(lex_less_than_sat          none)
add_scp_chain_test(lex_less_than_unsat        none)
add_scp_chain_test(lex_less_equal_sat         none)
add_scp_chain_test(lex_less_equal_unsat       none)
add_scp_chain_test(lex_greater_than_if_sat    none)
add_scp_chain_test(lex_less_equal_if_sat      none)
add_scp_chain_test(lex_greater_than_iff_sat   none)
add_scp_chain_test(lex_greater_equal_iff_sat  none)
add_scp_chain_test(lex_less_than_iff_sat      none)

# none (chain-only): the negated lex forms, `_not` and `_not_if`, which cake_pb_cp
# has read since CakeML 97bbcd816 (#1417). The solver's rows are unlabelled where
# cake's are labelled, so opbdiff pairs them by order and reports differences, as
# for the cases above.
add_scp_chain_test(lex_less_than_not_sat         none)
add_scp_chain_test(lex_less_equal_not_sat        none)
add_scp_chain_test(lex_greater_than_not_sat      none)
add_scp_chain_test(lex_greater_equal_not_sat     none)
add_scp_chain_test(lex_less_than_not_if_sat      none)
add_scp_chain_test(lex_less_equal_not_if_sat     none)
add_scp_chain_test(lex_greater_than_not_if_sat   none)
add_scp_chain_test(lex_greater_equal_not_if_sat  none)
add_scp_chain_test(lex_less_equal_iff_sat     none)

# none (chain-only), but for the one strict case at the end: global
# cardinality. The solver's writer already emits cake's
# keywords (bounds/gac globalcardinality[closed]) over (vars)(values)(counts);
# the encoding is the per-value count constraint Sum_i (x_i = values[j]) =
# counts[j] (the closed forms add an at-least-one over the cover values per
# variable). cake defines the eq/ge literals eagerly, and so now does the solver
# (the eager boundary encoding is the default), so the whole family chain-verifies
# -- the open (sat + unsat), GAC (sat + unsat) and closed (sat + unsat) cases.
# closed_unsat's refutation derives the contradiction through the boundary
# eq-literal ladder; it is enabled by the eager default (eq(v) <=> ge(v) & ~ge(v+1)
# at the bounds too, with ge(lower)/ge(ub+1) pinned as persistent top-of-proof
# lines), which previously was the lazy-vs-eager divergence that blocked it.
#
# The closed restriction -- every variable takes a cover value -- is one
# @c[id][<i>_al1] row per variable, emitted by define_proof_model. That is cake's
# own label for it, from cencode_global_cardinality_aux's cat_least_one prefixed
# by the variable index, so the whole label set agrees with cake's; these stay
# `none` only for the #358 @i[X][ge0][r] variable-encoding coefficient.
add_scp_chain_test(global_cardinality_sat          none)
add_scp_chain_test(global_cardinality_unsat        none)
add_scp_chain_test(global_cardinality_closed_sat   none)
add_scp_chain_test(global_cardinality_closed_unsat none)
add_scp_chain_test(global_cardinality_gac_sat      none)
add_scp_chain_test(global_cardinality_gac_unsat    none)
# The fourth keyword, gacglobalcardinalityclosed: GAC and closed together. cake
# maps all four keywords onto the same two-flag semantics, so the closed rows are
# the same ones boundsglobalcardinalityclosed exercises -- but only this keyword
# reaches them from the GAC propagator, which is a different set of proof steps.
add_scp_chain_test(global_cardinality_gac_closed_sat none)
# #1413: values a variable's declared bounds exclude get no term (or, for an
# unreachable Element index, no row); cake drops them in step since CakeML 930601d6
# (the cake before it still wrote those terms). Strict: no value at a bound is
# involved, so the #358 coefficient above does not arise.
add_scp_chain_test(gcc_closed_out_of_bounds_sat     strict)

# strict, but for one case: the reified linear forms. cake reads the
# reification as a leading (var op value) triple on lin_equals / lin_less_equal,
# exactly as the writer emits it; the _iff shapes define both directions of the
# biconditional, and enumeration exercises both. lin_less_equal_iff and the
# reified linear (not-)equalities are written as the reified equals family above
# is: the le / ge halves on the condition, selectors b[id][gt] / b[id][lt] with
# @b[id][..][r] halves (and [f] halves for lin_not_equals_iff and
# lin_not_equals_if), and @c[id][al1]; lin_equals_if is the le / ge halves
# alone. lin_strict_lt_edge_iff stays none for its {0,1} condition variable
# (#1193).
add_scp_chain_test(lin_equals_if_sat       strict)
add_scp_chain_test(lin_equals_iff_sat      strict)
add_scp_chain_test(lin_not_equals_iff_sat  strict)
add_scp_chain_test(lin_not_equals_if_sat   strict)
add_scp_chain_test(lin_less_equal_iff_sat  strict)
add_scp_chain_test(lin_strict_lt_edge_iff_sat none)

# none (chain-only): regular (the sequence of variables is a word accepted by a
# finite automaton). The writer emits cake's shape -- (vars...) nstates
# ((edges-of-0) (edges-of-1) ...) (finals...), each edge (symbol target) -- and
# the "in state q at position i" flag is named x[id][i_q][st] (the
# create_proof_flag(ConstraintID, {i, q}, "st") form), matching cake, so the
# propagator's RUP steps over the state flags line up against cake's OPB. The
# transition literals still diverge (cake spells them over eager eq-literals, we
# over the lazy bits, #358), but the chain verifies anyway: cake defines the
# bit<->eq linkage, so the bit-basis RUP bridges to cake's eq-basis clauses.
# sat is a parity DFA (an even number of 1s), unsat an automaton whose only
# accepting state is unreachable in three steps, ternary_sat a sum-mod-3 DFA over
# 0..2 -- a wider eq/ge ladder, exercising the bridge off a binary domain.
# narrow_domain_sat has symbols outside its variables' domains (#489): 0 under
# X0 = 1, 1 and 2 above X1 = 0, and 2 in no domain at all. Cake encodes each
# position over its own variable's domain only, so a row on such a symbol would
# define order atoms past the domain that cake's OPB lacks. The two nfa cases
# are non-deterministic automata, which the reader rebuilds since #1335:
# nfa_sat is unambiguous (0 reads 0 into {1, 2}, and only one of those goes on
# to accept each word), nfa_ambiguous_sat is (0|1)* 1 (0|1)*, where a word with
# two 1s has two accepting runs, so the solver's proof takes the canonical run.
add_scp_chain_test(regular_sat               none)
add_scp_chain_test(regular_unsat             none)
add_scp_chain_test(regular_ternary_sat       none)
add_scp_chain_test(regular_narrow_domain_sat none)
add_scp_chain_test(regular_nfa_sat           none)
add_scp_chain_test(regular_nfa_ambiguous_sat none)

# strict or none, case by case --
# disjunctive / disjunctive2d. The tasks [start, start+length)
# (resp. rectangles [x,x+w) x [y,y+h)) pairwise do not overlap. The solver's
# before flags are named to match cake -- x[id][i_j][bf] (the "task i finishes
# before task j" ordering), x[id][i_j][bx]/[by] (the per-axis 2D orderings),
# x[id][i][zw]/[zh] (zero-size escapes). These were previously blocked from the
# chain because cake only HALF-reified its before flags (flag -> ordering, not the
# converse), whereas the solver full-reifies by design rule and falsifies a before
# flag from the variable bounds by unit propagation -- a RUP step that is
# underivable against a half-reified OPB. cake_pb_cp now FULL-reifies the before
# flags (cbimply_var, the biconditional), so that converse is present and the chain
# verifies. sat enumerates the non-overlapping placements; unsat is a pigeonhole
# (more unit tasks than slots / two width-2 rectangles that cannot separate in a
# 2x2 area). Every case here whose starts and sizes are wider than {0,1}
# byte-matches cake (strict). disjunctive_unsat, disjunctive2d_sat and
# disjunctive2d_unsat have only {0,1} coordinates, whose bound rows the solver and
# cake write differently (#1193); disjunctive2d_unsat also has ordering halves its
# domains imply, where cake writes a 0 coefficient on the flag and the solver 1.
add_scp_chain_test(disjunctive_sat        strict)
add_scp_chain_test(disjunctive_unsat      none)
# Variable-duration disjunctive: the duration term stays on the before flag's
# left-hand side and cancels against the duration's bound row in the pairwise
# justification pols, so the proof references only rows cake's OPB also has
# (there is no end = s + l variable anywhere). This is what constant-duration
# cases never exercise.
add_scp_chain_test(disjunctive_var_sat    strict)
add_scp_chain_test(disjunctive2d_sat      none)
add_scp_chain_test(disjunctive2d_unsat    none)
# Variable-size disjunctive2d: as disjunctive_var, per axis.
add_scp_chain_test(disjunctive2d_var_sat  strict)
# The strict keywords, which keep zero-size tasks rather than dropping them (cake's
# `strct`). Both cases put a zero-size task inside a wider one, which is the only
# shape where strict and non-strict differ: 7 solutions here against 9 for
# `disjunctive`, and 67 against 81 for `disjunctive2d`. A case with all-positive
# sizes would exercise the keyword but assert nothing about the semantics.
add_scp_chain_test(disjunctive_strict_sat   strict)
add_scp_chain_test(disjunctive2d_strict_sat strict)

# none (chain-only): the optional forms, disjunctive_optional,
# disjunctive_strict_optional, disjunctive2d_optional and
# disjunctive2d_strict_optional, where each task or rectangle has a presence
# (a {0,1} variable or the constant 1) and only present ones must not overlap.
# cake_pb_cp has encoded them since CakeML 930601d6 (#1417): the separation clause
# above with a disjunct ~[p_i = 1] per variable presence, which is the solver's
# encoding, under the same names and labels. Stays none for #1193: a presence is
# a {0,1} variable, whose bound rows the solver and cake write differently, which
# is the only difference on the sat cases. The unsat cases' {0,1} starts add the
# 0-versus-1 coefficient on an implied before-flag half, as for the plain forms.
# (cake also takes a presence with a wider domain and bounds it by
# @c[id][p_<i>_le1]; the solver rejects that when the constraint is posted.)
# Each sat case is the #1417 example: the strict one has a zero-length task and a
# variable length, the 2D strict one a variable width. Each unsat case has two
# present tasks that cannot separate, beside a third with a variable presence.
add_scp_chain_test(disjunctive_optional_sat          none)
add_scp_chain_test(disjunctive_optional_unsat        none)
add_scp_chain_test(disjunctive_strict_optional_sat   none)
add_scp_chain_test(disjunctive2d_optional_sat        none)
add_scp_chain_test(disjunctive2d_optional_unsat      none)
add_scp_chain_test(disjunctive2d_strict_optional_sat none)

# strict or none, case by case --
# cumulative. Tasks [start, start+length) each occupy `height`
# of a shared resource; at every time point the total height of active tasks is at
# most `cap` (lengths, heights and cap may each be a variable or a constant). Both
# sides write the start-checkpoint encoding (#780): per ordered pair (j, i) of
# active tasks, the fully reified flags v[id][j_i][sb] (s_j <= s_i), [sa] (s_j + l_j
# > s_i) and [sact] (their conjunction), and one row @c[id][scap_<i>] per active
# task saying the load when task i starts fits within the capacity. A variable
# height's contribution is stated bit by bit, v[id][j_i_k][scc] <-> sact /\ bit_k(h_j),
# and a variable capacity moves to the left of the row. No row mentions a time
# point, so the block is O(n^2) whatever the horizon.
#
# cake_pb_cp derives the same block under the same labels (CakePB-dev a402078,
# 2026-09-19; until then these five were pinned to the time-indexed encoding cake
# used to derive). The one syntactic difference: where a reification half is
# already implied by the start domains, cake writes a 0 coefficient on the flag and
# the solver writes 1. Both rows are tautologies, and every other reified encoder in
# the chain differs from cake in the same way. var_height_sat and var_duration_sat
# have neither that row nor a {0,1} variable, and byte-match cake (strict). The rest
# stay none: sat, var_sat and unsat have {0,1} starts, whose bound rows differ
# (#1193), and mixed_sat has the 0-versus-1 row. (Cake also writes @c[id][cap_ge0]
# and @c[id][h_<i>_ge0] rows when the capacity or a height may be negative; the
# solver rejects such a model when the constraint is posted, so no case has them.)
#
# sat enumerates the placements that keep every checkpoint within capacity; unsat
# forces more load onto one than the capacity allows. cumulative_var_height_sat
# drives enough load to pin the scc contributions. cumulative_var_duration_sat has
# both start and length vary, so sa is reified on s + l directly and the diagonal
# sact_{i,i} is minted, since a task whose length can vary is not trivially running
# at its own start. The solver's proof-only end = s + l, which cake has no
# counterpart for, is introduced inside the proof as a conservative extension, so
# there is nothing in the OPB to match. cumulative_mixed_sat covers what the others
# do not: a variable capacity, a start that can be negative (so sb and sa carry a
# sign bit), constant lengths above one (so sa's right-hand side shifts), and one
# task inactive for each reason, zero length and zero height, which neither side
# gives a flag or a row. Its 264 solutions are 0, 72 and 192 at capacities 1, 2
# and 3.
add_scp_chain_test(cumulative_sat              none)
add_scp_chain_test(cumulative_var_sat          none)
add_scp_chain_test(cumulative_var_height_sat   strict)
add_scp_chain_test(cumulative_var_duration_sat strict)
add_scp_chain_test(cumulative_mixed_sat        none)
add_scp_chain_test(cumulative_unsat            none)

# none (chain-only): cumulative_optional, cumulative with a presence per task (a
# {0,1} variable or the constant 1). cake_pb_cp has encoded it since CakeML
# 930601d6 (#1417): the start-checkpoint block above with [p_i = 1] added as a
# conjunct of each sact flag, which is the solver's encoding, under the same names
# and labels. Stays none for #1193: the presences are {0,1} variables, whose bound
# rows differ, which is the only difference on the sat case; the unsat case's {0,1}
# starts add the 0-versus-1 coefficient on an implied half, as cumulative has.
# sat is the #1417 example, with a variable length and one constant presence;
# unsat has two present length-2 tasks starting at 0 or 1, which always share
# time 1, over capacity 1, beside a third with a variable presence.
add_scp_chain_test(cumulative_optional_sat   none)
add_scp_chain_test(cumulative_optional_unsat none)

# increasing / decreasing / strictly_*: the sequence of variables is (strictly)
# monotone. cake encodes the family as the chain of consecutive comparisons
# vars[i] (</<=/>/>=) vars[i+1], labelled @c[id][i]; the solver's IncreasingChain
# emits exactly those comparison constraints, so the ascending forms byte-match
# (strict) -- they ride the #274/#275 comparison conform, no #358 ladder, and the
# propagator prunes by RUP (it never cites the chain steps by line/label), so the
# proof verifies against cake's OPB directly. SAT enumerates the monotone
# sequences; UNSAT is a pigeonhole (more strictly-increasing positions than the
# domain holds). The descending forms reverse the variable list internally, so a
# multi-step descending chain emits its pairwise comparisons in the reverse order
# to cake (and the solver leaves them unlabelled), which defeats opbdiff's ordered
# fallback -- hence strictly_decreasing_unsat is chain-only (none). It still
# chain-verifies (order-independent, since the proof is pure RUP). A single-step
# descending case (decreasing_sat, two variables) has only one comparison, so the
# order is trivially the same and it byte-matches (strict).
add_scp_chain_test(increasing_sat              strict)
add_scp_chain_test(increasing_unsat            strict)
add_scp_chain_test(strictly_increasing_sat     strict)
add_scp_chain_test(strictly_increasing_unsat   strict)
add_scp_chain_test(decreasing_sat              strict)
add_scp_chain_test(strictly_decreasing_unsat   none)

# none (chain-only): table (the variables take one of the listed allowed tuples)
# and negative_table (they take none of the listed forbidden tuples). A tuple
# entry is an integer or `*` (a wildcard matching any value); the solver and
# cake_pb_cp agree on this s-expr shape exactly. Stays none, though since #1115
# the table rows have cake's shape and labels. What still differs is in how the
# variables are written: cake writes the definition of a ge literal at a
# variable's lower bound, or one past its upper bound, with a 0 coefficient on
# the literal where the solver writes 1, and the same goes for an all-wildcard
# tuple's trivially true row; and the solver writes a {0,1} variable's eq
# literals as its bit (#1193). In these four cases only the ge rows differ.
# table_sat allows three of the nine pairs;
# table_unsat's only allowed tuple lies outside the domains. negative_table_sat
# forbids the diagonal, leaving the off-diagonal pairs; negative_table_unsat uses
# `(* k)` wildcard rows to forbid every value of one variable, emptying its domain.
add_scp_chain_test(table_sat              none)
add_scp_chain_test(table_unsat            none)
add_scp_chain_test(negative_table_sat     none)
add_scp_chain_test(negative_table_unsat   none)

# smart_table, a disjunction over rows, each row a conjunction of entries --
# (v1 op v2) (binary), (v op c) (unary value) or (v in|notin (c...)) (unary set),
# with op one of < <= = != > >=. The solver's encoding is cake_pb_cp's, names
# included (#1412): row flags x[_1][k], one sgt/slt/seq flag per ordered pair of
# variables, a unary value entry as its own literal, a set entry as a flag over
# the listed values. So any table chains. A case stays none only where opbdiff
# reports a row that is trivially true on both sides, which cake writes with a
# literal coefficient 0 and the solver with 1 (#358): an atom past a bound, an
# empty set, an entry-free row.
add_scp_chain_test(smart_table_sat        strict)
add_scp_chain_test(smart_table_unsat      none)
# A row whose entry names C, which the scope (A B) does not list. cake_pb_cp
# encodes the entry all the same, and the solver used to abort on it (#1119).
add_scp_chain_test(smart_table_outside_scope_sat  strict)
# Three rows over all six binary operators, sharing and negating pair flags.
add_scp_chain_test(smart_table_mixed_ops_sat      strict)
# Binary entries alongside unary value entries.
add_scp_chain_test(smart_table_unary_sat          strict)
# Every entry kind: each binary operator, a reversed pair, every unary operator,
# in and notin with empty, duplicated and out-of-domain values.
add_scp_chain_test(smart_table_entry_kinds_sat    none)
# A set flag is a disjunction, so the solver derives at the root which values
# each `in` set excludes. Each case needs one kind of those lines: a set's ends,
# and an interior gap. Without them the proof fails, here and against our own OPB.
add_scp_chain_test(smart_table_in_set_ends_unsat  none)
add_scp_chain_test(smart_table_in_set_gap_unsat   none)

# lex_smart_table, which desugars to a SmartTable with one row per common-prefix
# position, plus an equal-prefix row when vars_1 is the longer array, exactly as
# cake_pb_cp desugars it, so the two encodings agree flag for flag. These two
# cases pin the empty common prefix in both directions: cake encodes an empty
# vars_2 as a single entry-free row that every assignment matches (none, for that
# row's coefficient), and an empty vars_1 as no row at all. The first is the row
# LexSmartTable once failed to build when vars_1 is the longer array (issue
# #1138), which made it report no solution.
add_scp_chain_test(lex_smart_table_empty_right_sat   none)
add_scp_chain_test(lex_smart_table_empty_left_unsat  strict)

# strict or none, case by case --
# three more cake-ready globals whose writers already emit
# cake_pb_cp's shape, so they are one reader function away from the chain.
#   all_different_except (vars) (excluded) -- pairwise distinct, except that any
#     number of variables may share an excluded value (the empty excluded list is
#     plain all_different).
#   at_most_one (vars) val -- at most one variable equals val.
#   among (vars) (values) how_many -- exactly how_many variables take a
#     value-of-interest.
# among byte-matches cake (strict), and so does all_different_except, whose pairs
# are all_different's: x[id][i_j] (true for vars[i] > vars[j]) and rows
# @c[id][<i>lt<j>] / [<i>gt<j>], each also escaped by an excluded value.
# all_different_except_duplicate stays none: its excluded values -2 and 3 lie
# outside Z's domain 0..2, and the order literals that places at Z's bounds differ
# by the 0-versus-1 coefficient (#358). at_most_one's
# rows reference no order or equality literal, and differ from cake's in polarity,
# labels and one coefficient of two rows per position. The
# refutation (unsat) cases verify via RUP; the enumeration (sat) cases verify
# because the clauses use the eq literals cake also provides. all_different_except
# sat exempts a value from distinctness (off-diagonal plus the exempt diagonal),
# unsat is a four-into-three pigeonhole; at_most_one unsat pins two variables to
# the value; among counts occurrences of a value, unsat demanding more than the
# candidates can supply. (The sibling precedence globals -- value_precede and
# seq_precede_chain -- are conformed and chain separately, below.)
add_scp_chain_test(all_different_except_sat    strict)
add_scp_chain_test(all_different_except_unsat  strict)
# Posted out of creation order, (C A B), with two excluded values: the pairs are
# indexed by .scp position, as for all_different_unordered_sat.
add_scp_chain_test(all_different_except_unordered_sat strict)
# Two repeated variables, X and Y, each forced into the two excluded values, which
# lie either side of and between the runs removed; the forcing is one RUP range
# removal per run against the aliased pair's own rows (#988).
add_scp_chain_test(all_different_except_duplicate  none)
add_scp_chain_test(at_most_one_sat             none)
add_scp_chain_test(at_most_one_unsat           none)
add_scp_chain_test(among_sat                   strict)
add_scp_chain_test(among_unsat                 strict)
# #1413: values a variable's declared bounds exclude get no term (or, for an
# unreachable Element index, no row); cake drops them in step since CakeML 930601d6.
add_scp_chain_test(among_out_of_bounds_sat     strict)

# none (chain-only): symmetric_all_different (the assignment is an involution: if
# var i takes value start + j then var j takes value start + i). cake's encoder is
# eager at the value boundaries (eq(0) <=> ge(0) & ~ge(1), defining the always-true
# ge(0) and always-false ge(ub+1)), and the per-value pairwise-distinctness RUP its
# enumeration proof cites only collapses once those boundary literals are pinned.
# With the eager boundary encoding as the default and ge(lower)/ge(ub+1) pinned as
# persistent top-of-proof lines (so the pin survives VeriPB's post-solx enumeration
# restriction), both the sat enumeration and the unsat refutation chain-verify.
# Stays none: the rest of the bit/eq encoding still diverges from cake's labels.
# sat enumerates the involutions of three elements; unsat is a four-into-three
# pigeonhole (the involution cannot make four variables pairwise distinct over a
# three-value domain).
add_scp_chain_test(symmetric_all_different_sat    none)
add_scp_chain_test(symmetric_all_different_unsat  none)

# strict or none, case by case --
# element_2d -- result = array[i - off_i][j - off_j] over a
# two-dimensional array. cake reads the array as a list of rows ((row) ...) and
# the solver writes that shape, so it is one reader away (the 1-D element was
# already covered). Like 1-D element it reifies the per-entry equality on the
# index variables' own eq literals, so it stays none for the same lazy-vs-eager
# variable-encoding reason (#358) but chain-verifies: sat enumerates the four
# cells of a constant 2x2 array; unsat forces the result outside every cell.
# (Binary min/max need no new case: Min/Max are written as a two-element
# array_min/array_max, already covered. knapsack chains too, now that the
# solver labels its rows as cake does; see its own case below.)
add_scp_chain_test(element_2d_sat              none)
add_scp_chain_test(element_2d_unsat            none)
# #1413: values a variable's declared bounds exclude get no term (or, for an
# unreachable Element index, no row); cake drops them in step since CakeML 930601d6.
# The 1-D case byte-matches (strict); the 2-D one has a {0,1} index (#1193).
add_scp_chain_test(element_unreachable_index_sat     strict)
add_scp_chain_test(element_2d_unreachable_index_sat  none)

# none (chain-only): value_precede / seq_precede_chain. Both build a proof-only
# first-occurrence index pos[v] per chain value (the sentinel n meaning "v is
# absent"); the upper-bound and existence constraints pin pos[v] to the leftmost
# occurrence, and the precede constraints order first occurrences. The solver now
# materialises pos[v] from cake's value-keyed flag family -- bits v[id][v_b][pos],
# reified ge flags v[id][v_k][pge] -- exactly matching cake's encoder, so its RUP
# steps resolve against cake's OPB (previously pos[v] was a generic proof-only
# integer variable named p[..]/po[..], foreign to cake). seq_precede_chain
# delegates to value_precede (clamp + chain 1..m), so it comes along.
# An absent value is forced to pos[v] >= n by the existence pins and must then be
# pinned to exactly n at a solution. When n = 2^w - 1 the w-bit sum spans exactly
# [0, n], so the bits alone pin it; when n is not of that form the top bits are
# free and an explicit pos[v] <= n bound is required. cake_pb_cp used to omit that
# bound, leaving its own OPB under-determined for absent values at non-exact widths
# (a gap flagged upstream), so the *_sat/*_unsat cases below stayed at n = 3 (the
# solver omitted the redundant bound there to byte-match cake). Upstream
# f43d14aa8 now emits the pos[v] <= n bound row unconditionally (@c[id][ubn_<v>]),
# and the solver emits it to match, so the chain verifies at any width -- the
# _nonexact_sat cases use n = 4 (pos in [0, 4], a 3-bit sum that over-represents),
# whose all-absent solutions only pin pos[v] via that bound. value_precede_unsat
# pins a leading value with no legal predecessor; seq_precede_chain_unsat starts
# the sequence at 2 (1 absent).
# Why these stay none, measured rather than assumed (#604, which value-keyed the
# ub/ex roles and so made the label sets comparable at all). The three
# value_precede cases now have *label sets identical to cake's*, and every one of
# the constraint's own rows compares equal; opbdiff --match-labels reports 60
# matches / 3 differing / 0 only-in-A / 0 only-in-B on value_precede_sat, and all
# three differing rows are the variables' boundary reifications @i[X][ge0][r] --
# cake pins the always-true ge0 with a zero coefficient where the solver reifies
# it, the lazy-vs-eager variable-encoding divergence of #358 that puts every case
# in this file's `none` section here. So strict/aux is one #358 away, not one
# constraint fix away. seq_precede_chain has a second, smaller gap: cake emits a
# per-position clamp row @c[id][<i>cl] whenever m >= 1, while the solver clamps
# only when the declared domains actually exceed m (they do not, in these cases),
# so cake's OPB carries 3-4 rows the solver's does not -- harmless, since they are
# redundant there and the chain verifies, but a label-set difference on top of
# #358. Recurrence of #604 itself is guarded at the source instead: ProofModel
# now throws on a duplicate @label, so it no longer depends on this mode.
add_scp_chain_test(value_precede_sat            none)
add_scp_chain_test(value_precede_nonexact_sat   none)
add_scp_chain_test(value_precede_unsat          none)
# #1413: values a variable's declared bounds exclude get no term (or, for an
# unreachable Element index, no row); cake drops them in step.
add_scp_chain_test(value_precede_out_of_bounds_sat  none)
add_scp_chain_test(seq_precede_chain_sat            none)
add_scp_chain_test(seq_precede_chain_nonexact_sat   none)
add_scp_chain_test(seq_precede_chain_unsat          none)

# none (chain-only): knapsack. Per coefficient row the encoding is a single linear
# equality sum_i coeffs[row][i]*vars[i] = totals[row] -- arithmetically identical to
# cake's. cake labels each row's equality under the constraint's own id, with
# the row in the tag (@c[<id>][<row>_le]/[<row>_ge]); the solver now matches that
# (was a row-indexed role
# @c[_1][le<row>] on one id), so the DP propagator's pol steps -- which cite these
# rows by label -- resolve against cake's OPB. sat enumerates the {0,1} item picks
# whose weighted sums hit the totals; unsat fixes a total beyond any achievable sum.
add_scp_chain_test(knapsack_sat    none)
add_scp_chain_test(knapsack_unsat  none)

# strict or none, case by case --
# sort (y = x sorted non-decreasing). cake_pb_cp and the solver
# now share the encoding exactly: a non-decreasing chain @c[id][<i>], pairwise
# stable before flags x[id][ip_i][bf], a proof-only stable rank pos[i] built as the
# bit-sum of cake's flag bits v[id][i_b][pos] (so the OPB carries no eq/ge ladder),
# the rank equation pos[i] = sum_ip before[ip][i] (@c[id][rge/rle<i>]), and the
# position channel @c[id][cle/cge<i>_<j>] guarded by the bit-conjunction spelling j.
# The Mehlhorn-Thiel propagator reasons over pos[i] == j atoms, but those are NOT in
# the OPB -- they are introduced lazily in the proof when first used during search,
# so they verify against cake's lean OPB. sat enumerates the sorted images of three
# 0..2 values; unsat forces y0 >= 2 while y1 <= 1, impossible for a sorted sequence.
# sort_sat byte-matches cake (strict). sort_unsat's y1 is a {0,1} variable (#1193),
# and arg_sort's cases have rows a domain implies, where cake writes a 0 coefficient
# on the literal and the solver 1 (#358).
add_scp_chain_test(sort_sat    strict)
add_scp_chain_test(sort_unsat  none)
add_scp_chain_test(arg_sort_sat    none)
add_scp_chain_test(arg_sort_unsat  none)

# multiply: Multiply's bit-product proof conformed to cake's magnitude-bit-product
# encoding (fresh x[id][axis_i][bin] magnitude flags, reified sign atoms, product
# channelled to |Z|). The signed cases exercise cake's four sign-gated magnitude
# rows per operand and the six sign clauses: the propagator picks the negative rows
# via cake's [v>=0] atoms and pins z's sign = sign(x)*sign(y). signed_sat and
# square_sat byte-match cake (strict). The rest stay none: each has rows a domain
# implies (a [v >= 0] over a non-negative operand, an atom at a bound), where cake
# writes a 0 coefficient on the literal and the solver 1 (#358).
add_scp_chain_test(multiply_sat           none)
add_scp_chain_test(multiply_unsat         none)
add_scp_chain_test(multiply_signed_sat    strict)
add_scp_chain_test(multiply_signed_unsat  none)
# aliased shapes go through the same slot-keyed emitters natively: cake
# accepts repeated variables in multiply arguments (no distinctness
# hypotheses in its soundness theorems), so squares chain-verify too
add_scp_chain_test(multiply_square_sat    strict)
add_scp_chain_test(multiply_square_unsat  none)
add_scp_chain_test(multiply_result_alias_sat none)

# divide: truncated division x = q*y + r, |r| < |y|, sign(r) = sign(x). The
# proof emits cake's divide OPB: |Q| axis-0 and |Y| axis-1 magnitude channels,
# the bit-product grid over those two magnitudes, remainder rows ranging x minus
# the grid sum gated on sign(x) (rem_pos on [x>=0], rem_neg on [x<1]), and the
# five division sign clauses. No product and no remainder is materialised: the
# propagator works on the magnitudes and the grid sum, and the exposed quotient's
# sign is pinned off the sgn_* clauses. Every sign of every operand takes this
# one path. divide_sat / divide_unsat have a non-negative dividend; signed_sat a
# zero-spanning divisor, and signed_unsat is contradictory (x>0, y>0 forces q>=0
# but q<0). The divide_neg_* cases have a strictly negative dividend: neg_yspan
# flips sign(q) with a zero-spanning divisor, neg_negneg forces q>=0, and
# neg_unsat is contradictory.
#
# none, not strict, for divide and modulus alike. Every case chain-verifies, and
# opbdiff's strict (and aux) comparison fails on two benign classes only
# (2026-11-25, cake CakeML 930601d6, #1066): cake defines the i[V][eq0] atom
# (@i[V][eq0][f], [r]) for operands whose eq0 we never define; and where an
# operand's declared domain is non-negative, a row whose [v >= 0] term is vacuous
# carries coefficient 1 from us and 0 from cake (the shared atom definition, and
# the constraint's own Zlt0_ge / Ylt0_ge), as in multiply's none cases.
add_scp_chain_test(divide_sat             none)
add_scp_chain_test(divide_unsat           none)
add_scp_chain_test(divide_signed_sat      none)
add_scp_chain_test(divide_signed_unsat    none)
add_scp_chain_test(divide_neg_sat         none)
add_scp_chain_test(divide_neg_yspan_sat   none)
add_scp_chain_test(divide_neg_negneg_sat  none)
add_scp_chain_test(divide_neg_unsat       none)
# A dividend spanning zero (divide_span_*) has both the x>=0 and the x<1
# remainder rows live, and a rejected (x,y,q) leaf refutes off them once the
# magnitudes are pinned by the assigned q and y. span_yspan spans BOTH operands;
# span_unsat has |q| too big.
add_scp_chain_test(divide_span_sat        none)
add_scp_chain_test(divide_span_yspan_sat  none)
add_scp_chain_test(divide_span_unsat      none)

# modulus: the same truncated-division relation exposing r instead of q. cake's
# modulus OPB leaves the quotient a FREE axis-0 magnitude (no i[Q], no channel):
# the exposed r reads its identity r = x - |q||y| off the id_pos rows and 0 <= r <
# |y| off rng_*, while the quotient magnitude |q| is a state variable whose own
# cake-named bits ARE that magnitude. The divisor magnitude |y| is a second
# magnitude state variable (absy) pinned to |y| by cake's Yge0/Ylt0 channel, and
# the bit-product grid multiplies the two non-negative magnitudes with no signed
# reasoning; the tabulation recovers the signed quotient. The identity splits on
# sign(x): r = x - Sum gated [x>=0] and r = x + Sum gated [x<1], with the range
# and sign rows bounding r. big_sat widens the bit counts and fixedy_sat fixes
# the divisor. The signed_* cases exercise a fixed-negative / zero-spanning /
# larger / unsat divisor; signed_dividend / negneg / fully_signed exercise x < 0,
# both operands negative, and both spanning zero. none, for the same two benign
# opbdiff classes as divide.
add_scp_chain_test(modulus_sat                  none)
add_scp_chain_test(modulus_unsat                none)
add_scp_chain_test(modulus_big_sat              none)
add_scp_chain_test(modulus_fixedy_sat           none)
add_scp_chain_test(modulus_signed_divisor_sat   none)
add_scp_chain_test(modulus_yspan_sat            none)
add_scp_chain_test(modulus_signed_big_sat       none)
add_scp_chain_test(modulus_signed_unsat         none)
add_scp_chain_test(modulus_signed_dividend_sat  none)
add_scp_chain_test(modulus_fully_signed_sat     none)
add_scp_chain_test(modulus_negneg_sat           none)
add_scp_chain_test(modulus_signed_dividend_unsat none)

# strict: min_distance. z is the smallest distance D[x_i, x_j] over the pairs of
# positions, each x_i picking a site 0..n-1, with an optional matrix of pairwise
# requirements. cake_pb_cp has encoded it since CakeML 930601d6 (#1417), with the
# solver's rows and cake's names for them: value flags v[id][a][u] (some position
# is on site a), [d] (two are), v[id][a_b][w] (sites a and b both used) and
# v[id][t][m] (a distance below level t is attained), and labelled rows
# @c[id][mindist_dup_<a>|pair_<a>_<b>|req_<i>_<j>_<a>_<b>|guard_<t>]. The positions'
# domains reach one past the sites at each end on purpose: a site at a variable's
# bound would make cake write that bound's ge-literal definition with a 0
# coefficient where the solver writes 1 (#358), and opbdiff would have to be off.
# Values outside the sites are infeasible on both sides. So these are strict, and
# check the names. sat and requirements_sat enumerate (27 and 8 solutions); unsat
# asks for z >= 5, where no placement does better than 3; maximize_opt has four
# sites, and the best placement's minimum distance is 3.
add_scp_chain_test(min_distance_sat              strict)
add_scp_chain_test(min_distance_unsat            strict)
add_scp_chain_test(min_distance_requirements_sat strict)
add_scp_chain_test(min_distance_maximize_opt     strict)

# strict: difference, a set of x - y <= d edges, each half-reified on a condition if
# it carries one. cake_pb_cp has encoded it since CakeML 4dea5ec8f (#1417), one
# linear row @c[id][e<i>] per edge. The condition is over a 0..3 variable to keep
# clear of the {0,1} divergence. sat enumerates both sides of the condition (103
# solutions); unsat holds it true, which closes a cycle of weight -1.
add_scp_chain_test(difference_sat    strict)
add_scp_chain_test(difference_unsat  strict)

# strict: the difference-logic presolver, which adds a propagator and proof steps,
# but no row and nothing in the .scp, so cake_pb_cp checks its proof against the
# constraints as posted (#1374). Both comparison and linear donors, since their rows
# are labelled by different code. unsat is a cycle of weight -1 over 0..500, which the
# propagator it installs refutes at the root.
add_scp_chain_test(difference_presolved_sat    strict --difference-logic)
add_scp_chain_test(difference_presolved_unsat  strict --difference-logic)

# none (chain-only): subgraph, two clauses @c[id][sgf<e>] / [sgt<e>] per edge, which
# cake_pb_cp has encoded since CakeML 4dea5ec8f (#1417). Node and edge variables are
# {0,1} by definition, so this family always meets #1193: the solver writes [n = 1]
# as i[n][b0] and cake as i[n][eq1]. Its inferences are RUP, which reads through the
# difference, so the chain verifies.
add_scp_chain_test(subgraph_sat    none)
add_scp_chain_test(subgraph_unsat  none)

# strict: the negated inequalities, `_not` and `_not_if`, scalar and linear, which
# cake_pb_cp has read since CakeML 97bbcd816 (#1417). cake writes the opposite
# inequality's one row for each, under the bare @c[id], and so does the solver. The
# solver only ever writes lin_less_equal for a linear one, so the other three
# lin_<cmp>_not spellings would be re-emitted as that; scp_reader_test covers them.
add_scp_chain_test(less_than_not_sat           strict)
add_scp_chain_test(less_than_not_if_sat        strict)
add_scp_chain_test(less_equal_not_sat          strict)
add_scp_chain_test(less_equal_not_if_sat       strict)
add_scp_chain_test(greater_than_not_sat        strict)
add_scp_chain_test(greater_than_not_if_sat     strict)
add_scp_chain_test(greater_equal_not_sat       strict)
add_scp_chain_test(greater_equal_not_if_sat    strict)
add_scp_chain_test(lin_less_equal_not_sat      strict)
add_scp_chain_test(lin_less_equal_not_if_sat   strict)
add_scp_chain_test(lin_less_equal_not_unsat    strict)
