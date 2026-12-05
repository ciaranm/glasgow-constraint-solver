gcs_minizinc_test(minizinc-regex regex.mzn true true)

# Start states other than 1 (#1328), which fzn-glasgow has to renumber to
# Regular's state 0 consistently across the table's rows, its targets and the
# final states. The shapes model packs four automata, and --fzn-count checks all
# four reached the builtin. The other two are empty sequences whose start state
# is final and state 1 is not, and the other way round.
gcs_minizinc_test(minizinc-regularstart start.mzn true true
    OPTIONS --fzn-count 4 glasgow_regular --reference-std)

gcs_minizinc_test(minizinc-regularstartempty start_empty.mzn true true
    OPTIONS --fzn-pattern glasgow_regular --reference-std)

gcs_minizinc_test(minizinc-regularstartemptynot start_empty_not.mzn true true
    OPTIONS --unsatisfiable --fzn-pattern glasgow_regular --reference-std)

# A reified regular with a start state other than 1, as MiniZinc 2.10's
# fzn_regular_reif flattened it before fzn_regular_reif.mzn replaced it: a
# plain glasgow_regular over two extra states, with q0 passed through. It is
# hand-written JSON (taken from 2.10.1's output), so it still pins that
# dispatch whatever the redefinitions do; minizinc-regular-reif covers the
# reified forms from a model.
gcs_fzn_json_test(minizinc-regularreifstart-fzn reif_start.fzn)

# More shapes (#1006): variables whose domains reach past the alphabet on both
# sides, the fail state in the table, an unreachable final state, a sequence
# indexed from 0, one of length 1, and a one-state automaton over a sequence
# with a repeated variable and a constant. --fzn-count insists all three
# reached the builtin.
gcs_minizinc_test(minizinc-regular-shapes shapes.mzn true true
    OPTIONS --fzn-count 3 glasgow_regular --reference-std)

# No final states, so nothing is accepted.
gcs_minizinc_test(minizinc-regular-nofinal no_final.mzn true true
    OPTIONS --unsatisfiable --fzn-pattern glasgow_regular --reference-std)

# Reified, half-reified and negated calls, over values outside the alphabet
# (including the ones the augmented automaton uses as markers), a constant
# outside it, a fail state, a start state other than 1, an index set from 0,
# and empty sequences. fzn_regular_reif.mzn hands each to glasgow_regular, which
# --fzn-count checks. MiniZinc 2.9 refuses a reified regular for every other
# solver, and from 2.10 the standard library's construction makes a value
# outside the alphabet impossible rather than the control false for any solver
# with its own regular, so native Gecode finds this model unsatisfiable. Hence
# reif.expected, which is the solution set of -G std on 2.10 and 2.11.
gcs_minizinc_test(minizinc-regular-reif reif.mzn true true
    OPTIONS --fzn-count 5 glasgow_regular --skip-default-reference --expected)

# The same over an enum whose transition table covers only part of it, which is
# how an ordinary model meets a value outside the alphabet.
gcs_minizinc_test(minizinc-regular-reif-enum reif_enum.mzn true true
    OPTIONS --fzn-count 1 glasgow_regular --skip-default-reference --expected)
