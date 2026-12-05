gcs_minizinc_test(minizinc-cumulative basic.mzn false true)

gcs_minizinc_test(minizinc-cumulative-mode mode.mzn true true)

gcs_minizinc_test(minizinc-cumulative-var var.mzn true true)

# Optional tasks. --fzn-pattern is the reachability guard: MiniZinc's cumulative
# wrapper is free to rewrite the constraint into a decomposition, and if it did,
# these tests would agree with the default solver and verify their proofs
# without glasgow_cumulative_opt ever running.
gcs_minizinc_test(minizinc-cumulative-opt opt.mzn true true
    OPTIONS --fzn-pattern glasgow_cumulative_opt --reference-solver chuffed)

gcs_minizinc_test(minizinc-cumulative-opt-obj opt_obj.mzn false true
    OPTIONS --fzn-pattern glasgow_cumulative_opt --reference-solver chuffed)

# Pins the glasgow_cumulative_opt signature against the solver directly, so a
# MiniZinc version that re-routes around the builtin cannot take this coverage
# with it. The expected solutions are the hand-countable set: 9 with both tasks
# absent, 9 with each alone, and the 2 non-overlapping placements with both.
gcs_fzn_json_test(minizinc-cumulativeopt-fzn opt_fzn.fzn)

# The shapes a front end hands cumulative (#1006), several to a model, so
# --fzn-count insists that each reached the builtin: MiniZinc's wrapper turns a
# cumulative whose fixed heights cannot share the resource into a disjunctive,
# and drops a single task with a fixed height, and either would pass against the
# reference without glasgow_cumulative running. The count's closing quote keeps
# glasgow_cumulative_opt out of it. --reference-std adds the standard
# library's decomposition, since native Gecode has its own cumulative.
gcs_minizinc_test(minizinc-cumulative-shapes shapes.mzn true true
    OPTIONS --fzn-count 5 "glasgow_cumulative\"" --reference-std)

# The same for optional tasks, whose redefinition splits each start with
# occurs/deopt and guards a start fixed absent. Chuffed and Gecode under -G std
# decompose, and native Gecode propagates optional tasks itself where the
# durations, heights and capacity are fixed, as for the other opt lanes above.
gcs_minizinc_test(minizinc-cumulative-opt-shapes opt_shapes.mzn true true
    OPTIONS --fzn-count 3 glasgow_cumulative_opt --reference-solver chuffed --reference-std)

# Capacities whose domains reach below zero, as a variable, as an expression
# whose introduced variable MiniZinc leaves declared below zero, and under
# optional tasks; and a direct call with no tasks, which leaves its capacity
# alone. The standard library constrains a capacity to be non-negative whenever
# there is a task, and Cumulative refuses one that can be negative, so the
# redefinitions hand it one declared from 0.
gcs_minizinc_test(minizinc-cumulative-negcapacity negative_capacity.mzn true true
    OPTIONS --fzn-count 2 "glasgow_cumulative\"" --fzn-count 1 glasgow_cumulative_opt --reference-std)
