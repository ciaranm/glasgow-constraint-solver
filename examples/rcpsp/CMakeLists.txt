add_executable(rcpsp rcpsp.cc)
target_link_libraries(rcpsp PRIVATE glasgow_constraint_solver)
target_link_libraries(rcpsp PRIVATE cxxopts)

# Three registrations, covering the three proof conclusions and branchings this
# example can reach. They need distinct basenames so that a parallel ctest does
# not race them over one set of proof files (#562).
add_test(NAME rcpsp COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash $<TARGET_FILE:rcpsp>)

# The decision variant, with a deadline below the optimal makespan, so this
# entry covers the UNSATISFIABLE conclusion as well as the BOUNDS one above.
add_test(NAME rcpsp_deadline COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_deadline
    $<TARGET_FILE:rcpsp> --size 14 --seed 0 --deadline 16)

# Bisecting a start time's domain rather than enumerating it, which makes the
# search decisions inequalities rather than equalities, and so gives the
# scheduling propagators a different proof shape to justify.
add_test(NAME rcpsp_split COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_split
    $<TARGET_FILE:rcpsp> --value-order split)

# RCPSP/max: maximum time lags, so the network of difference constraints has
# cycles rather than being a DAG. Seed 3 at this size actually gets some; a
# smaller one can draw none at all, which would make this a duplicate of the
# first entry without saying so.
add_test(NAME rcpsp_max_lags COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_max_lags
    $<TARGET_FILE:rcpsp> --size 12 --seed 3 --max-lag-density 0.3)

# A maximum lag tightened one unit past its longest path, so the instance is
# unsatisfiable through a negative cycle that no single constraint is violated
# by. Root propagation refutes it before search ever starts, so the conclusion
# is BOUNDS INF <= obj <= INF rather than rcpsp_deadline's UNSATISFIABLE: the
# same fact, reached as an optimisation with no feasible solution rather than as
# a decision. Discriminating: the same instance without --infeasible is optimal
# at makespan 12 in 82 recursions, and with a slack-2 lag instead is optimal at
# 14, so this entry fails if the tightening stops biting.
add_test(NAME rcpsp_infeasible COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_infeasible
    $<TARGET_FILE:rcpsp> --size 8 --seed 1 --infeasible)

# The ProGen/max .sch reader, on an instance whose arcs are start-to-start and
# include a maximum lag, and which has a dummy source and sink of zero duration.
add_test(NAME rcpsp_sch COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_sch
    $<TARGET_FILE:rcpsp> --file ${CMAKE_CURRENT_SOURCE_DIR}/sample.sch)

# The plain-RCPSP .dzn reader, which is a different format entirely: a demand
# matrix and finish-to-start successor sets rather than a token stream of
# start-to-start arcs.
add_test(NAME rcpsp_dzn COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_dzn
    $<TARGET_FILE:rcpsp> --dzn ${CMAKE_CURRENT_SOURCE_DIR}/sample.dzn)

# The same instance with both inferring presolvers, whose derived Cumulatives
# are proved rather than asserted --- so this is the end-to-end proof check for
# those certificates on a model read from a file, as opposed to the presolvers'
# own fixtures. sample.dzn is built so that each conflicting pair is witnessed
# by a different resource, which is the case no single posted Cumulative can
# reach; both presolvers report a capacity bound of 6, and the optimum is 6.
add_test(NAME rcpsp_dzn_inferred COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_dzn_inferred
    $<TARGET_FILE:rcpsp> --dzn ${CMAKE_CURRENT_SOURCE_DIR}/sample.dzn --infer-cumulative --infer-disjunctive)

# The same, with each presolver's makespan bound corrupted by one. What this
# covers that the presolvers' own mutation fixtures do not is the *forwarding*:
# the spec field, the stats callback and the flag that reaches them all live
# here rather than in a presolver, and a forward that bit-rotted would leave an
# honest proof behind and nothing to say so --- the shape a no-op presolver
# passing every check has, one layer out. Both lanes, because the two presolvers
# forward it separately.
add_test(NAME rcpsp_dzn_inferred_disjunctive_mutated COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_expect_verify_failure.bash --expect "${GCS_VERIPB_REJECTS_RUP}"
    --basename rcpsp_dzn_inferred_disjunctive_mutated
    $<TARGET_FILE:rcpsp> --dzn ${CMAKE_CURRENT_SOURCE_DIR}/sample.dzn --infer-disjunctive --mutate-makespan-bound)
add_test(NAME rcpsp_dzn_inferred_cumulative_mutated COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_expect_verify_failure.bash --expect "${GCS_VERIPB_REJECTS_RUP}"
    --basename rcpsp_dzn_inferred_cumulative_mutated
    $<TARGET_FILE:rcpsp> --dzn ${CMAKE_CURRENT_SOURCE_DIR}/sample.dzn --infer-cumulative --mutate-makespan-bound)

# The minimum clique size, which the mutation is what makes testable at all.
# A plain verify lane cannot see this flag: raising the minimum removes a
# derived Cumulative, and a proof with one fewer honest derivation in it
# verifies exactly as happily as one with it, so such a lane would pass with the
# forward deleted --- the same shape as the paragraph above, one flag further
# along. Running it against --mutate-makespan-bound inverts that, and the lane
# is the sibling of rcpsp_dzn_inferred_disjunctive_mutated rather than a variant
# of rcpsp_dzn_inferred: at the default of three, sample.dzn's one clique is
# posted, its makespan bound derived, the mutation corrupts it and veripb
# refuses, which is what that lane asserts. At five no clique survives, so no
# bound is derived, the mutation has nothing to corrupt, and the honest proof
# verifies --- which is what this lane asserts. So the two disagree on the same
# instance under the same mutation, and disagree only because the flag arrives.
# Five rather than two: sample.dzn's only clique has three members, so a lane at
# two is byte-identical to the default and would pass with the flag deleted.
add_test(NAME rcpsp_dzn_inferred_min_clique_size COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash
    --basename rcpsp_dzn_inferred_min_clique_size
    $<TARGET_FILE:rcpsp> --dzn ${CMAKE_CURRENT_SOURCE_DIR}/sample.dzn --infer-disjunctive --mutate-makespan-bound
    --infer-disjunctive-min-clique-size 5)

# Enumeration rather than optimisation, so this one reaches the COMPLETE
# ENUMERATION conclusion, which none of the others do.
add_test(NAME rcpsp_all COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_all
    $<TARGET_FILE:rcpsp> --size 5 --seed 2 --resources 1 --all)

# A capacity-one resource posted as Disjunctive rather than Cumulative. The two
# must search identically --- both are time-table at capacity one --- so this
# covers the Disjunctive proof path over a resource rather than over the machine.
add_test(NAME rcpsp_unary COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_unary
    $<TARGET_FILE:rcpsp> --size 10 --seed 4 --resources 1 --capacity 1 --max-demand 1 --unary disjunctive)

# The per-rule firing counters (#729), as a pair: a rule that is switched off
# must report four zeroes, and the same rule switched on must report firings.
# Together they say the counter is wired to the rule it is named after, which is
# the failure that matters --- an increment in the wrong branch reports a
# plausible number for ever and nothing says so.
#
# Deliberately not pinned to exact figures. The obvious version of this lane
# asserted the numbers this machine produces, and macOS and ubuntu-24.04 both
# reported different ones: the counts are stable for a given build but not
# across toolchains, and neither is the plain recursion count of this instance.
# That is why the exact figures in this file live in comments and never in an
# assertion.
add_test(NAME rcpsp_rule_counters_off COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:rcpsp> --size 12 --seed 3 --machine-fraction 0.8 --machine disjunctive)
set_tests_properties(rcpsp_rule_counters_off PROPERTIES PASS_REGULAR_EXPRESSION
    "disjunctive_edge_finding_lb: calls=0 firings=0 already_true=0 contradictions=0")

add_test(NAME rcpsp_rule_counters_on COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:rcpsp> --size 12 --seed 3 --machine-fraction 0.8 --machine disjunctive --disjunctive-edge-finding)
set_tests_properties(rcpsp_rule_counters_on PROPERTIES PASS_REGULAR_EXPRESSION
    "disjunctive_edge_finding_lb: calls=[1-9][0-9]* firings=[1-9][0-9]* already_true=[1-9][0-9]* contradictions=0")

# The same pairing for the elastic overload rungs' own rows (#1236), over
# Cumulative resources. On this instance each rung refutes thousands of nodes
# when it is on.
add_test(NAME rcpsp_rule_counters_elastic_off COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:rcpsp> --size 16 --seed 7)
set_tests_properties(rcpsp_rule_counters_elastic_off PROPERTIES PASS_REGULAR_EXPRESSION
    "cumulative_overload_elastic: calls=0 firings=0 already_true=0 contradictions=0")

add_test(NAME rcpsp_rule_counters_elastic_on COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:rcpsp> --size 16 --seed 7 --cumulative-elastic-overload)
set_tests_properties(rcpsp_rule_counters_elastic_on PROPERTIES PASS_REGULAR_EXPRESSION
    "cumulative_overload_elastic: calls=[1-9][0-9]* firings=0 already_true=0 contradictions=[1-9][0-9]*")

add_test(NAME rcpsp_rule_counters_knapsack_on COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:rcpsp> --size 16 --seed 7 --cumulative-knapsack-overload)
set_tests_properties(rcpsp_rule_counters_knapsack_on PROPERTIES PASS_REGULAR_EXPRESSION
    "cumulative_overload_knapsack: calls=[1-9][0-9]* firings=0 already_true=0 contradictions=[1-9][0-9]*")

# The job-shop reader, where *every* resource has capacity one. This is the only
# instance format here that posts a Disjunctive per resource, because no RCPSP
# collection in circulation has a unary resource at all --- which is why the
# unary rules had no file-read instance to be exercised on before it.
#
# This lane takes the default --unary=cumulative, so it covers the reader and
# the capacity-one Cumulative saying the same thing. It reaches the same optimum
# of 23 as the lane below but in 153 recursions against 164: the two globals do
# *not* search alike at their defaults, because Cumulative's overload check is
# on by default and Disjunctive's is not, while Disjunctive has detectable
# precedences and Cumulative has no such rule.
add_test(NAME rcpsp_jss COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_jss
    $<TARGET_FILE:rcpsp> --jss ${CMAKE_CURRENT_SOURCE_DIR}/sample.jss)

# A node limit stops search part-way, before it explores the next branch, so the
# proof must end with the bounds it had established rather than with optimality:
# 20 branches reach makespan 27, and the proof concludes BOUNDS 0 27. Unlike a
# timeout this is the same search on every machine, so the lane is not flaky.
add_test(NAME rcpsp_jss_node_limit COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_jss_node_limit
    $<TARGET_FILE:rcpsp> --jss ${CMAKE_CURRENT_SOURCE_DIR}/sample.jss --node-limit 20)

# The same instance with every unary rule on, which is the end-to-end proof
# check for all four of those certificates over a model read from a file rather
# than over a propagator fixture. sample.jss is chosen so that each rule
# actually changes the search --- 164 recursions with none of them, 125 with
# edge-finding, 144 with not-first/not-last, 132 with the overload check and 125
# with set-based detectable precedences --- so a rule that stopped inferring
# would not quietly keep passing here.
add_test(NAME rcpsp_jss_disjunctive COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_jss_disjunctive
    $<TARGET_FILE:rcpsp> --jss ${CMAKE_CURRENT_SOURCE_DIR}/sample.jss --unary disjunctive
    --disjunctive-edge-finding --disjunctive-not-first-not-last --disjunctive-overload
    --disjunctive-detectable-precedences-set)

# The multi-mode reader, and the only lane anywhere that hands Cumulative
# variable lengths and heights rather than constants --- which is what #748 and
# #749 taught it to reason about, and what no single-mode instance can reach. An
# activity picks a mode, the mode fixes both its duration and its demands, and
# an element constraint ties them together.
#
# sample.mm is built so that both halves of that are load-bearing: the optimum
# is 10 against a critical path of 5, so the resources decide it rather than the
# chains, and raising the non-renewable budget on the file's last line from 15 to
# 22 drops the optimum to 6, so the budget is worth four of those ten units. An
# instance without that would let every activity take its shortest mode, and
# would be a plain RCPSP with extra steps.
add_test(NAME rcpsp_mm COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_mm
    $<TARGET_FILE:rcpsp> --mm ${CMAKE_CURRENT_SOURCE_DIR}/sample.mm)

# The same instance with the energetic accounting on, so this is the end-to-end
# proof check for #755's certificate over a *variable* length and height rather
# than over the constants every other lane gives it. 109 recursions become 107,
# so the rule is doing something here rather than merely not crashing.
add_test(NAME rcpsp_mm_energetic COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_mm_energetic
    $<TARGET_FILE:rcpsp> --mm ${CMAKE_CURRENT_SOURCE_DIR}/sample.mm --cumulative-energetic-edge-finding)

# The same instance with each (activity, mode) pair as its own optional task,
# present exactly when that mode is chosen, rather than one task whose duration
# and demands are element-linked to the mode: the other way of modelling modes,
# and the one that reaches Cumulative's presence handling from a file.
add_test(NAME rcpsp_mm_optional COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_mm_optional
    $<TARGET_FILE:rcpsp> --mm ${CMAKE_CURRENT_SOURCE_DIR}/sample.mm --modes optional)

# The flexible job-shop reader. sample.fjs is a small generated instance (four
# jobs, three machines, at most two eligible machines per operation), chosen so
# that the presence rules fire in both optional models: three firings of
# cumulative_presence under --modes optional, three of disjunctive_presence
# under --unary disjunctive, and the unary rules cut 1451 recursions to 400.
add_test(NAME rcpsp_fjs COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_fjs
    $<TARGET_FILE:rcpsp> --fjs ${CMAKE_CURRENT_SOURCE_DIR}/sample.fjs)
add_test(NAME rcpsp_fjs_optional COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_fjs_optional
    $<TARGET_FILE:rcpsp> --fjs ${CMAKE_CURRENT_SOURCE_DIR}/sample.fjs --modes optional)
add_test(NAME rcpsp_fjs_optional_disjunctive COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_fjs_optional_disjunctive
    $<TARGET_FILE:rcpsp> --fjs ${CMAKE_CURRENT_SOURCE_DIR}/sample.fjs --modes optional --unary disjunctive
    --disjunctive-edge-finding --disjunctive-not-first-not-last --disjunctive-overload
    --disjunctive-detectable-precedences-set)

# Instantaneous operations kept on their machines (--zero-durations keep): a
# strict Disjunctive forbids a zero-length task from sitting strictly inside
# another, and sample-zero.jss (a generated 4x3 job shop, a third of whose
# operations take no time) is where that leaf check does the work: 7
# zero_length_escape contradictions in 80 recursions.
add_test(NAME rcpsp_jss_zero_durations COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_jss_zero_durations
    $<TARGET_FILE:rcpsp> --jss ${CMAKE_CURRENT_SOURCE_DIR}/sample-zero.jss --unary disjunctive --zero-durations keep)

# The CumulativeStrengthening presolver from a file: every demand in
# sample-strengthening.dzn is even and the capacity is 7, so it derives a
# Cumulative of capacity 6 (donors_strengthened: 1).
add_test(NAME rcpsp_strengthening COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_strengthening
    $<TARGET_FILE:rcpsp> --dzn ${CMAKE_CURRENT_SOURCE_DIR}/sample-strengthening.dzn --cumulative-strengthening)

# A deadline one below the optimum, so this reaches UNSATISFIABLE rather than
# BOUNDS: the refutation has to rule out every mode selection as well as every
# schedule, which is the conclusion the mode variables and the budget row are
# jointly responsible for.
add_test(NAME rcpsp_mm_deadline COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_mm_deadline
    $<TARGET_FILE:rcpsp> --mm ${CMAKE_CURRENT_SOURCE_DIR}/sample.mm --deadline 9)

# The temporal network through the global propagator, and through the presolver
# that lifts it back out of the decomposition, on the same maximum-lag instance
# rcpsp_max_lags posts decomposed. All three reach makespan 14 in 61 recursions
# --- --branch is a static order, so the search is an invariant across variants
# --- and differ only in propagations, which is the point of the comparison.
add_test(NAME rcpsp_global COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_global
    $<TARGET_FILE:rcpsp> --size 12 --seed 3 --max-lag-density 0.3 --variant global)
add_test(NAME rcpsp_presolved COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_presolved
    $<TARGET_FILE:rcpsp> --size 12 --seed 3 --max-lag-density 0.3 --variant presolved)

# The negative cycle through the global propagator: refuted at the root, with a
# refutation that sums the cycle's edge rows rather than crawling bounds.
add_test(NAME rcpsp_global_infeasible COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_global_infeasible
    $<TARGET_FILE:rcpsp> --size 8 --seed 1 --infeasible --variant global)

# --machine=difference, which is what puts *conditional* edges into the network,
# in each of the three variants. All three must reach the same optimum as
# --machine=disjunctive and --machine=pairwise --- they say the same thing --- but
# unlike the unconditional network they do not search alike: the reified linears
# infer their condition and DifferenceConstraints does not (IncImp is deliberately
# absent), so global explores more nodes with fewer propagations. That divergence
# is the point of having all three.
add_test(NAME rcpsp_machine_difference COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_machine_difference
    $<TARGET_FILE:rcpsp> --size 10 --seed 5 --machine-fraction 0.7 --machine difference)
add_test(NAME rcpsp_machine_difference_global COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_machine_difference_global
    $<TARGET_FILE:rcpsp> --size 10 --seed 5 --machine-fraction 0.7 --machine difference --variant global)
add_test(NAME rcpsp_machine_difference_presolved COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_machine_difference_presolved
    $<TARGET_FILE:rcpsp> --size 10 --seed 5 --machine-fraction 0.7 --machine difference --variant presolved)

# The same conditional-edge instance with the root simplification stage off, so
# the fallback path keeps being proof-checked. With the stage on, 14 redundant
# edges go and 9 conditions are fixed before search; with it off the solver has
# to find all of that itself, and those are two different proofs of the same
# optimum.
add_test(NAME rcpsp_machine_difference_nosimplify COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_machine_difference_nosimplify
    $<TARGET_FILE:rcpsp> --size 10 --seed 5 --machine-fraction 0.7 --machine difference --variant global --simplify off)
add_test(NAME rcpsp_machine_difference_presolved_nosimplify COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash --basename rcpsp_machine_difference_presolved_nosimplify
    $<TARGET_FILE:rcpsp> --size 10 --seed 5 --machine-fraction 0.7 --machine difference --variant presolved --simplify off)
