add_executable(squares squares.cc)
target_link_libraries(squares PRIVATE glasgow_constraint_solver)

target_link_libraries(squares PRIVATE cxxopts)

# The default instance is unsatisfiable by one unit, so both lanes are quick and
# both write a refutation to check. The --relaxation lane is the one that
# exercises the derived capacity row; without it the same refutation is found by
# searching, over the pairwise rule alone.
add_test(NAME squares COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash
    --basename squares_pairwise $<TARGET_FILE:squares>)
add_test(NAME squares_relaxation COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash
    --basename squares_relaxation $<TARGET_FILE:squares> --relaxation)
# Cumulative's own propagator over each axis's projection (#973), every rule on.
# The same refutation again, through rows and flags the projection supplies.
add_test(NAME squares_projection COMMAND ${GCS_BASH} ${CMAKE_SOURCE_DIR}/run_test_and_verify.bash
    --basename squares_projection $<TARGET_FILE:squares> --projection all)

# Disjunctive2D's per-rule firing counters, as a pair, for the same reason as
# rcpsp's: a rule that is off must report four zeroes and the same rule switched
# on must report that it acted, which is what says each counter is wired to the
# rule it is named after. No exact figures, because they differ between
# toolchains; see dev_docs/rule-counters.md.
add_test(NAME squares_rule_counters_off COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:squares>)
set_tests_properties(squares_rule_counters_off PROPERTIES PASS_REGULAR_EXPRESSION
    "disjunctive_2d_relaxation_overflow: calls=0 firings=0 already_true=0 contradictions=0")

add_test(NAME squares_rule_counters_on COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:squares> --relaxation)
set_tests_properties(squares_rule_counters_on PROPERTIES PASS_REGULAR_EXPRESSION
    "disjunctive_2d_relaxation_overflow: calls=[1-9][0-9]* firings=0 already_true=0 contradictions=[1-9][0-9]*")

add_test(NAME squares_rule_counters_pairwise COMMAND ${CMAKE_COMMAND} -E env GCS_SCHEDULING_RULE_STATS=1
    $<TARGET_FILE:squares>)
set_tests_properties(squares_rule_counters_pairwise PROPERTIES PASS_REGULAR_EXPRESSION
    "disjunctive_2d_pair_push_lb: calls=[1-9][0-9]* firings=[1-9][0-9]* already_true=[0-9]+ contradictions=0")
