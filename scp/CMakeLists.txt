# glasgow_scp_solver: a standalone client that solves a problem given as a
# `.scp` (s-expression CP) file (workflow 3). Reads the model with read_scp from
# the core library; the .scp is the input rather than a --prove by-product.
add_executable(glasgow_scp_solver glasgow_scp_solver.cc)
target_link_libraries(glasgow_scp_solver PRIVATE glasgow_constraint_solver)
target_link_libraries(glasgow_scp_solver PRIVATE cxxopts)
target_link_libraries(glasgow_scp_solver PRIVATE gcs_fmt)

# Arithmetic over in-range values that does not fit in an Integer, during
# search: B*X + B*Y + B*Z = 0 with every variable over the whole bounded range.
# An arithmetic constraint may refuse that with IntegerOverflow
# (dev_docs/integer-ranges.md), and the solver must report it rather than abort,
# which it used to. An uncaught exception's message could otherwise match.
add_test(NAME glasgow_scp_solver_range_sum_overflow
    COMMAND $<TARGET_FILE:glasgow_scp_solver> --all ${CMAKE_CURRENT_SOURCE_DIR}/tests/range_sum_overflow.scp)
set_tests_properties(glasgow_scp_solver_range_sum_overflow PROPERTIES
    PASS_REGULAR_EXPRESSION "Error: [^\n]*Integer overflow"
    FAIL_REGULAR_EXPRESSION "terminate called")

# --difference-logic turns the presolver on, and --stats says what it did: all
# three of this case's constraints are lifted, two of them comparisons (#1374).
# The scp_chain_difference_presolved_* tests check its proofs.
add_test(NAME glasgow_scp_solver_difference_logic
    COMMAND $<TARGET_FILE:glasgow_scp_solver> --all --stats --difference-logic
        ${CMAKE_SOURCE_DIR}/verified_encodings/scp_cases/difference_presolved_sat.scp)
set_tests_properties(glasgow_scp_solver_difference_logic PROPERTIES
    PASS_REGULAR_EXPRESSION "solutions: 22\n.*difference_logic: 3 edges lifted over 3 nodes, 2 from comparisons.*difference_logic_simplify: removed 0")
add_test(NAME glasgow_scp_solver_difference_logic_no_simplify
    COMMAND $<TARGET_FILE:glasgow_scp_solver> --all --stats --difference-logic --difference-logic-simplify off
        ${CMAKE_SOURCE_DIR}/verified_encodings/scp_cases/difference_presolved_sat.scp)
set_tests_properties(glasgow_scp_solver_difference_logic_no_simplify PROPERTIES
    PASS_REGULAR_EXPRESSION "difference_logic: 3 edges lifted.*difference_logic_simplify: did not run")
