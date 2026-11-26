# Test 1
add_executable(test_set_vars_to_start
  01_test_set_vars_to_start.c
)
target_link_libraries(test_set_vars_to_start PRIVATE SimulationRuntimeC)
add_test(NAME test_set_vars_to_start COMMAND test_set_vars_to_start)

# Test 2
add_executable(test_set_vars_to_start_int_bool_string
  02_test_set_vars_to_start_int_bool_string.c
)
target_link_libraries(test_set_vars_to_start_int_bool_string PRIVATE SimulationRuntimeC)
add_test(NAME test_set_vars_to_start_int_bool_string COMMAND test_set_vars_to_start_int_bool_string)

add_executable(test_print_sparse_structure 03_test_print_sparse_structure.c)
target_link_libraries(test_print_sparse_structure PRIVATE SimulationRuntimeC)
add_test(NAME test_print_sparse_structure COMMAND ${CMAKE_COMMAND}
  -DTEST_EXECUTABLE=$<TARGET_FILE:test_print_sparse_structure>
  -P ${CMAKE_CURRENT_SOURCE_DIR}/check_sparse_structure.cmake)

add_custom_target(ctestsuite-simulation-solver-model_help DEPENDS
  test_set_vars_to_start
  test_set_vars_to_start_int_bool_string
  test_print_sparse_structure
)
