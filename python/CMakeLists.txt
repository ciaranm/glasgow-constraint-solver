if (GCS_COMPILER_HAS_GENERATOR)
else (GCS_COMPILER_HAS_GENERATOR)
    include_directories(${CMAKE_SOURCE_DIR}/generator/src/generator/include)
endif (GCS_COMPILER_HAS_GENERATOR)

set(CMAKE_RUNTIME_OUTPUT_DIRECTORY ${CMAKE_BINARY_DIR})

include(FetchContent)
FetchContent_Declare(
        pybind11
        GIT_REPOSITORY https://github.com/pybind/pybind11
        GIT_TAG v2.13.1
)
FetchContent_MakeAvailable(pybind11)

pybind11_add_module(gcspy gcspy.cc)
target_link_libraries(gcspy PUBLIC glasgow_constraint_solver)

target_link_libraries(gcspy PRIVATE gcs_fmt)

install(TARGETS gcspy DESTINATION .)

if(GCS_BUILD_TESTS)
    # Run the tests with the interpreter that pybind11 built the module for. Which
    # variable names it depends on how pybind11 went looking for Python: the first
    # is from its classic search, the second from CMake's FindPython.
    if(PYTHON_EXECUTABLE)
        set(gcspy_test_python "${PYTHON_EXECUTABLE}")
    else()
        set(gcspy_test_python "${PYBIND11_PYTHON_EXECUTABLE_LAST}")
    endif()

    add_test(NAME python_bindings COMMAND "${gcspy_test_python}" "${CMAKE_CURRENT_SOURCE_DIR}/python_test.py")
    set_tests_properties(python_bindings PROPERTIES ENVIRONMENT "PYTHONPATH=$<TARGET_FILE_DIR:gcspy>")
endif()
