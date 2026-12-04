cmake_minimum_required(VERSION 3.21)

set(CMAKE_CXX_STANDARD 23)
set(CMAKE_CXX_EXTENSIONS OFF)
set(CMAKE_POSITION_INDEPENDENT_CODE ON)

project(
        Glasgow-Constraint-Solver
        VERSION 0.0.1
        DESCRIPTION "An auditable constraint programming and optimisation solver"
        HOMEPAGE_URL "https://github.com/ciaranm/glasgow-constraint-solver"
        LANGUAGES CXX)

include(GNUInstallDirs)

# Build type configuration.
# Three types are supported: Release (default), Debug, and Sanitize.
# See CMakePresets.json and the README for usage.
if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
    set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
endif()
# Multi-config generators (e.g. Visual Studio) leave CMAKE_BUILD_TYPE unset and
# select the configuration at build time, so there is no cache entry to annotate.
if(CMAKE_BUILD_TYPE)
    set_property(CACHE CMAKE_BUILD_TYPE PROPERTY STRINGS Release Debug Sanitize)
endif()

# Per-type flags.  These are applied automatically by CMake for the active build type,
# on top of the always-on flags set below.  They are GCC/Clang syntax, so on MSVC we
# leave CMake's own sane per-config defaults (/O2 for Release, /Od /Zi for Debug) in
# place instead.  The Sanitize configuration is GCC/Clang-only.
#
# These are plain set() calls, deliberately, and the reason is worth spelling out
# because the obvious-looking alternative is silently broken (issue #597).
#
# CMake has two kinds of variable.  A *cache* variable is written into
# CMakeCache.txt, persists across configures, and is what -D on the command line
# sets.  A *normal* variable lives only for this configure run, and takes
# precedence over a cache entry of the same name for the rest of the run.
#
# `set(FOO "value" CACHE STRING "help")` means "put this in the cache **if it is
# not there already**" -- it is a defaulting operation, not an assignment, and it
# does nothing at all, without a word of warning, when the entry already exists.
# By the time this file runs, project() has already run the compiler-setup modules,
# and those create a CMAKE_CXX_FLAGS_<CONFIG> cache entry for every configuration:
# the standard ones get CMake's defaults (Release "-O3 -DNDEBUG", Debug "-g"), and
# since CMake 4.2 our custom Sanitize configuration gets an *empty* one.  So every
# cached set() below was a no-op.  For Release and Debug that went unnoticed, because
# CMake's defaults are close enough to what we wanted; for Sanitize it meant compiling
# with no flags whatsoever -- no -fsanitize=..., no sanitizers in the binaries, and a
# CI lane that had been reporting "sanitize clean" for months without ever running a
# sanitizer.
#
# A plain set() has no such conditional behaviour: it always assigns, and shadows
# whatever CMake put in the cache.  The trade-off is that -DCMAKE_CXX_FLAGS_DEBUG=...
# on the command line no longer reaches the compiler -- but it never did, so nothing
# is lost.  To add flags to a build, use CMAKE_CXX_FLAGS, which is applied to every
# configuration ahead of these and is unaffected; to change what a build type *means*,
# edit it here.  The guard further down, and sanitizers_enabled_test, exist so that
# if this ever silently stops working again the build says so instead of pretending.
#
# One consequence to know about when checking a build: CMakeCache.txt keeps CMake's
# own (for Sanitize, empty) entries, because nothing writes to the cache any more, so
# grepping the cache tells you nothing about the flags in use.  The build files are
# the truth -- `grep CXX_FLAGS build-sanitize/gcs/CMakeFiles/*.dir/flags.make`, or
# just run sanitizers_enabled_test, which asks the compiler itself.
if(NOT MSVC)
    # Release: full optimisation, no sanitizers.  -march=native is added later after the
    #   compiler capability check.  -DNDEBUG is here because gch::small_vector -- which
    #   backs IntervalSet, and so is on the hottest path in the solver -- asserts on
    #   erase(), pop_back() and friends.  Our own code has no runtime assert() at all, so
    #   this comment used to say NDEBUG bought nothing and was deliberately omitted; the
    #   omission never actually took effect (see above), and it would not have been free.
    set(CMAKE_CXX_FLAGS_RELEASE         "-O3 -DNDEBUG")
    # Debug: disable optimisation so the debugger can follow every step.
    set(CMAKE_CXX_FLAGS_DEBUG           "-O0")
    # Sanitize: light optimisation keeps stack traces readable; -O0 is too slow and hides
    #   inlining bugs.  ASan + UBSan together catch memory errors and undefined behaviour.
    set(CMAKE_CXX_FLAGS_SANITIZE           "-O1 -fsanitize=address,undefined -fno-omit-frame-pointer")
    set(CMAKE_EXE_LINKER_FLAGS_SANITIZE    "-fsanitize=address,undefined")
    set(CMAKE_SHARED_LINKER_FLAGS_SANITIZE "-fsanitize=address,undefined")

    # Sanitize also links small, because its tree has more than once outgrown a CI
    # runner's disk (see the debug information notes below, and GCS_SHARED_LIBRARY).
    # The sanitizers leave millions of relative relocations in each output, which
    # pack-relative-relocs stores as a compact DT_RELR bitmap instead of 24 bytes
    # apiece, and compressing the debug sections shrinks the -g1 DWARF. Both are
    # GNU ld / lld flags that Apple's linker rejects, hence the checks; the first
    # also needs glibc 2.36 or later to load the result, which every Linux lane has.
    include(CheckLinkerFlag)
    foreach(_gcs_flag -Wl,-z,pack-relative-relocs -Wl,--compress-debug-sections=zlib)
        string(MAKE_C_IDENTIFIER "LINKER_SUPPORTS${_gcs_flag}" _gcs_var)
        unset(${_gcs_var} CACHE)
        check_linker_flag(CXX ${_gcs_flag} ${_gcs_var})
        if(${_gcs_var})
            string(APPEND CMAKE_EXE_LINKER_FLAGS_SANITIZE " ${_gcs_flag}")
            string(APPEND CMAKE_SHARED_LINKER_FLAGS_SANITIZE " ${_gcs_flag}")
        endif()
    endforeach()
    unset(_gcs_flag)
    unset(_gcs_var)

    # A sanitizer build that quietly stops sanitizing is worse than not having one,
    # so fail the configure rather than hand back a build that only looks instrumented.
    # This catches the flags going missing however it happens: the shadowing above
    # breaking again, someone reintroducing a cached set(), or a future CMake changing
    # the rules once more.  sanitizers_enabled_test then checks the other end, that the
    # flags actually reached the compiler and are present in the binaries.
    if(CMAKE_BUILD_TYPE STREQUAL "Sanitize" AND NOT CMAKE_CXX_FLAGS_SANITIZE MATCHES "fsanitize")
        message(FATAL_ERROR
            "Sanitize build type selected but CMAKE_CXX_FLAGS_SANITIZE (\"${CMAKE_CXX_FLAGS_SANITIZE}\") "
            "carries no -fsanitize flag, so this build would contain no sanitizers. "
            "Fix the flag handling in CMakeLists.txt; see issue #597.")
    endif()
endif()

option(GCS_ENABLE_DOXYGEN "Add a doxygen target to generate the documentation" OFF)
option(GCS_ENABLE_XCSP "Support for the XCSP modelling language" ${PROJECT_IS_TOP_LEVEL})
option(GCS_ENABLE_MINIZINC "Support for the MiniZinc modelling language" ${PROJECT_IS_TOP_LEVEL})
# Off even at top level: unlike the other frontends it needs Python and pybind11.
# scikit-build (python/pyproject.toml) turns it on explicitly.
option(GCS_ENABLE_PYTHON "Build the Python bindings (requires Python and pybind11)" OFF)
# One switch for everything that is a program rather than the library: examples/,
# benchmarks/, verified_encodings/, scp/ and minicp_benchmarks/. Its job is to let
# someone consuming this as a CMake dependency build the library without also
# building sixty-odd binaries, and that argument does not distinguish between the
# kinds of program, so grouping them is deliberate rather than an oversight from
# when benchmarks/ was part of examples/.
#
# Previously named GCS_ENABLE_EXAMPLES, which stopped describing what it gates
# once benchmarks/ was split out. The old spelling still supplies the default, so
# an existing -DGCS_ENABLE_EXAMPLES=OFF does not silently start building
# everything again; an explicit -DGCS_ENABLE_EXECUTABLES still wins over it.
if(DEFINED GCS_ENABLE_EXAMPLES)
    message(DEPRECATION "GCS_ENABLE_EXAMPLES is deprecated, use GCS_ENABLE_EXECUTABLES instead")
    set(_gcs_enable_executables_default ${GCS_ENABLE_EXAMPLES})
else()
    set(_gcs_enable_executables_default ${PROJECT_IS_TOP_LEVEL})
endif()
option(GCS_ENABLE_EXECUTABLES "Build the example, benchmark and verified-encoding programs" ${_gcs_enable_executables_default})
unset(_gcs_enable_executables_default)
option(GCS_BUILD_TESTS "Build GCS tests" ${PROJECT_IS_TOP_LEVEL})
# The view-wrap proof-verification sweep: every wrap x every argument position,
# for each constraint that threads a ViewWrapConfig through its test. That is
# around 7200 extra tests, which is why it is opt-in -- not because they fail.
# Every constraint registered in the sweep verifies under every wrap.
# This gates only the per-wrap registrations: the one --view-position=mixed test
# per constraint is registered either way and is part of the ordinary suite, as
# are the --view-wrap / --view-position flags on each test binary. Turn this on
# when working on view proof logging. See dev_docs/view-proof-logging.md.
option(GCS_ENABLE_VIEW_WRAP_SWEEP "Register the full per-wrap view proof-verification sweep (~7200 extra tests; opt in when working on view proof logging)" OFF)

# The large-domain guard (issue #833). A development tripwire, not a user-facing
# safety net: it turns work proportional to a variable's domain width -- a
# per-value propagation loop, or an array sized by a domain's span -- into a
# LargeDomainGuardTripped exception, so that a wedged core or a bad_alloc deep in
# propagation becomes an attributable test failure instead. What protects a user
# is a constraint having somewhere cheap to fall back to, which is the rest of
# #833; this only helps us find the places that do not have one yet.
#
# OFF by default and never on in a release build. The checks are behind a macro
# that expands to nothing when this is off, so a default build does not even
# evaluate the sizes being checked.
#
# Turning it ON also registers the large-domain audit lane (see gcs/CMakeLists.txt),
# which is where the per-constraint expected-outcome table lives.
option(GCS_LARGE_DOMAIN_GUARD "Development tripwire: fail when work is proportional to a variable's domain width (issue #833)" OFF)

# Runtime caps for data-driven constraint tests. When enabled, each registered
# test gets generous per-solve solution/recursion caps in its environment so
# that the occasional pathological random instance (huge solution count or
# search tree, and hence huge proof) cannot dominate the suite runtime. A
# capped solve verifies a partial proof and checks soundness only. Turn the
# defaults OFF (e.g. on a CI lane) for full-enumeration completeness checking.
option(GCS_TEST_CAP_DEFAULTS "Apply default solution/recursion caps to constraint tests to bound pathological runtimes" ON)
# Defaults chosen empirically so the worst-case data-driven test (linear_ne)
# stays well under ~1 minute of wall time when the suite runs fully parallel on
# a 32-core machine; every other test is far below that. Raising them recovers
# more completeness checking at the cost of a longer tail.
set(GCS_TEST_MAX_SOLUTIONS "300" CACHE STRING "Default per-solve solution cap for data-driven constraint tests (when GCS_TEST_CAP_DEFAULTS)")
set(GCS_TEST_MAX_RECURSIONS "1500" CACHE STRING "Default per-solve search-node cap for data-driven constraint tests (when GCS_TEST_CAP_DEFAULTS)")

# Promote warnings to errors. Deliberately OFF by default: shipping -Werror in a
# library is a bad deal for the people building it, because every compiler that
# invents a new warning breaks their build for reasons that have nothing to do
# with them. It is turned on for exactly one CI lane (the ubuntu-26.04 default-GCC
# lane in .github/workflows/cmake.yml), which is enough to stop a new warning
# landing unnoticed -- there is otherwise no compiler -Werror anywhere, so a warning
# in new code is invisible to every lane and the build goes green with it in.
#
# Only the GCC lane, on purpose. GCC's baseline has been zero since #710, and MSVC
# is on /W3 with no equivalent. Clang's baseline is now three sites, all in one file
# and all -Wunused-lambda-capture -- 36 diagnostics, since each is reported once per
# template instantiation, and 36 is what a clang lane would actually print:
# element.cc captures array_has_nonconstants into three propagators that read it only
# in the branch an `if constexpr` discards for a constant array, so clang reports the
# capture unused in that instantiation and the capture is load-bearing in the other.
# Removing it breaks the variable-array build. Turning this option on for a clang lane
# therefore wants -Wno-unused-lambda-capture, which is a useful warning to give up
# tree-wide for three lines, so it has not been done. This option has no effect on
# MSVC.
#
# It applies to the fetched dependencies too, since it is a global option set before
# the FetchContent subdirectories are added. That is intentional -- it is what was
# tested, and it means a dependency bump that introduces a warning is caught rather
# than absorbed. (The xcsp3parser targets are the exception: they carry -w, which
# leaves no warning to promote.)
option(GCS_WERROR "Treat compiler warnings as errors (CI lane only; not for normal builds)" OFF)

# Native CPU tuning helps Release performance but is unsafe to redistribute:
# -march=native bakes in whatever instructions the build machine has (AVX-512, ...),
# with no runtime fallback, so a binary built on one machine SIGILLs on any older
# one. ON (the default) tunes for the build host, which is what a local or sdist
# source build wants; the wheel lanes pass -DGCS_NATIVE_ARCH=OFF so the published
# binaries stay portable across the manylinux / macOS x86-64 baseline.
option(GCS_NATIVE_ARCH "Tune the Release build for the build machine's CPU with -march=native; turn OFF for redistributable binaries such as wheels" ON)

# Build the solver as a shared library rather than a static one. The point is
# disk space, not deployment: every test, example and frontend links the whole
# solver, so a static build gives each of the tree's ~170 programs its own copy
# of the library's code and DWARF, and under ASan that is enough to fill a CI
# runner (see the Sanitize notes on debug information below). Linked against one
# shared copy, each program carries only its own translation unit.
#
# OFF by default, and on only in the sanitize preset. A Release build is what
# gets benchmarked, and in a shared library every call to an exported function,
# including the library's calls to itself, goes through the PLT instead of being
# linked direct, so its numbers would stop being the ones we mean. The default
# follows BUILD_SHARED_LIBS because that is what decided the library's type
# before this option existed.
#
# Not supported on Windows, where a DLL needs its exports declared and the tree
# declares none. Nor is it meant for the Python bindings: the wheel carries the
# extension module alone, so gcspy has to link the solver statically.
option(GCS_SHARED_LIBRARY "Build glasgow_constraint_solver as a shared library, to save disk in builds with many test programs (the sanitize preset turns it on)" ${BUILD_SHARED_LIBS})
if(GCS_SHARED_LIBRARY AND WIN32)
    message(FATAL_ERROR "GCS_SHARED_LIBRARY is not supported on Windows: the library declares no DLL exports.")
endif()
if(GCS_SHARED_LIBRARY AND GCS_ENABLE_PYTHON)
    message(FATAL_ERROR "GCS_SHARED_LIBRARY cannot be combined with GCS_ENABLE_PYTHON: the gcspy module is shipped without the library, so it must link it statically.")
endif()
# The build tree needs nothing, since CMake gives each program an absolute RPATH
# to the library there. An installed program (fzn-glasgow) needs to find it
# relative to itself, so that the install stays relocatable.
# As in minizinc/CMakeLists.txt, a relative path is only right when it does not
# depend on the prefix, so an absolute BINDIR or LIBDIR gets an absolute one.
if(GCS_SHARED_LIBRARY)
    if(IS_ABSOLUTE ${CMAKE_INSTALL_BINDIR} OR IS_ABSOLUTE ${CMAKE_INSTALL_LIBDIR})
        set(CMAKE_INSTALL_RPATH ${CMAKE_INSTALL_FULL_LIBDIR})
    else()
        file(RELATIVE_PATH _gcs_bin_to_lib ${CMAKE_INSTALL_PREFIX}/${CMAKE_INSTALL_BINDIR} ${CMAKE_INSTALL_PREFIX}/${CMAKE_INSTALL_LIBDIR})
        if(APPLE)
            set(CMAKE_INSTALL_RPATH "@loader_path/${_gcs_bin_to_lib}")
        else()
            set(CMAKE_INSTALL_RPATH "$ORIGIN/${_gcs_bin_to_lib}")
        endif()
        unset(_gcs_bin_to_lib)
    endif()
endif()

# Compiler flag checks always run so results are available for target-specific use.
include(CheckCXXCompilerFlag)
unset(COMPILER_SUPPORTS_MARCH_NATIVE CACHE)
CHECK_CXX_COMPILER_FLAG(-march=native COMPILER_SUPPORTS_MARCH_NATIVE)

unset(COMPILER_SUPPORTS_NO_RESTRICT CACHE)
CHECK_CXX_COMPILER_FLAG(-Wno-restrict COMPILER_SUPPORTS_NO_RESTRICT)

unset(COMPILER_SUPPORTS_NO_STRINGOP_OVERREAD CACHE)
CHECK_CXX_COMPILER_FLAG(-Wno-stringop-overread COMPILER_SUPPORTS_NO_STRINGOP_OVERREAD)

unset(COMPILER_SUPPORTS_NO_UNQUALIFIED_STD_CAST_CALL CACHE)
CHECK_CXX_COMPILER_FLAG(-Wno-unqualified-std-cast-call COMPILER_SUPPORTS_NO_UNQUALIFIED_STD_CAST_CALL)

# Global compile/link options only apply when building as the top-level project.
# When embedded as a subproject via FetchContent the parent controls these settings.
if(PROJECT_IS_TOP_LEVEL)
    if(MSVC)
        # MSVC / Visual Studio equivalents of the GCC/Clang flags below. The
        # -W/-Wall/-g/-pthread/-march flags are all GCC/Clang syntax that MSVC
        # either rejects or ignores with a D9002 warning, so it needs its own set.
        add_compile_options(/W3)               # baseline warnings (the GCC/Clang lane uses -Wall)
        add_compile_options(/EHsc)             # standard C++ exception model
        add_compile_options(/bigobj)           # heavily-templated TUs exceed the default section count
        add_compile_options(/utf-8)            # treat sources (and narrow literals) as UTF-8
        add_compile_options(/Zc:__cplusplus)   # report the real __cplusplus value, not 199711L
        add_compile_options(/Zc:preprocessor)  # standards-conformant preprocessor
        # We deliberately use getenv/std::system; silence the CRT "unsafe" deprecations.
        add_compile_definitions(_CRT_SECURE_NO_WARNINGS)

        # Emit debug info in Release too, mirroring the -g1 the GCC/Clang side keeps,
        # so std::stacktrace can resolve function names and source lines for the
        # GCS_VERBOSE_LOGGING proof annotation (Debug already gets /Zi by default).
        # /Z7 embeds CodeView in each .obj -- unlike /Zi it needs no shared compiler
        # PDB, so Ninja's parallel compiles can't collide on one (fatal error C1041).
        # The linker's /DEBUG then gathers it into a program PDB that DbgHelp reads at
        # runtime; the debug info lives in that PDB, not the .exe, so Release binaries
        # stay lean. /DEBUG disables /OPT:REF and /OPT:ICF, so re-enable them to keep
        # Release free of unreferenced/duplicate functions.
        add_compile_options($<$<CONFIG:Release>:/Z7>)
        add_link_options($<$<CONFIG:Release>:/DEBUG>)
        add_link_options($<$<CONFIG:Release>:/OPT:REF>)
        add_link_options($<$<CONFIG:Release>:/OPT:ICF>)
    else()
        add_compile_options(-W)
        add_compile_options(-Wall)

        if(GCS_WERROR)
            add_compile_options(-Werror) # see the GCS_WERROR option above: CI lane only
        endif()

        if(COMPILER_SUPPORTS_NO_RESTRICT)
            add_compile_options(-Wno-restrict) # https://gcc.gnu.org/bugzilla/show_bug.cgi?id=104336
        endif()
        if(COMPILER_SUPPORTS_NO_STRINGOP_OVERREAD)
            add_compile_options(-Wno-stringop-overread) # https://gcc.gnu.org/bugzilla/show_bug.cgi?id=104336
        endif()
        if(COMPILER_SUPPORTS_NO_UNQUALIFIED_STD_CAST_CALL)
            add_compile_options(-Wno-unqualified-std-cast-call)
        endif()

        # Debug information, scaled to each configuration's purpose rather than
        # emitting the very heavy -g3 everywhere (which alone inflated
        # libglasgow_constraint_solver.a to ~340 MB, ~91% of it DWARF).
        #
        #   Release  -> -g1: function names + line-number tables only, no local
        #               variables (-g2) or macros (-g3). This is the level GCC
        #               documents as "enough for making backtraces", which is all
        #               ProofLogger::log_stacktrace (the GCS_VERBOSE_LOGGING proof
        #               annotation) needs: it filters frames on source_file() and
        #               prints name + file:line. Keeping it in Release means crash
        #               reports and verbose proofs stay useful in optimised builds.
        #   Debug    -> -g3: full information, including macros, for interactive
        #               debugging. This is the configuration to build when you are
        #               going to attach a debugger; `cmake --preset debug` is not
        #               used by any CI lane, so its size costs nobody anything.
        #   Sanitize -> -g1 as well, which is a deliberate trade rather than an
        #               oversight. Every test binary statically links the whole
        #               solver, so each carries its own copy of the same DWARF, and
        #               under -g3 the tree's 173 programs came to 84.6 GiB of a
        #               93 GiB build tree -- around half of that being debug info,
        #               going by among_test, one of the larger ones, at 434 MiB of
        #               DWARF in an 819 MiB binary. That is more than a GitHub
        #               runner has: the build fitted, and then the Sanitize lane
        #               died mid-test with "No space left on device" when the tests
        #               went to write their proof files (run 31973615777, 16 Aug
        #               2026). At -g1 the same programs come to 52.1 GiB and the
        #               tree to 56 GiB. An ASan/UBSan report still symbolises to
        #               function + file:line there, which is all a CI log is ever
        #               read for; what is given up is macros and local-variable
        #               DWARF, and those want a debugger, i.e. the Debug
        #               configuration above. The sanitize preset now also
        #               builds the solver as a shared library (see
        #               GCS_SHARED_LIBRARY) and links it with packed
        #               relocations and compressed DWARF, which together take
        #               the tree from 91 GiB to 5.6 GiB, so the figures above
        #               are for a static build.
        #
        # Anything other than Debug (Release, Sanitize, or an unset build type)
        # gets -g1 so it always carries at least backtrace-quality debug info.
        # stacktrace_logging_test guards the Release end of this: it fails if a
        # build ever drops the debug info the verbose proof logging relies on.
        add_compile_options(-gdwarf-3)
        add_compile_options($<IF:$<CONFIG:Debug>,-g3,-g1>)
        add_compile_options(-pthread)
        add_link_options(-pthread)

        # Native CPU tuning is worthwhile for release performance but unhelpful for
        # debugging, and unsafe to redistribute -- see the GCS_NATIVE_ARCH option above.
        if(GCS_NATIVE_ARCH AND COMPILER_SUPPORTS_MARCH_NATIVE)
            add_compile_options($<$<CONFIG:Release>:-march=native>)
        endif()
    endif()

    set(CMAKE_RUNTIME_OUTPUT_DIRECTORY ${CMAKE_BINARY_DIR})
endif()

if(GCS_BUILD_TESTS)
    enable_testing()
    # The test wrappers (run_test_only.bash / run_test_and_verify.bash) are bash
    # scripts invoked via add_test. On Windows ctest cannot execute a .bash file
    # through its shebang, so find bash (Git Bash on the GitHub runners) and
    # invoke it explicitly. On other platforms the shebang works and GCS_BASH
    # stays empty -- an empty leading COMMAND element expands to no argument, so
    # those registrations are unchanged. Prepend ${GCS_BASH} to every bash-wrapped
    # add_test COMMAND.
    if(WIN32)
        find_program(GCS_BASH bash REQUIRED)
    else()
        set(GCS_BASH "")
    endif()
    # The reasons a mutation lane can expect veripb to give for rejecting its
    # proof: pass one to run_test_and_expect_verify_failure.bash as --expect.
    # Each is a substring of veripb's "Caused by:" text, short enough to survive
    # rewording of the rest of the message.
    # Add a new one here, rather than spelling a message out at a call site.
    set(GCS_VERIPB_REJECTS_RUP "not implied by reverse unit propagation")
    set(GCS_VERIPB_REJECTS_PBC "is not contradicting, as specified by the hint")
    set(GCS_VERIPB_REJECTS_HINT "not syntactically implied by the constraint at the hint")
    # A `cases` line one of whose leaves does not follow by propagation. The
    # `cases` rule needs a VeriPB built from main (see dev_docs/veripb-facts.md).
    set(GCS_VERIPB_REJECTS_CASES "for a leaf of the 'cases' case analysis is not autoprovable")
    # A test binary that checks a rejection itself, rather than through the
    # harness, names the same reasons: this gives its target each of them as a
    # compile definition of the same name, for veripb_verdict_differs() in
    # gcs/constraints/innards/constraints_test_utils.hh. An unset variable
    # expands to "", which every output contains, so a renamed or misspelt
    # reason is refused here rather than passed on to match anything.
    set(GCS_VERIPB_REJECTION_REASONS GCS_VERIPB_REJECTS_RUP GCS_VERIPB_REJECTS_PBC GCS_VERIPB_REJECTS_HINT GCS_VERIPB_REJECTS_CASES)
    function(gcs_expect_veripb_rejections target)
        foreach(reason IN LISTS GCS_VERIPB_REJECTION_REASONS)
            if("${${reason}}" STREQUAL "")
                message(FATAL_ERROR "${reason} is empty or unset, so a check for it would match any veripb output")
            endif()
            target_compile_definitions(${target} PRIVATE "${reason}=\"${${reason}}\"")
        endforeach()
    endfunction()
endif()

# FetchContent dependencies declared before the subdirectories that consume them.
include(FetchContent)
set(FETCHCONTENT_QUIET FALSE)

if(GCS_BUILD_TESTS)
    FetchContent_Declare(
            Catch2
            GIT_REPOSITORY https://github.com/catchorg/Catch2.git
            GIT_TAG b670de4fe12ac7c5e858b7de3a14fb4bd18c760e # v3.4.10
    )
    FetchContent_MakeAvailable(Catch2)
endif()

if(GCS_ENABLE_EXECUTABLES OR GCS_ENABLE_MINIZINC)
    FetchContent_Declare(
            cxxopts
            GIT_REPOSITORY https://github.com/jarro2783/cxxopts.git
            GIT_TAG 44380e5a44706ab7347f400698c703eb2a196202 # v3.3.1
    )
    FetchContent_MakeAvailable(cxxopts)
endif()

set(JSON_BuildTests OFF CACHE INTERNAL "")
FetchContent_Declare(
        json
        GIT_REPOSITORY https://github.com/nlohmann/json.git
        GIT_TAG 9cca280a4d0ccf0c08f47a99aa71d1b0e52f8d03 # v3.11.3
)
FetchContent_MakeAvailable(json)
FetchContent_GetProperties(json)  # sets json_SOURCE_DIR in this scope (inherited by subdirs)

set(GCH_SMALL_VECTOR_ENABLE_TESTS OFF CACHE INTERNAL "")
set(GCH_SMALL_VECTOR_ENABLE_BENCHMARKS OFF CACHE INTERNAL "")
FetchContent_Declare(
        gch_small_vector
        GIT_REPOSITORY https://github.com/gharveymn/small_vector.git
        GIT_TAG 66998cd7d6621e83ad193e03ac119e62dad9b2d5 # not a release, but has C++23 fixes we need
)
FetchContent_MakeAvailable(gch_small_vector)

add_library(gcs_fmt INTERFACE)

try_compile(GCS_COMPILER_HAS_FORMAT ${CMAKE_CURRENT_BINARY_DIR}/cmake_compile_tests ${CMAKE_CURRENT_SOURCE_DIR}/cmake_compile_tests/has_format.cc)
if(GCS_COMPILER_HAS_FORMAT)
    message("Using compiler's own <format> and <print> implementation")
    set(GCS_NEEDS_FMT FALSE)
else()
    message("Using libfmt instead of <format> and <print>")
    set(GCS_NEEDS_FMT TRUE)
    FetchContent_Declare(
            fmt
            GIT_REPOSITORY https://github.com/fmtlib/fmt.git
            GIT_TAG 40626af88bd7df9a5fb80be7b25ac85b122d6c21 # v11.2.0
    )
    FetchContent_MakeAvailable(fmt)
    target_link_libraries(gcs_fmt INTERFACE fmt::fmt)
endif()

# <generator> needs no CMake support: util/generator.hh picks the standard
# library's where __cpp_lib_generator says there is one and the vendored shim in
# util/p2168_generator.hpp where there is not. This used to be a try_compile plus
# an ExternalProject fetching a third-party polyfill at configure time; see
# dev_docs/building.md, "The vendored <generator> shim", for why it is not any
# more.

try_compile(GCS_COMPILER_HAS_STACKTRACE ${CMAKE_CURRENT_BINARY_DIR}/cmake_compile_tests ${CMAKE_CURRENT_SOURCE_DIR}/cmake_compile_tests/has_stacktrace.cc)
if(GCS_COMPILER_HAS_STACKTRACE)
    message("Using compiler's own <stacktrace> implementation")
else()
    message("No <stacktrace> implementation available")
endif()

add_subdirectory(gcs)

# Install rules for library consumers (ExternalProject / find_package).
include(CMakePackageConfigHelpers)

set(_gcs_install_targets glasgow_constraint_solver gcs_fmt)

install(TARGETS ${_gcs_install_targets}
        EXPORT GlasgowConstraintSolverTargets
        ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
        LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR}
        RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})

install(EXPORT GlasgowConstraintSolverTargets
        FILE GlasgowConstraintSolverTargets.cmake
        NAMESPACE GlasgowConstraintSolver::
        DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/GlasgowConstraintSolver)

install(DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}/gcs/
        DESTINATION ${CMAKE_INSTALL_INCLUDEDIR}/gcs
        FILES_MATCHING PATTERN "*.hh"
        # Test-harness headers, not part of the installed API.
        REGEX "constraints_test_utils\\.hh$" EXCLUDE
        REGEX "cake_probe\\.hh$" EXCLUDE)

# *.hpp and *.LICENSE as well as *.hh: the vendored <generator> shim keeps the
# third-party extension it came with, to signal that it is not ours, and the
# Boost licence it is under has to travel with it.
install(DIRECTORY ${CMAKE_CURRENT_SOURCE_DIR}/util/
        DESTINATION ${CMAKE_INSTALL_INCLUDEDIR}/util
        FILES_MATCHING PATTERN "*.hh" PATTERN "*.hpp" PATTERN "*.LICENSE")

configure_package_config_file(
        ${CMAKE_CURRENT_SOURCE_DIR}/cmake/GlasgowConstraintSolverConfig.cmake.in
        ${CMAKE_CURRENT_BINARY_DIR}/GlasgowConstraintSolverConfig.cmake
        INSTALL_DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/GlasgowConstraintSolver)

write_basic_package_version_file(
        ${CMAKE_CURRENT_BINARY_DIR}/GlasgowConstraintSolverConfigVersion.cmake
        VERSION ${PROJECT_VERSION}
        COMPATIBILITY AnyNewerVersion)

install(FILES
        ${CMAKE_CURRENT_BINARY_DIR}/GlasgowConstraintSolverConfig.cmake
        ${CMAKE_CURRENT_BINARY_DIR}/GlasgowConstraintSolverConfigVersion.cmake
        DESTINATION ${CMAKE_INSTALL_LIBDIR}/cmake/GlasgowConstraintSolver)

# We are dual licensed under Apache-2.0 or MIT, and section 4(a) of the former
# asks that redistributions carry a copy of it, so install both texts.
install(FILES
        ${CMAKE_CURRENT_SOURCE_DIR}/COPYRIGHT
        ${CMAKE_CURRENT_SOURCE_DIR}/LICENCE-APACHE
        ${CMAKE_CURRENT_SOURCE_DIR}/LICENCE-MIT
        DESTINATION ${CMAKE_INSTALL_DOCDIR})

if(GCS_ENABLE_EXECUTABLES)
    add_subdirectory(examples)
    add_subdirectory(benchmarks)
    add_subdirectory(verified_encodings)
    add_subdirectory(scp)
    add_subdirectory(minicp_benchmarks)

    # run_test_and_verify.bash reads a written .scp back with glasgow_scp_solver
    # --parse-only, so an example that posts a constraint gcs::read_scp cannot
    # rebuild fails there rather than much later in the chain harness. The path
    # goes in a generated file beside the binaries rather than an ENVIRONMENT
    # property on each test: the script already knows the build directory (it is
    # the directory of the program it was handed), so this needs no change to
    # any of the ~200 add_test registrations.
    file(GENERATE OUTPUT ${CMAKE_BINARY_DIR}/scp_solver_path
        CONTENT "$<TARGET_FILE:glasgow_scp_solver>")
endif()

if(GCS_ENABLE_DOXYGEN)
    find_package(Doxygen)
    if(DOXYGEN_FOUND)
        set(DOXYGEN_IN ${CMAKE_CURRENT_SOURCE_DIR}/Doxyfile.in)
        set(DOXYGEN_OUT ${CMAKE_CURRENT_BINARY_DIR}/Doxyfile)
        configure_file(${DOXYGEN_IN} ${DOXYGEN_OUT} @ONLY)
        add_custom_target(docs
                COMMAND ${DOXYGEN_EXECUTABLE} ${DOXYGEN_OUT}
                WORKING_DIRECTORY ${CMAKE_CURRENT_BINARY_DIR}
                VERBATIM)
    else()
        message("Could not find Doxygen to generate documentation")
    endif()
endif()

if(GCS_ENABLE_XCSP)
    add_subdirectory(xcsp)
endif()

if(GCS_ENABLE_MINIZINC)
    add_subdirectory(minizinc)
endif()

if(GCS_ENABLE_PYTHON)
    add_subdirectory(python)
endif()
