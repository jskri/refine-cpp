find_package(Catch2 REQUIRED)
find_package(rapidcheck REQUIRED)

include(Catch)

add_executable(sllist_tests
  test_sllist.cpp
)
target_link_libraries(sllist_tests PRIVATE refine Catch2::Catch2WithMain)
catch_discover_tests(sllist_tests)

# Tests of sl::list against models/sllist/main.tla: property tests (RapidCheck),
# oracle tests (executable spec + std::forward_list) and TLC trace replay.
add_executable(sllist_spec_tests
  test_sllist_props.cpp
  test_sllist_oracle.cpp
  test_sllist_tlc_traces.cpp
)
target_link_libraries(sllist_spec_tests PRIVATE refine Catch2::Catch2WithMain rapidcheck::rapidcheck)
target_compile_definitions(sllist_spec_tests PRIVATE
  SLLIST_TLC_TRACES="${CMAKE_CURRENT_SOURCE_DIR}/data/tlc_traces.txt")
# Catch2 and RapidCheck come prebuilt from Conan without ASan. Mixing
# instrumented and uninstrumented std::vector code gives false container-overflow
# reports (see the AddressSanitizerContainerOverflow page of the google/sanitizers
# wiki). sl::list uses no std container, so nothing relevant is lost.
catch_discover_tests(sllist_spec_tests
  PROPERTIES ENVIRONMENT "ASAN_OPTIONS=detect_container_overflow=0")

# Fuzz tests. If the compiler can link libFuzzer (-fsanitize=fuzzer), sllist_fuzz
# is a libFuzzer binary (coverage-guided); otherwise it is linked with a
# standalone random driver (fuzz/fuzz_main.cpp). Both accept files to replay.
# Sanitizers are enabled in both cases.
option(REFINE_FUZZ "Build the sl::list fuzzer" OFF)
if(REFINE_FUZZ)
  set(fuzz_sanitizers -fsanitize=address,undefined -fno-sanitize-recover=undefined -fno-omit-frame-pointer)

  # Prebuilt libFuzzer runtimes (e.g. Debian/Ubuntu llvm packages) are compiled
  # against libstdc++. With -stdlib=libc++, libstdc++ must be linked as well for
  # libFuzzer's internals (symbols don't clash: std::__1 vs std::__cxx11), which
  # requires a libstdc++ the compiler can find. Check that a libFuzzer binary
  # actually links before using it.
  set(libfuzzer_libs "")
  if(CMAKE_CXX_FLAGS MATCHES "-stdlib=libc\\+\\+")
    set(libfuzzer_libs "-Wl,--push-state,--no-as-needed" stdc++ "-Wl,--pop-state")
  endif()
  set(REFINE_LIBFUZZER OFF)
  if(CMAKE_CXX_COMPILER_ID MATCHES "Clang")
    include(CheckCXXSourceCompiles)
    set(CMAKE_REQUIRED_FLAGS "-fsanitize=fuzzer")
    set(CMAKE_REQUIRED_LINK_OPTIONS -fsanitize=fuzzer)
    set(CMAKE_REQUIRED_LIBRARIES ${libfuzzer_libs})
    check_cxx_source_compiles([[
      #include <cstddef>
      #include <cstdint>
      extern "C" int LLVMFuzzerTestOneInput(std::uint8_t const*, std::size_t) {return 0;}
    ]] REFINE_HAVE_LIBFUZZER)
    unset(CMAKE_REQUIRED_FLAGS)
    unset(CMAKE_REQUIRED_LINK_OPTIONS)
    unset(CMAKE_REQUIRED_LIBRARIES)
    if(REFINE_HAVE_LIBFUZZER)
      set(REFINE_LIBFUZZER ON)
    else()
      message(WARNING "sllist_fuzz: libFuzzer cannot be linked with this toolchain "
        "(the prebuilt runtime needs libstdc++); using the standalone random driver "
        "instead (no coverage guidance). See CMakeFiles/CMakeConfigureLog.yaml.")
    endif()
  endif()

  if(REFINE_LIBFUZZER)
    add_executable(sllist_fuzz fuzz/sllist_fuzz.cpp)
    list(APPEND fuzz_sanitizers -fsanitize=fuzzer)
    target_link_libraries(sllist_fuzz PRIVATE ${libfuzzer_libs})
    add_test(NAME sllist_fuzz_smoke COMMAND sllist_fuzz -runs=2000 -seed=1)
  else()
    add_executable(sllist_fuzz fuzz/sllist_fuzz.cpp fuzz/fuzz_main.cpp)
    add_test(NAME sllist_fuzz_smoke COMMAND sllist_fuzz --runs 2000 --seed 1)
  endif()
  target_include_directories(sllist_fuzz PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
  target_link_libraries(sllist_fuzz PRIVATE refine)
  target_compile_options(sllist_fuzz PRIVATE -g -O1 -UNDEBUG ${fuzz_sanitizers})
  target_link_options(sllist_fuzz PRIVATE ${fuzz_sanitizers})
endif()


# Function objects (functional.hpp)

add_executable(functional_tests
  test_functional.cpp
)

target_link_libraries(functional_tests PRIVATE refine Catch2::Catch2WithMain)
catch_discover_tests(functional_tests)


# Insertion sort

add_executable(insertion_sort_tests
  test_insertion_sort.cpp
)

target_link_libraries(insertion_sort_tests PRIVATE refine Catch2::Catch2WithMain)
catch_discover_tests(insertion_sort_tests)


# Selection sort

add_executable(selection_sort_tests
  test_selection_sort.cpp
)

target_link_libraries(selection_sort_tests PRIVATE refine Catch2::Catch2WithMain)
catch_discover_tests(selection_sort_tests)


# Shell sort

add_executable(shell_sort_tests
  test_shell_sort.cpp
)

target_link_libraries(shell_sort_tests PRIVATE refine Catch2::Catch2WithMain)
catch_discover_tests(shell_sort_tests)


# Merge sort

add_executable(merge_sort_tests
  test_merge_sort.cpp
)

target_link_libraries(merge_sort_tests PRIVATE refine Catch2::Catch2WithMain)
catch_discover_tests(merge_sort_tests)


# GPU merge sort (refine::gpu, built when OpenCL is found). Skipped at run time
# when there is no OpenCL platform or device.

if(TARGET refine_gpu)
  add_executable(gpu_sort_tests
    test_gpu_sort.cpp
  )

  target_link_libraries(gpu_sort_tests PRIVATE refine::gpu Catch2::Catch2WithMain)
  # Catch2 exits with 4 when all the tests run were skipped (no OpenCL device):
  # report "skipped" rather than "failed".
  catch_discover_tests(gpu_sort_tests PROPERTIES SKIP_RETURN_CODE 4)
endif()
