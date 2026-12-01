cmake_minimum_required(VERSION 3.23)
project(refine VERSION 0.1.0 LANGUAGES CXX)

# INTERFACE: header-only library.
add_library(refine INTERFACE)
# Consumers use refine::refine (a typo in a name with :: is a configure-time
# error instead of a confusing -l linker error). Same name in the build tree
# (add_subdirectory/FetchContent) and after install (find_package).
add_library(refine::refine ALIAS refine)
target_compile_features(refine INTERFACE cxx_std_23)

# Consumers use `#include <refine/sllist.hpp>`. Installation puts the files in
# `<prefix>/include/refine/sllist.hpp`, etc.
target_sources(refine INTERFACE FILE_SET HEADERS BASE_DIRS include
  FILES
  include/refine/algorithm.hpp
  include/refine/concept.hpp
  include/refine/functional.hpp
  include/refine/insertion_sort.hpp
  include/refine/merge_sort.hpp
  include/refine/selection_sort.hpp
  include/refine/shell_sort.hpp
  include/refine/utility.hpp
  include/refine/sllist.hpp
)

# ---- GPU sorts (OpenCL) -----------------------------------------------------

# refine::gpu is a compiled library (src/gpu_sort.cpp) linking OpenCL. The
# header-only refine::refine doesn't depend on it.
# AUTO: build it if OpenCL (headers + ICD loader) is found. ON: OpenCL is
# required. OFF: don't build it.
set(REFINE_WITH_OPENCL AUTO CACHE STRING "Build refine::gpu (AUTO, ON or OFF)")
set_property(CACHE REFINE_WITH_OPENCL PROPERTY STRINGS AUTO ON OFF)
set(REFINE_HAS_GPU OFF)
if(REFINE_WITH_OPENCL STREQUAL "ON")
  find_package(OpenCL REQUIRED)
  set(REFINE_HAS_GPU ON)
elseif(REFINE_WITH_OPENCL STREQUAL "AUTO")
  find_package(OpenCL)
  if(OpenCL_FOUND)
    set(REFINE_HAS_GPU ON)
  else()
    message(STATUS "OpenCL not found: refine::gpu disabled")
  endif()
elseif(NOT REFINE_WITH_OPENCL STREQUAL "OFF")
  message(FATAL_ERROR "REFINE_WITH_OPENCL must be AUTO, ON or OFF (got '${REFINE_WITH_OPENCL}')")
endif()

if(REFINE_HAS_GPU)
  # Static or shared depending on BUILD_SHARED_LIBS.
  add_library(refine_gpu src/gpu_sort.cpp)
  add_library(refine::gpu ALIAS refine_gpu)
  set_target_properties(refine_gpu PROPERTIES
    EXPORT_NAME gpu                    # refine::gpu after install too
    POSITION_INDEPENDENT_CODE ON)      # a static refine_gpu can go into a shared library
  target_sources(refine_gpu PUBLIC FILE_SET HEADERS BASE_DIRS include
    FILES include/refine/gpu_sort.hpp)

  # The kernel source is embedded in the library as a string (rf::gpu::kernel_source):
  # no .cl file to find at run time. Reconfigure when gpu_sort.cl changes.
  file(READ ${CMAKE_CURRENT_SOURCE_DIR}/src/gpu_sort.cl GPU_SORT_CL)
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS ${CMAKE_CURRENT_SOURCE_DIR}/src/gpu_sort.cl)
  configure_file(src/gpu_sort_cl.hpp.in ${CMAKE_CURRENT_BINARY_DIR}/generated/gpu_sort_cl.hpp @ONLY)
  target_include_directories(refine_gpu PRIVATE ${CMAKE_CURRENT_BINARY_DIR}/generated)

  # OpenCL is an implementation detail (the public header doesn't include CL/cl.h).
  # A static refine_gpu still exports $<LINK_ONLY:OpenCL::OpenCL>, hence the
  # find_dependency(OpenCL) in refineConfig.cmake.
  target_link_libraries(refine_gpu PUBLIC refine PRIVATE OpenCL::OpenCL)
endif()

if(PROJECT_IS_TOP_LEVEL)
  # Avoid forcing consumers to build tests (CTest turns BUILD_TESTING on).
  include(CTest)
endif()

# Tests, benchmarks and tools are only built when refine is the top-level
# project, so consumers don't need Catch2, RapidCheck or Google Benchmark.
if(PROJECT_IS_TOP_LEVEL AND BUILD_TESTING)
  add_subdirectory(tests)
endif()

option(REFINE_BUILD_BENCHMARKS "Build the benchmarks" ${PROJECT_IS_TOP_LEVEL})
if(REFINE_BUILD_BENCHMARKS)
  add_subdirectory(tools/sort_bench)
endif()

option(REFINE_BUILD_TOOLS "Build the tools" ${PROJECT_IS_TOP_LEVEL})
if(REFINE_BUILD_TOOLS)
  add_subdirectory(tools/sort_lab)
endif()

# ---- Install ----------------------------------------------------------------

include(GNUInstallDirs)          # Portable install dirs (include, share, ...).
include(CMakePackageConfigHelpers)

# Copies include/refine/*.hpp to <prefix>/include/refine/*.hpp, and the
# refine_gpu library (if built) to <prefix>/lib.
set(refine_install_targets refine)
if(REFINE_HAS_GPU)
  list(APPEND refine_install_targets refine_gpu)
endif()
install(TARGETS ${refine_install_targets} EXPORT refineTargets
  FILE_SET HEADERS
  ARCHIVE DESTINATION ${CMAKE_INSTALL_LIBDIR}
  LIBRARY DESTINATION ${CMAKE_INSTALL_LIBDIR}
  RUNTIME DESTINATION ${CMAKE_INSTALL_BINDIR})

# Header-only: nothing arch-specific, so the package goes in share/. With
# refine_gpu, the package holds a binary and goes in lib/.
if(REFINE_HAS_GPU)
  set(REFINE_CMAKE_DIR ${CMAKE_INSTALL_LIBDIR}/cmake/refine)
  set(refine_arch_independent "")
else()
  set(REFINE_CMAKE_DIR ${CMAKE_INSTALL_DATADIR}/cmake/refine)
  set(refine_arch_independent ARCH_INDEPENDENT)
endif()

# Lets consumers do find_package(refine) and link to refine::refine (and
# refine::gpu). refineConfig.cmake finds the dependencies, then includes
# refineTargets.cmake.
install(EXPORT refineTargets
  NAMESPACE refine::
  FILE refineTargets.cmake
  DESTINATION ${REFINE_CMAKE_DIR})
configure_package_config_file(cmake/refineConfig.cmake.in
  ${CMAKE_CURRENT_BINARY_DIR}/refineConfig.cmake
  INSTALL_DESTINATION ${REFINE_CMAKE_DIR})

# Lets consumers do find_package(refine 0.1). ARCH_INDEPENDENT (header-only
# only): a 32-bit consumer can use a package installed from a 64-bit build.
write_basic_package_version_file(
  ${CMAKE_CURRENT_BINARY_DIR}/refineConfigVersion.cmake
  COMPATIBILITY SameMinorVersion   # 0.x: minor bumps may break the API.
  ${refine_arch_independent})
install(FILES
  ${CMAKE_CURRENT_BINARY_DIR}/refineConfig.cmake
  ${CMAKE_CURRENT_BINARY_DIR}/refineConfigVersion.cmake
  DESTINATION ${REFINE_CMAKE_DIR})
