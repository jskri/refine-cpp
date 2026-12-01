cmake_minimum_required(VERSION 3.15)
project(PackageTest CXX)

find_package(refine CONFIG REQUIRED)

add_executable(example src/example.cpp)
target_link_libraries(example refine::refine)

# refine::gpu exists when the package was built with OpenCL (Conan option with_opencl).
if(TARGET refine::gpu)
  add_executable(example_gpu src/example_gpu.cpp)
  target_link_libraries(example_gpu refine::gpu)
endif()
