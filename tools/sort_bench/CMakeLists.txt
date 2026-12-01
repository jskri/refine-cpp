find_package(benchmark REQUIRED)

add_executable(sort_bench main.cpp)
target_link_libraries(sort_bench PRIVATE refine benchmark::benchmark)
if(TARGET refine_gpu)
  target_link_libraries(sort_bench PRIVATE refine::gpu)
  target_compile_definitions(sort_bench PRIVATE REFINE_HAS_GPU)
endif()

install(TARGETS sort_bench DESTINATION "."
        RUNTIME DESTINATION bin
        ARCHIVE DESTINATION lib
        LIBRARY DESTINATION lib
        )
