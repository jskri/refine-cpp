add_executable(sort_lab main.cpp)
target_link_libraries(sort_lab PRIVATE refine)

install(TARGETS sort_lab DESTINATION "."
        RUNTIME DESTINATION bin
        ARCHIVE DESTINATION lib
        LIBRARY DESTINATION lib
        )
