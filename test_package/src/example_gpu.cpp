#include "refine/gpu_sort.hpp"
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

int main() {
    std::vector<std::int32_t> v{3, 1, 2};
    try {
        auto const stats = rf::gpu::merge_sort(v);
        std::cout << "refine/0.1.0 gpu (" << stats.device << "):";
        for (auto x : v) std::cout << ' ' << x;
        std::cout << '\n';
    } catch (std::runtime_error const& e) {
        // Linking worked; the machine just has no OpenCL driver.
        std::cout << "refine/0.1.0 gpu: " << e.what() << '\n';
    }
}
