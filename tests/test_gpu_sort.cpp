#include <catch2/catch_template_test_macros.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <random>
#include <span>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <vector>

#include <refine/gpu_sort.hpp>

namespace {

// Why the GPU tests can't run here (no OpenCL platform or device), or nullopt if they can.
// With the Khronos ICD loader and no installed driver, clGetPlatformIDs fails with
// CL_PLATFORM_NOT_FOUND_KHR (-1001).
std::optional<std::string> const& unavailable() {
  static std::optional<std::string> const reason = []() -> std::optional<std::string> {
    std::vector<std::int32_t> v{2, 1};
    try {
      rf::gpu::merge_sort(v);
      return std::nullopt;
    } catch (std::runtime_error const& e) {
      std::string const what = e.what();
      for (char const* s : {"no platform", "no device", "(-1001)"}) {
        if (what.find(s) != std::string::npos) return what;
      }
      throw;
    }
  }();
  return reason;
}

#define REQUIRE_GPU()                                         \
  do {                                                        \
    if (auto const& r = unavailable()) SKIP(*r);              \
  } while (false)

template<typename T>
std::vector<T> random_values(std::size_t n, unsigned seed, T lo, T hi) {
  std::mt19937_64 rng(seed);
  std::vector<T> v(n);
  if constexpr (std::is_floating_point_v<T>) {
    std::uniform_real_distribution<T> dist(lo, hi);
    for (T& x : v) x = dist(rng);
  } else {
    std::uniform_int_distribution<T> dist(lo, hi);
    for (T& x : v) x = dist(rng);
  }
  return v;
}

template<typename T>
std::vector<T> sorted(std::vector<T> v) {
  std::ranges::sort(v);
  return v;
}

// Merge levels after the 2048-value tile sort: the run width doubles from 2048 until it covers n.
int expected_levels(std::size_t n) {
  int levels = 0;
  for (std::size_t w = 2048; w < n; w *= 2) ++levels;
  return levels;
}

// Around the tile size (2048) and the merge widths, and one large non-power-of-2.
auto const sizes = {0, 1, 2, 3, 255, 2047, 2048, 2049, 4095, 4096, 4097, 3*2048 + 5, (1 << 20) + 3};

using types = std::tuple<std::int32_t, std::uint32_t, std::int64_t, std::uint64_t, float>;

} // namespace

TEMPLATE_LIST_TEST_CASE("gpu::merge_sort sorts random values", "[gpu]", types) {
  REQUIRE_GPU();
  auto const n = static_cast<std::size_t>(GENERATE(values(sizes)));
  using lim = std::numeric_limits<TestType>;
  // Full range (for float, wide enough that hi - lo doesn't overflow), and a narrow one (many
  // duplicates for the integers).
  auto const narrow = GENERATE(false, true);
  TestType const wide_lo = std::is_floating_point_v<TestType> ? TestType(-1e30) : lim::lowest();
  TestType const wide_hi = std::is_floating_point_v<TestType> ? TestType(1e30) : lim::max();
  TestType const lo = narrow ? TestType(0) : wide_lo;
  TestType const hi = narrow ? TestType(5) : wide_hi;
  CAPTURE(n, narrow);
  auto a = random_values<TestType>(n, 42, lo, hi);
  auto const expected = sorted(a);
  auto const stats = rf::gpu::merge_sort(a);
  REQUIRE(a == expected);
  CHECK(stats.levels == expected_levels(n));
  if (n > 1) CHECK_FALSE(stats.device.empty());
}

TEMPLATE_LIST_TEST_CASE("gpu::merge_sort sorts sorted, reversed and constant inputs", "[gpu]", types) {
  REQUIRE_GPU();
  auto const n = static_cast<std::size_t>(GENERATE(values(sizes)));
  CAPTURE(n);
  std::vector<TestType> up(n);
  for (std::size_t i = 0; i < n; ++i) up[i] = TestType(i % 1000);
  std::ranges::sort(up);
  std::vector<TestType> down(up.rbegin(), up.rend());
  std::vector<TestType> constant(n, TestType(7));

  auto a = up;
  rf::gpu::merge_sort(a);
  CHECK(a == up);
  a = down;
  rf::gpu::merge_sort(a.begin(), a.end());
  CHECK(a == up);
  a = constant;
  rf::gpu::merge_sort(std::span(a));
  CHECK(a == constant);
}

// The last tile is padded with the type's maximum (INFINITY for float): real maxima must survive.
TEMPLATE_LIST_TEST_CASE("gpu::merge_sort keeps extreme values", "[gpu]", types) {
  REQUIRE_GPU();
  using lim = std::numeric_limits<TestType>;
  auto const n = GENERATE(std::size_t{5}, std::size_t{2049}, std::size_t{5000});
  CAPTURE(n);
  auto a = random_values<TestType>(n, 7, TestType(0), TestType(100));
  for (std::size_t i = 0; i < n; i += 3) a[i] = lim::max();
  for (std::size_t i = 1; i < n; i += 7) a[i] = lim::lowest();
  if constexpr (lim::has_infinity) {
    a[2] = lim::infinity();
    a[n - 1] = -lim::infinity();
  }
  auto const expected = sorted(a);
  rf::gpu::merge_sort(a);
  REQUIRE(a == expected);
}
