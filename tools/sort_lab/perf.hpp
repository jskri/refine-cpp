#pragma once
#include <chrono>
#include <concepts>
#include <print>
#include <vector>
#include "util.hpp"

namespace perf {

template<std::invocable<std::vector<int>> Proc>
std::chrono::duration<double> time_trial(Proc proc, int n, int seed) {
  auto a = util::random_numbers(n, seed);
  const auto start = std::chrono::steady_clock::now();
  proc(a);
  const auto end = std::chrono::steady_clock::now();
  return end - start;
}

template<std::invocable<std::vector<int>> Proc>
void doubling_ratios(Proc proc, int start_n, int seed) {
  auto prev = time_trial(proc, start_n, seed);
  for (int n = start_n + start_n; true; n = n + n) {
    auto cur = time_trial(proc, n, seed);
    std::println("{}\t{}", n, cur / prev);
    prev = cur;
  }
}

} // namespace perf