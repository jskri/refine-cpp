#pragma once
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <iterator>
#include <print>
#include <random>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace util {

namespace fs = std::filesystem;

[[noreturn]]
inline void exit_with_usage(std::string_view prog_name) {
  std::println(std::cerr, "Usage: {0} ("
    "--gen count max seed <path>|"
    "((--selection|--insertion-swap|--insertion-move|--shell-swap|--shell-move|"
    "--merge|--merge-left-buffer|--merge-hybrid|--merge-adaptive|--merge-stack) "
    "[--doubling|[--silent][--trace <path>]] <path>)\n"
    "\n"
    "Example (running an insertion sort): {0} --insertion-move data/numbers_100.txt\n"
    "Example (printing doubling ratios): {0} --insertion-move --doubling data/numbers_100.txt\n"
    "Example (generating a trace file): {0} --insertion-move --trace traces/insertion-move-100.json data/numbers_100.txt\n"
    "Example (generating a random number file): {0} --gen 1000 1000 42 data/numbers_1000.txt",
    prog_name);
  std::exit(1);
}

// precondition: max > 0
inline void write_random_numbers_file(fs::path filepath, int count, int max, int seed) {
  assert(max > 0);
  std::mt19937 rnd(seed);
  std::ofstream f(filepath);
  if (!f) {
    std::println(std::cerr, R"(Cannot open file "{}")", filepath.native());
    std::exit(1);
  }
  f << count << '\n';
  for (; count > 0; --count) {
    f << (rnd() % max) << ' ';
  }
}

inline std::pair<std::ifstream, int> open_numbers_file(fs::path filepath) {
  std::ifstream f(filepath);
  if (!f) {
    std::println(std::cerr, R"(Cannot open file "{}")", filepath.native());
    std::exit(1);
  };
  int count = 0;
  f >> count;
  return {std::move(f), count};
}

inline std::vector<int> read_numbers_file(fs::path filepath) {
  auto [f, count] = open_numbers_file(filepath);
  std::vector<int> a;
  a.reserve(count);
  a.insert(a.begin(), std::istream_iterator<int>{f}, std::istream_iterator<int>{});
  f.close();
  return a;
}

inline std::vector<int> random_numbers(int length, int seed) {
  std::vector<int> v(length);
  std::mt19937 rng(seed);
  std::generate(v.begin(), v.end(), rng);
  return v;
}

template<typename... Ts>
struct overloads : Ts... {
  using Ts::operator()...;
};

template<typename... Ts, std::invocable<Ts>... Fs>
decltype(auto) match(std::variant<Ts...>& v, Fs&&... fs) {
  return std::visit(util::overloads{std::forward<Fs>(fs)...}, v);
}

template<typename... Ts, std::invocable<Ts>... Fs>
decltype(auto) match(std::variant<Ts...> const& v, Fs&&... fs) {
  return std::visit(util::overloads{std::forward<Fs>(fs)...}, v);
}

template<typename... Ts, std::invocable<Ts>... Fs>
decltype(auto) match(std::variant<Ts...>&& v, Fs&&... fs) {
  return std::visit(util::overloads{std::forward<Fs>(fs)...}, std::move(v));
}

} // namespace util
