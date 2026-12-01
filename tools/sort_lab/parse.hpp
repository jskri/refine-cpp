#pragma once
#include <charconv>
#include <concepts>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <tuple>
#include <variant>

namespace parse {

namespace fs = std::filesystem;
using namespace std::string_view_literals;

struct sort_selection {};
struct sort_insertion_swap {};
struct sort_insertion_move {};
struct sort_shell_swap {};
struct sort_shell_move {};
struct sort_merge {};
struct sort_merge_left_buffer {};
struct sort_merge_hybrid {};
struct sort_merge_adaptive {};
struct sort_merge_stack {};
using sort = std::variant<
  sort_selection,
  sort_insertion_swap, sort_insertion_move,
  sort_shell_swap, sort_shell_move,
  sort_merge, sort_merge_left_buffer, sort_merge_hybrid, sort_merge_adaptive, sort_merge_stack
>;

template<std::input_iterator I, typename T>
struct res {
  I it;
  std::optional<T> value;
  operator std::tuple<I&, std::optional<T>&>() {return {it, value};}
};

struct gen {
  int count;
  int max;
  int seed;
};

// --selection|--insertion-swap|--insertion-move|--shell-swap|--shell-move|--merge|--merge-left-buffer|--merge-hybrid|--merge-adaptive|--merge-stack
template<std::random_access_iterator I>
res<I, sort> try_sort(I b, I e) {
  if (b == e) return {b};
  if (*b == "--selection"sv) return {++b, sort_selection{}};
  if (*b == "--insertion-swap"sv) return {++b, sort_insertion_swap{}};
  if (*b == "--insertion-move"sv) return {++b, sort_insertion_move{}};
  if (*b == "--shell-swap"sv) return {++b, sort_shell_swap{}};
  if (*b == "--shell-move"sv) return {++b, sort_shell_move{}};
  if (*b == "--merge"sv) return {++b, sort_merge{}};
  if (*b == "--merge-left-buffer"sv) return {++b, sort_merge_left_buffer{}};
  if (*b == "--merge-hybrid"sv) return {++b, sort_merge_hybrid{}};
  if (*b == "--merge-adaptive"sv) return {++b, sort_merge_adaptive{}};
  if (*b == "--merge-stack"sv) return {++b, sort_merge_stack{}};
  return {b};
}

// a whole decimal int
inline std::optional<int> try_int(std::string_view s) {
  int v = 0;
  auto const [p, ec] = std::from_chars(s.data(), s.data() + s.size(), v);
  if (ec != std::errc{} || p != s.data() + s.size()) return std::nullopt;
  return v;
}

// --gen count max seed, with count >= 0 and max > 0
template<std::random_access_iterator I>
res<I, gen> try_gen(I b, I e) {
  if (b == e || *b != "--gen"sv || e-b < 4) return {b, std::nullopt};
  auto const count = try_int(*(b+1));
  auto const max = try_int(*(b+2));
  auto const seed = try_int(*(b+3));
  if (! count || ! max || ! seed || *count < 0 || *max <= 0) return {b, std::nullopt};
  return {b+4, gen{*count, *max, *seed}};
}

// --trace <path>
template<std::random_access_iterator I>
res<I, fs::path> try_trace(I b, I e) {
  if (b == e || *b != "--trace"sv || e-b < 2) return {b, std::nullopt};
  return {b+2, fs::path{*(b+1)}};
}

struct args {
  parse::sort sort;
  std::optional<gen> opt_gen;
  bool doubling = false;
  bool silent = false;
  std::optional<fs::path> opt_trace_path;
  fs::path path;
};

// --gen count max seed <path>
// | (--selection|--insertion-swap|--insertion-move|--shell-swap|--shell-move|--merge|--merge-left-buffer|--merge-hybrid|--merge-adaptive|--merge-stack) [--doubling|[--silent][--trace <path>]] <path>
template<std::random_access_iterator I>
  requires requires(I i, std::string_view s) { {*i == s} -> std::convertible_to<bool>; }
res<I, args> try_args(I b, I e) {
  args args;
  if (auto [i, gen] = try_gen(b, e); i != b) {
    std::tie(b, args.opt_gen) = std::tuple(i, gen);
  } else {
    auto [j, sort] = try_sort(b, e);
    if (j == b) return {b};
    std::tie(b, args.sort) = std::tuple(j, sort.value());
    if (b != e && *b == "--doubling"sv) {
      args.doubling = true;
      ++b;
    } else {
      if (b != e && *b == "--silent"sv) {
        args.silent = true;
        ++b;
      }
      if (b != e && *b == "--trace"sv) {
        auto [k, trace] = try_trace(b, e);
        if (k == b) return {b};
        std::tie(b, args.opt_trace_path) = std::tuple(k, trace);
      }
    }
  }
  if (e - b != 1) return {b}; // exactly the path must remain
  args.path = *b;
  return {++b, args};
}

} // namespace parse

