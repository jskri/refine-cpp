// Sorts a numbers file, counting operations, and optionally writing a trace for visualizations/.
#include <chrono>
#include <cstddef>
#include <fstream>
#include <functional>
#include <memory>
#include <print>
#include <string_view>
#include <utility>
#include <vector>
#include <refine/insertion_sort.hpp>
#include <refine/merge_sort.hpp>
#include <refine/selection_sort.hpp>
#include <refine/shell_sort.hpp>
#include "parse.hpp"
#include "perf.hpp"
#include "util.hpp"

namespace {

// Size of the buffer given to a merge sort on n elements (0 for the other sorts):
// merge_sort and merge_sort_stack need n elements to avoid in-place merges, the others n/2.
std::size_t buffer_size(parse::sort const& sort, std::size_t n) {
  return util::match(sort,
    [](parse::sort_selection) { return std::size_t{0}; },
    [](parse::sort_insertion_swap) { return std::size_t{0}; },
    [](parse::sort_insertion_move) { return std::size_t{0}; },
    [](parse::sort_shell_swap) { return std::size_t{0}; },
    [](parse::sort_shell_move) { return std::size_t{0}; },
    [=](parse::sort_merge) { return n; },
    [=](parse::sort_merge_left_buffer) { return n/2; },
    [=](parse::sort_merge_hybrid) { return n/2; },
    [=](parse::sort_merge_adaptive) { return n/2; },
    [=](parse::sort_merge_stack) { return n; }
  );
}

} // namespace

int main(int argc, char* argv[]) {
  auto [_, opt_args] = parse::try_args(argv+1, argv+argc);
  if (! opt_args.has_value()) util::exit_with_usage(argv[0]);
  parse::args args = *std::move(opt_args);
  if (args.opt_gen.has_value()) {
    auto gen = *std::move(args.opt_gen);
    util::write_random_numbers_file(args.path, gen.count, gen.max, gen.seed);
    return 0;
  }
  if (args.doubling) {
    std::println("doubling ratios: ");
    util::match(args.sort,
      [&](parse::sort_selection) {
        perf::doubling_ratios([](std::vector<int> a) { rf::selection_sort(a.begin(), a.end()); }, 100, 42);
      },
      [](parse::sort_insertion_swap) {
        perf::doubling_ratios([](std::vector<int> a) { rf::insertion_sort_swap(a.begin(), a.end()); }, 100, 42);
      },
      [](parse::sort_insertion_move) {
        perf::doubling_ratios([](std::vector<int> a) { rf::insertion_sort_move(a.begin(), a.end()); }, 100, 42);
      },
      [](parse::sort_shell_swap) {
        perf::doubling_ratios([](std::vector<int> a) { rf::shell_sort_swap(a.begin(), a.end()); }, 100, 42);
      },
      [](parse::sort_shell_move) {
        perf::doubling_ratios([](std::vector<int> a) { rf::shell_sort_move(a.begin(), a.end()); }, 100, 42);
      },
      [](parse::sort_merge) {
        perf::doubling_ratios([](std::vector<int> a) { std::vector<int> buf(a.size()); rf::merge_sort(a, buf); }, 100, 42);
      },
      [](parse::sort_merge_left_buffer) {
        perf::doubling_ratios([](std::vector<int> a) { std::vector<int> buf(a.size()/2); rf::merge_sort_left_buffer(a, buf); }, 100, 42);
      },
      [](parse::sort_merge_hybrid) {
        perf::doubling_ratios([](std::vector<int> a) { std::vector<int> buf(a.size()/2); rf::merge_sort_hybrid(a, buf); }, 100, 42);
      },
      [](parse::sort_merge_adaptive) {
        perf::doubling_ratios([](std::vector<int> a) { std::vector<int> buf(a.size()/2); rf::merge_sort_adaptive(a, buf); }, 100, 42);
      },
      [](parse::sort_merge_stack) {
        perf::doubling_ratios([](std::vector<int> a) { std::vector<int> buf(a.size()); rf::merge_sort_stack(a, buf); }, 100, 42);
      }
    );
    return 0;
  }
  std::vector<int> a(util::read_numbers_file(args.path));
  using It = std::vector<int>::iterator;
  It const b = a.begin();
  // Buffer of the merge sorts. In traces, buffer slot k is denoted by index a.size() + k.
  std::vector<int> buf(buffer_size(args.sort, a.size()));
  It const bbuf = buf.begin();
  It const ebuf = buf.end();
  // The array and the buffer have the same iterator type: they are told apart by address.
  auto idx = [&](It p) -> std::ptrdiff_t {
    int const* const q = std::to_address(p);
    bool const in_array = std::less_equal<int const*>{}(a.data(), q) && std::less<int const*>{}(q, a.data() + a.size());
    return in_array ? p - b : std::ssize(a) + (p - bbuf);
  };
  int less_count = 0;
  int swap_count = 0;
  int move_count = 0;
  bool const must_trace = args.opt_trace_path.has_value();
  std::ofstream trace;
  if (must_trace) {
    trace = std::ofstream(args.opt_trace_path.value());
    std::println(trace, "{{\n\"elements\": {},", a);
    std::println(trace, "\"buffer\": {},", buf.size());
    std::println(trace, "\"trace\": [");
  }
  // The indirect versions are always used, so that the counts are the same with and without trace.
  // In traces, -1 denotes the temporary of insertion_sort_move (and of the insertion merges).
  bool first_op = true;
  auto emit = [&](std::string_view op, std::ptrdiff_t arg0, std::ptrdiff_t arg1) {
    if (! must_trace) return;
    std::print(trace, R"({}{{"op": "{}", "arg0": {}, "arg1": {}}})", (first_op ? "" : ",\n"), op, arg0, arg1);
    first_op = false;
  };
  auto less = util::overloads{
    [&](It p, It q) {
      emit("cmp", idx(p), idx(q));
      ++less_count;
      return *p < *q;
    },
    [&](int const& v, It q) {
      emit("cmp", -1, idx(q));
      ++less_count;
      return v < *q;
    }
  };
  auto swap = [&](It p, It q) {
    emit("swp", idx(p), idx(q));
    ++swap_count;
    std::ranges::iter_swap(p, q);
  };
  auto move = [&](It p, It q) {
    emit("mov", idx(p), idx(q));
    ++move_count;
    *p = std::move(*q);
  };
  auto save = [&](It p) {
    emit("mov", -1, idx(p));
    ++move_count;
    return std::move(*p);
  };
  auto load = [&](It p, int& v) {
    emit("mov", idx(p), -1);
    ++move_count;
    *p = std::move(v);
  };
  auto const start = std::chrono::steady_clock::now();
  util::match(args.sort,
    [&](parse::sort_selection) {
      rf::selection_sort_indirect(a.begin(), a.end(), less, swap);
    },
    [&](parse::sort_insertion_swap) {
      rf::insertion_sort_swap_indirect(a.begin(), a.end(), less, swap);
    },
    [&](parse::sort_insertion_move) {
      rf::insertion_sort_move_indirect(a.begin(), a.end(), less, move, save, load);
    },
    [&](parse::sort_shell_swap) {
      rf::shell_sort_swap_indirect(a.begin(), a.end(), less, swap);
    },
    [&](parse::sort_shell_move) {
      rf::shell_sort_move_indirect(a.begin(), a.end(), less, move, save, load);
    },
    [&](parse::sort_merge) {
      rf::merge_sort_indirect(a.begin(), a.end(), bbuf, ebuf, less, move, swap, save, load);
    },
    [&](parse::sort_merge_left_buffer) {
      rf::merge_sort_left_buffer_indirect(a.begin(), a.end(), bbuf, ebuf, less, move, swap, save, load);
    },
    [&](parse::sort_merge_hybrid) {
      rf::merge_sort_hybrid_indirect(a.begin(), a.end(), bbuf, ebuf, less, move, swap, save, load);
    },
    [&](parse::sort_merge_adaptive) {
      rf::merge_sort_adaptive_indirect(a.begin(), a.end(), bbuf, ebuf, less, move, swap, save, load);
    },
    [&](parse::sort_merge_stack) {
      rf::merge_sort_stack_indirect(a.begin(), a.end(), bbuf, ebuf, less, move, swap, save, load);
    }
  );
  auto const stop = std::chrono::steady_clock::now();
  std::chrono::duration<double> const seconds = stop - start;
  if (must_trace) {
    trace << "\n]\n}\n";
    trace.close();
  }
  if (! args.silent) {
    std::println("{}", a);
  }
  std::println("time = {}s", seconds.count());
  std::println("#comparison = {}", less_count);
  // Merge sorts move elements, and swap them in in-place merges.
  auto const print_swaps = [&] { std::println("#swap = {}", swap_count); };
  auto const print_moves = [&] { std::println("#move = {}", move_count); };
  auto const print_both = [&] { print_moves(); print_swaps(); };
  util::match(args.sort,
    [&](parse::sort_selection) { print_swaps(); },
    [&](parse::sort_insertion_swap) { print_swaps(); },
    [&](parse::sort_insertion_move) { print_moves(); },
    [&](parse::sort_shell_swap) { print_swaps(); },
    [&](parse::sort_shell_move) { print_moves(); },
    [&](parse::sort_merge) { print_both(); },
    [&](parse::sort_merge_left_buffer) { print_both(); },
    [&](parse::sort_merge_hybrid) { print_both(); },
    [&](parse::sort_merge_adaptive) { print_both(); },
    [&](parse::sort_merge_stack) { print_both(); }
  );
  return 0;
}
