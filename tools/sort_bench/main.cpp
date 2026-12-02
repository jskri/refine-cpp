// Benchmarks of the rf:: sorts. Besides the Google Benchmark flags, it takes --input=<pattern>,
// --seed=<n>, --value-type=<kind> and --count-ops (see print_help). The first three are recorded
// in the JSON context.
#include <algorithm>
#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <functional>
#include <random>
#include <ranges>
#include <regex>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>
#include <benchmark/benchmark.h>
#ifdef REFINE_HAS_GPU
#include <refine/gpu_sort.hpp>
#endif
#include <refine/functional.hpp>
#include <refine/insertion_sort.hpp>
#include <refine/merge_sort.hpp>
#include <refine/selection_sort.hpp>
#include <refine/shell_sort.hpp>

namespace {

////////////
// Options
////////////

enum class pattern { random, sorted, reversed, disorder, sorted_tail, organ_pipe, few_unique };

struct input_spec {
  pattern kind = pattern::random;
  int param = 0; // P (percentage) or K, depending on kind
  std::string text = "random";
};

enum class value_kind { int_, string, big_pod };

struct options {
  input_spec input;
  std::uint32_t seed = 42;
  value_kind value = value_kind::int_;
  std::string value_text = "int";
  bool value_given = false;
  bool count_ops = false;
  std::string sorts;   // regex, count mode only
  std::string out;     // JSON output file, count mode only
};

options opts;

//////////
// Input
//////////

std::vector<int> make_input(int n) {
  std::mt19937 rng(opts.seed);
  std::vector<int> v(n);
  std::generate(v.begin(), v.end(), rng);
  auto const percent_of = [n](int p) { return static_cast<int>(static_cast<long long>(n) * p / 100); };
  switch (opts.input.kind) {
  case pattern::random:
    break;
  case pattern::sorted:
    std::sort(v.begin(), v.end());
    break;
  case pattern::reversed:
    std::sort(v.begin(), v.end(), std::greater<int>{});
    break;
  case pattern::disorder: {
    std::sort(v.begin(), v.end());
    // P% of the positions, without repetition (in no particular order, which does not
    // matter to the shuffle). The lambda returns int&, which makes the view random-access
    // and the shuffle's swaps write through to v.
    std::vector<int> pos(percent_of(opts.input.param));
    auto const ids = std::views::iota(0, n);
    std::sample(ids.begin(), ids.end(), pos.begin(), pos.size(), rng);
    auto at_pos = pos | std::views::transform([&](int i) -> int& { return v[i]; });
    std::shuffle(at_pos.begin(), at_pos.end(), rng);
    break;
  }
  case pattern::sorted_tail:
    std::sort(v.begin(), v.end() - percent_of(opts.input.param));
    break;
  case pattern::organ_pipe:
    //? Wouldn't "ascend_descend" be more clear than "organ_pipe". Or is it a widely used term?
    std::sort(v.begin(), v.begin() + n / 2);
    std::sort(v.begin() + n / 2, v.end(), std::greater<int>{});
    break;
  case pattern::few_unique:
    for (auto& x : v) x = static_cast<int>(static_cast<unsigned>(x) % static_cast<unsigned>(opts.input.param));
    break;
  }
  return v;
}

/// 64 bytes, trivially copyable: a move is a 64-byte copy.
struct big_pod {
  int key;
  std::array<char, 60> pad;
  friend bool operator<(big_pod const& a, big_pod const& b) { return a.key < b.key; }
};
static_assert(sizeof(big_pod) == 64 && std::is_trivially_copyable_v<big_pod>);

/// Maps the int input to T, preserving the order, so that each pattern means the same for
/// every value type.
template<typename T>
T to_value(int x) {
  if constexpr (std::is_same_v<T, int>) {
    return x;
  } else if constexpr (std::is_same_v<T, big_pod>) {
    return big_pod{x, {}};
  } else {
    static_assert(std::is_same_v<T, std::string>);
    // Flipping the sign bit makes the unsigned order the signed one, and the fixed width makes
    // the lexicographic order the numeric one. 24 characters exceed the small-string buffer
    // (15 in libstdc++), so the characters are on the heap: a move steals a pointer, but each
    // comparison reads memory.
    std::array<char, 25> s{};
    std::snprintf(s.data(), s.size(), "%010u%014d", static_cast<unsigned>(x) ^ 0x80000000u, 0);
    return std::string(s.data(), 24);
  }
}

////////////////////////
// The sorts (one list)
////////////////////////

enum class growth { n2, n1_5, nlogn };

struct sort_info {
  char const* name;
  int lo, hi;      // sizes lo, 2lo, ..., hi
  growth complexity;
  int buf_divisor; // buffer of n/buf_divisor elements, none if 0
  bool real_time = false;
};

// Merge sorts: the buffer is allocated once, outside the timed loop. merge_sort and
// merge_sort_stack need e-b elements to avoid in-place merges, the others (e-b)/2.
constexpr int full_buffer = 1;
constexpr int half_buffer = 2;

/// Count mode: the operations are counted with the _indirect version of each sort, given the
/// counting functors below. It stands for the plain sort that timing mode runs, because the
/// two make the same comparisons and the same swaps or moves, in the same order (see the
/// header comments and proofs/*.md).
struct op_counts {
  long long cmp = 0, swap = 0, move = 0;
};

op_counts counts;

struct counting_less {
  template<typename... A>
    requires std::invocable<rf::iter_less const&, A...>
  bool operator()(A&&... a) const {
    ++counts.cmp;
    return rf::iter_less{}(std::forward<A>(a)...);
  }
};

struct counting_swap {
  template<typename... A>
    requires std::invocable<rf::iter_swap const&, A...>
  void operator()(A&&... a) const {
    ++counts.swap;
    rf::iter_swap{}(std::forward<A>(a)...);
  }
};

// The moves to and from the temporary (save, load) are moves too, as in the headers: e.g.
// #move = I + 2K for insertion_sort_move, where 2K are the saves and loads.
struct counting_move {
  template<typename... A>
    requires std::invocable<rf::iter_move const&, A...>
  void operator()(A&&... a) const {
    ++counts.move;
    rf::iter_move{}(std::forward<A>(a)...);
  }
};

struct counting_save {
  template<typename I>
    requires std::invocable<rf::iter_save const&, I>
  auto operator()(I i) const {
    ++counts.move;
    return rf::iter_save{}(i);
  }
};

struct counting_load {
  template<typename I, typename V>
    requires std::invocable<rf::valiter_load const&, I, V&>
  void operator()(I i, V& v) const {
    ++counts.move;
    rf::valiter_load{}(i, v);
  }
};

/// A sort without an _indirect version: not in count mode.
struct no_count {};

using ivec = std::vector<int>;

constexpr counting_less cl;
constexpr counting_swap cs;
constexpr counting_move cm;
constexpr counting_save csave;
constexpr counting_load cload;

auto const less = std::less<>{};

/// Calls f(info, timed, count) for each sort. timed(a, buf) sorts a vector of any value type
/// with the plain sort; count(a, buf) sorts a vector<int> with the _indirect version and the
/// counting functors, or is no_count.
template<typename F>
void for_each_sort(F&& f) {
  f(sort_info{"bm_selection", 1<<8, 1<<16, growth::n2, 0},
    [](auto& a, auto&) { rf::selection_sort(a.begin(), a.end(), less); },
    [](ivec& a, ivec&) { rf::selection_sort_indirect(a.begin(), a.end(), cl, cs); });
  f(sort_info{"bm_insertion_swap", 1<<8, 1<<16, growth::n2, 0},
    [](auto& a, auto&) { rf::insertion_sort_swap(a.begin(), a.end(), less); },
    [](ivec& a, ivec&) { rf::insertion_sort_swap_indirect(a.begin(), a.end(), cl, cs); });
  f(sort_info{"bm_insertion_move", 1<<8, 1<<16, growth::n2, 0},
    [](auto& a, auto&) { rf::insertion_sort_move(a.begin(), a.end(), less); },
    [](ivec& a, ivec&) { rf::insertion_sort_move_indirect(a.begin(), a.end(), cl, cm, csave, cload); });
  f(sort_info{"bm_shell_swap", 1<<8, 1<<18, growth::n1_5, 0},
    [](auto& a, auto&) { rf::shell_sort_swap(a.begin(), a.end(), less); },
    [](ivec& a, ivec&) { rf::shell_sort_swap_indirect(a.begin(), a.end(), cl, cs); });
  f(sort_info{"bm_shell_move", 1<<8, 1<<18, growth::n1_5, 0},
    [](auto& a, auto&) { rf::shell_sort_move(a.begin(), a.end(), less); },
    [](ivec& a, ivec&) { rf::shell_sort_move_indirect(a.begin(), a.end(), cl, cm, csave, cload); });
  f(sort_info{"bm_merge", 1<<8, 1<<20, growth::nlogn, full_buffer},
    [](auto& a, auto& buf) { rf::merge_sort(a, buf, less); },
    [](ivec& a, ivec& buf) {
      rf::merge_sort_indirect(a.begin(), a.end(), buf.begin(), buf.end(), cl, cm, cs, csave, cload);
    });
  f(sort_info{"bm_merge_left_buffer", 1<<8, 1<<20, growth::nlogn, half_buffer},
    [](auto& a, auto& buf) { rf::merge_sort_left_buffer(a, buf, less); },
    [](ivec& a, ivec& buf) {
      rf::merge_sort_left_buffer_indirect(a.begin(), a.end(), buf.begin(), buf.end(), cl, cm, cs, csave, cload);
    });
  f(sort_info{"bm_merge_hybrid", 1<<8, 1<<20, growth::nlogn, half_buffer},
    [](auto& a, auto& buf) { rf::merge_sort_hybrid(a, buf, less); },
    [](ivec& a, ivec& buf) {
      rf::merge_sort_hybrid_indirect(a.begin(), a.end(), buf.begin(), buf.end(), cl, cm, cs, csave, cload);
    });
  f(sort_info{"bm_merge_adaptive", 1<<8, 1<<20, growth::nlogn, half_buffer},
    [](auto& a, auto& buf) { rf::merge_sort_adaptive(a, buf, less); },
    [](ivec& a, ivec& buf) {
      rf::merge_sort_adaptive_indirect(a.begin(), a.end(), buf.begin(), buf.end(), cl, cm, cs, csave, cload);
    });
  f(sort_info{"bm_merge_stack", 1<<8, 1<<20, growth::nlogn, full_buffer},
    [](auto& a, auto& buf) { rf::merge_sort_stack(a, buf, less); },
    [](ivec& a, ivec& buf) {
      rf::merge_sort_stack_indirect(a.begin(), a.end(), buf.begin(), buf.end(), cl, cm, cs, csave, cload);
    });
  f(sort_info{"bm_merge_parallel", 1<<8, 1<<20, growth::nlogn, half_buffer, true},
    [](auto& a, auto& buf) { rf::merge_sort_parallel(a, buf, less, 1<<14); },
    no_count{});
  f(sort_info{"bm_merge_parallel_unbalanced", 1<<8, 1<<20, growth::nlogn, half_buffer, true},
    [](auto& a, auto& buf) { rf::merge_sort_parallel_unbalanced(a, buf, less, 1<<14); },
    no_count{});
}

////////////////
// Timing mode
////////////////

template<typename T, typename Sort>
void run(benchmark::State& state, int buf_divisor, Sort sort) {
  auto const n = static_cast<int>(state.range(0));
  std::vector<T> input;
  input.reserve(n);
  for (int x : make_input(n)) input.push_back(to_value<T>(x));
  std::vector<T> buf(buf_divisor == 0 ? 0 : n / buf_divisor);
  for (auto _ : state) {
    state.PauseTiming();
    auto a = input;
    state.ResumeTiming();
    sort(a, buf);
    benchmark::DoNotOptimize(a.data());
    benchmark::ClobberMemory();
  }
  state.SetComplexityN(state.range(0));
}

benchmark::Benchmark* configure(benchmark::Benchmark* b, sort_info const& info) {
  b->RangeMultiplier(2)->Range(info.lo, info.hi);
  switch (info.complexity) {
  case growth::n2:
    b->Complexity(benchmark::oNSquared);
    break;
  case growth::n1_5:
    b->Complexity([](benchmark::IterationCount n) { return std::pow(double(n), 1.5); });
    break;
  case growth::nlogn:
    b->Complexity(benchmark::oNLogN);
    break;
  }
  if (info.real_time) b->UseRealTime();
  return b;
}

#ifdef REFINE_HAS_GPU
// Whether the GPU sort can run (an OpenCL platform and device exist). If not, bm_merge_gpu is
// not registered (as the tests skip), rather than aborting the whole run on its first call.
// (State::SkipWithMessage is not used: a skipped run in a family with Complexity() crashes.)
bool gpu_available() {
  try {
    std::vector<int> probe{1, 0};
    rf::gpu::merge_sort(probe);
    return true;
  } catch (std::runtime_error const& e) {
    std::fprintf(stderr, "bm_merge_gpu not registered (OpenCL unavailable: %s)\n", e.what());
    return false;
  }
}

// Each call sets up OpenCL (device, context, program from the cache) and copies the data in and
// out: the counters give the share of the kernels alone (sort_ms) in the total (total_ms).
void bm_merge_gpu(benchmark::State& state) {
  double sort_ms = 0;
  double total_ms = 0;
  run<int>(state, 0, [&](std::vector<int>& a, std::vector<int>&) {
    auto const stats = rf::gpu::merge_sort(a);
    sort_ms += stats.sort.count();
    total_ms += stats.total.count();
  });
  state.counters["sort_ms"] = benchmark::Counter(sort_ms, benchmark::Counter::kAvgIterations);
  state.counters["total_ms"] = benchmark::Counter(total_ms, benchmark::Counter::kAvgIterations);
}
#endif

template<typename T>
void register_all() {
  for_each_sort([](sort_info const& info, auto timed, auto) {
    configure(benchmark::RegisterBenchmark(info.name, [info, timed](benchmark::State& state) {
      run<T>(state, info.buf_divisor, timed);
    }), info);
  });
#ifdef REFINE_HAS_GPU
  if constexpr (std::is_same_v<T, int>) {
    if (gpu_available())
      configure(benchmark::RegisterBenchmark("bm_merge_gpu", bm_merge_gpu),
        sort_info{"bm_merge_gpu", 1 << 8, 1 << 20, growth::nlogn, 0, true});
  }
#endif
}

///////////////
// Count mode
///////////////

struct count_row {
  std::string name;
  int n;
  op_counts c;
};

int count_main(char const* prog) {
  std::regex re;
  try {
    re = std::regex(opts.sorts);
  } catch (std::regex_error const& e) {
    std::fprintf(stderr, "%s: bad regex in --sorts: %s\n", prog, e.what());
    return 1;
  }
  std::vector<count_row> rows;
  bool ok = true;
  std::printf("%-26s %8s %14s %14s %14s %14s\n", "sort", "n", "cmp", "swap", "move", "moves_eq");
  for_each_sort([&](sort_info const& info, auto, auto count) {
    if constexpr (! std::is_same_v<decltype(count), no_count>) {
      if (! std::regex_search(info.name, re)) return;
      for (int n = info.lo; n <= info.hi; n *= 2) {
        auto a = make_input(n);
        ivec buf(info.buf_divisor == 0 ? 0 : n / info.buf_divisor);
        counts = {};
        count(a, buf);
        if (! std::is_sorted(a.begin(), a.end())) {
          std::fprintf(stderr, "%s: %s/%d: the output is not sorted\n", prog, info.name, n);
          ok = false;
        }
        auto const& c = counts;
        std::printf("%-26s %8d %14lld %14lld %14lld %14lld\n",
                    info.name, n, c.cmp, c.swap, c.move, c.move + 3 * c.swap);
        std::fflush(stdout);
        rows.push_back({info.name, n, c});
      }
    }
  });

  if (! opts.out.empty()) {
    std::FILE* f = std::fopen(opts.out.c_str(), "w");
    if (f == nullptr) {
      std::fprintf(stderr, "%s: cannot open '%s'\n", prog, opts.out.c_str());
      return 1;
    }
    // The layout of Google Benchmark's JSON, with the counts as fields of each entry, so that
    // plot.py reads both.
    std::fprintf(f, "{\n  \"context\": {\"count_ops\": true, \"input\": \"%s\", \"seed\": %u},\n"
                    "  \"benchmarks\": [\n", opts.input.text.c_str(), opts.seed);
    for (std::size_t i = 0; i < rows.size(); ++i) {
      auto const& r = rows[i];
      std::fprintf(f, "    {\"name\": \"%s/%d\", \"run_type\": \"iteration\", \"cmp\": %lld, "
                      "\"swap\": %lld, \"move\": %lld, \"moves_eq\": %lld}%s\n",
                   r.name.c_str(), r.n, r.c.cmp, r.c.swap, r.c.move, r.c.move + 3 * r.c.swap,
                   i + 1 < rows.size() ? "," : "");
    }
    std::fputs("  ]\n}\n", f);
    std::fclose(f);
  }
  return ok ? 0 : 1;
}

//////////
// Flags
//////////

/// Parses "name" or "name:N" with lo <= N <= hi.
bool parse_input(std::string_view text, input_spec& out) {
  struct entry { std::string_view name; pattern kind; bool has_param; int lo, hi; };
  static constexpr entry table[] = {
    {"random", pattern::random, false, 0, 0},
    {"sorted", pattern::sorted, false, 0, 0},
    {"reversed", pattern::reversed, false, 0, 0},
    {"disorder", pattern::disorder, true, 0, 100},
    {"sorted-tail", pattern::sorted_tail, true, 0, 100},
    {"organ-pipe", pattern::organ_pipe, false, 0, 0},
    {"few-unique", pattern::few_unique, true, 1, 1 << 30},
  };
  auto const colon = text.find(':');
  auto const name = text.substr(0, colon);
  for (auto const& e : table) {
    if (e.name != name) continue;
    if (! e.has_param) {
      if (colon != std::string_view::npos) return false;
      out = {e.kind, 0, std::string(text)};
      return true;
    }
    if (colon == std::string_view::npos) return false;
    auto const arg = text.substr(colon + 1);
    int p = 0;
    auto const [ptr, ec] = std::from_chars(arg.data(), arg.data() + arg.size(), p);
    if (ec != std::errc{} || ptr != arg.data() + arg.size() || p < e.lo || p > e.hi) return false;
    out = {e.kind, p, std::string(text)};
    return true;
  }
  return false;
}

bool parse_seed(std::string_view text, std::uint32_t& out) {
  auto const [ptr, ec] = std::from_chars(text.data(), text.data() + text.size(), out);
  return ! text.empty() && ec == std::errc{} && ptr == text.data() + text.size();
}

bool parse_value_type(std::string_view text, options& o) {
  static constexpr std::pair<std::string_view, value_kind> table[] = {
    {"int", value_kind::int_}, {"string", value_kind::string}, {"big-pod", value_kind::big_pod},
  };
  for (auto const& [name, kind] : table) {
    if (name != text) continue;
    o.value = kind;
    o.value_text = std::string(text);
    o.value_given = true;
    return true;
  }
  return false;
}

void print_help() {
  benchmark::PrintDefaultHelp();
  std::fputs(
      "          [--input=<pattern>]  order of the input (default: random), one of\n"
      "            random          random values (see --seed)\n"
      "            sorted          the same values, ascending\n"
      "            reversed        the same values, descending\n"
      "            disorder:P      sorted, then P% of the positions (chosen at random) shuffled\n"
      "                            among themselves: 0 is sorted, 100 is a uniform random permutation\n"
      "            sorted-tail:P   sorted, except the last P% which stay random\n"
      "            organ-pipe      first half ascending, second half descending\n"
      "            few-unique:K    random values in [0, K)\n"
      "          (0 <= P <= 100, K >= 1)\n"
      "          [--seed=<n>]  seed of the input generator (default: 42)\n"
      "          [--value-type=int|string|big-pod]  type of the sorted values (default: int)\n"
      "            string          24 characters, on the heap: cheap moves, costly comparisons\n"
      "            big-pod         64-byte trivially copyable struct: a move copies 64 bytes\n"
      "          [--count-ops [--sorts=<regex>] [--out=<file.json>]]\n"
      "            instead of timing, counts the comparisons, swaps and moves (moves to and\n"
      "            from a temporary included) of each sort whose name matches the regex\n"
      "            (default: all), once per size, and prints them (moves_eq = move + 3*swap).\n"
      "            The counts come from the _indirect version of each sort on int values; the\n"
      "            parallel and GPU sorts, which have none, are skipped. The Google Benchmark\n"
      "            flags and --value-type do not apply. --out also writes them as JSON.\n"
      "Note: on sorted inputs, the small sizes of the adaptive sorts take about as long as the\n"
      "PauseTiming/ResumeTiming pair around the copy, so those points mostly measure that overhead.\n",
      stdout);
}

int usage_error(char const* prog, char const* arg, char const* expected) {
  std::fprintf(stderr, "%s: bad value in '%s'\n  %s\n", prog, arg, expected);
  return 1;
}

} // namespace

int main(int argc, char** argv) {
  // Remove our flags before Google Benchmark sees the arguments.
  char const* const prog = argv[0];
  bool sorts_given = false;
  bool out_given = false;
  int kept = 1;
  for (int i = 1; i < argc; ++i) {
    std::string_view const arg = argv[i];
    auto const value_of = [&](std::string_view flag, std::string_view& value) {
      if (! arg.starts_with(flag)) return false;
      value = arg.substr(flag.size());
      return true;
    };
    std::string_view v;
    if (value_of("--input=", v)) {
      if (! parse_input(v, opts.input))
        return usage_error(prog, argv[i],
            "--input=random|sorted|reversed|disorder:P|sorted-tail:P|organ-pipe|few-unique:K\n"
            "  (0 <= P <= 100, K >= 1)");
    } else if (value_of("--seed=", v)) {
      if (! parse_seed(v, opts.seed)) return usage_error(prog, argv[i], "--seed=<n> (0 <= n < 2^32)");
    } else if (value_of("--value-type=", v)) {
      if (! parse_value_type(v, opts)) return usage_error(prog, argv[i], "--value-type=int|string|big-pod");
    } else if (arg == "--count-ops") {
      opts.count_ops = true;
    } else if (value_of("--sorts=", v)) {
      opts.sorts = std::string(v);
      sorts_given = true;
    } else if (value_of("--out=", v)) {
      if (v.empty()) return usage_error(prog, argv[i], "--out=<file.json>");
      opts.out = std::string(v);
      out_given = true;
    } else {
      argv[kept++] = argv[i];
    }
  }
  argc = kept;
  argv[argc] = nullptr;

  if (opts.count_ops) {
    if (opts.value_given) {
      std::fprintf(stderr, "%s: --value-type does not apply to --count-ops (the counts do not depend on it)\n", prog);
      return 1;
    }
    if (argc > 1) {
      std::fprintf(stderr, "%s: '%s' does not apply to --count-ops\n", prog, argv[1]);
      return 1;
    }
    return count_main(prog);
  }
  if (sorts_given || out_given) {
    std::fprintf(stderr, "%s: --sorts and --out only apply to --count-ops (use --benchmark_filter and "
                         "--benchmark_out)\n", prog);
    return 1;
  }

  switch (opts.value) {
  case value_kind::int_: register_all<int>(); break;
  case value_kind::string: register_all<std::string>(); break;
  case value_kind::big_pod: register_all<big_pod>(); break;
  }
  benchmark::Initialize(&argc, argv, print_help);
  if (benchmark::ReportUnrecognizedArguments(argc, argv)) return 1;
  benchmark::AddCustomContext("input", opts.input.text);
  benchmark::AddCustomContext("seed", std::to_string(opts.seed));
  benchmark::AddCustomContext("value_type", opts.value_text);
  benchmark::RunSpecifiedBenchmarks();
  benchmark::Shutdown();
  return 0;
}
