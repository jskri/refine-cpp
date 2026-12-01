#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/generators/catch_generators_range.hpp>

#include <algorithm>
#include <atomic>
#include <bit>
#include <cmath>
#include <cstddef>
#include <functional>
#include <iterator>
#include <numeric>
#include <random>
#include <thread>
#include <utility>
#include <vector>

#include <refine/merge_sort.hpp>

namespace {

using elem = std::pair<int, int>; // (key, position in the input): checks stability
using It = std::vector<elem>::iterator;

constexpr auto key_less = [](elem const& x, elem const& y) { return x.first < y.first; };

std::vector<elem> random_elems(std::size_t n, unsigned seed, int max) {
  std::mt19937 rng(seed);
  std::uniform_int_distribution<int> dist(0, max);
  std::vector<elem> v(n);
  for (std::size_t i = 0; i < n; ++i) v[i] = {dist(rng), static_cast<int>(i)};
  return v;
}

std::vector<elem> stable_sorted(std::vector<elem> v) {
  std::ranges::stable_sort(v, key_less);
  return v;
}

enum class variant { plain, left_buffer, hybrid, adaptive, stack };

// Buffer sizes for which a variant makes no in-place merge.
std::size_t full_buffer(variant s, std::size_t n) {
  return (s == variant::plain || s == variant::stack) ? n : n/2;
}

template<typename Less>
void sort_value(variant s, std::vector<elem>& a, std::vector<elem>& buf, Less less) {
  switch (s) {
    case variant::plain: rf::merge_sort(a, buf, less); break;
    case variant::left_buffer: rf::merge_sort_left_buffer(a, buf, less); break;
    case variant::hybrid: rf::merge_sort_hybrid(a, buf, less); break;
    case variant::adaptive: rf::merge_sort_adaptive(a, buf, less); break;
    case variant::stack: rf::merge_sort_stack(a, buf, less); break;
  }
}

template<typename... Ops>
void sort_indirect(variant s, std::vector<elem>& a, std::vector<elem>& buf, Ops... ops) {
  auto const b = a.begin(), e = a.end(), bb = buf.begin(), eb = buf.end();
  switch (s) {
    case variant::plain: rf::merge_sort_indirect(b, e, bb, eb, ops...); break;
    case variant::left_buffer: rf::merge_sort_left_buffer_indirect(b, e, bb, eb, ops...); break;
    case variant::hybrid: rf::merge_sort_hybrid_indirect(b, e, bb, eb, ops...); break;
    case variant::adaptive: rf::merge_sort_adaptive_indirect(b, e, bb, eb, ops...); break;
    case variant::stack: rf::merge_sort_stack_indirect(b, e, bb, eb, ops...); break;
  }
}

auto const all_variants = {variant::plain, variant::left_buffer, variant::hybrid, variant::adaptive, variant::stack};
auto const sizes = {0, 1, 2, 3, 31, 32, 33, 64, 100, 257, 1000};

// A comparison between two elements, identified by their key and input position.
struct cmp_event {
  elem x, y;
  bool operator==(cmp_event const&) const = default;
};

} // namespace

TEST_CASE("merge sorts sort stably, with any buffer size", "[merge]") {
  auto const s = GENERATE(values(all_variants));
  auto const n = static_cast<std::size_t>(GENERATE(values(sizes)));
  auto const max = GENERATE(3, 1000);
  auto const input = random_elems(n, 42, max);
  for (std::size_t bufsize : {std::size_t{0}, std::size_t{1}, full_buffer(s, n)/2, full_buffer(s, n), n}) {
    CAPTURE(static_cast<int>(s), n, max, bufsize);
    auto a = input;
    std::vector<elem> buf(bufsize);
    sort_value(s, a, buf, key_less);
    CHECK(a == stable_sorted(input));
    a = input;
    sort_indirect(s, a, buf, rf::make_iter_less<It>(key_less));
    CHECK(a == stable_sorted(input));
  }
}

TEST_CASE("indirect merge sorts make the comparisons of the value versions", "[merge]") {
  auto const s = GENERATE(values(all_variants));
  auto const n = static_cast<std::size_t>(GENERATE(values(sizes)));
  auto const input = random_elems(n, 7, 20);
  for (std::size_t bufsize : {std::size_t{0}, full_buffer(s, n)}) { // in place and buffered
    CAPTURE(static_cast<int>(s), n, bufsize);
    std::vector<cmp_event> expected, actual;
    auto a = input;
    std::vector<elem> buf(bufsize);
    sort_value(s, a, buf, [&](elem const& x, elem const& y) {
      expected.push_back({x, y});
      return key_less(x, y);
    });
    a = input;
    std::size_t moves = 0, swaps = 0, saves = 0, loads = 0;
    sort_indirect(s, a, buf,
      rf::overloads{
        [&](auto p, auto q) requires std::input_iterator<decltype(p)> {
          actual.push_back({*p, *q});
          return key_less(*p, *q);
        },
        [&](elem const& v, It q) {
          actual.push_back({v, *q});
          return key_less(v, *q);
        }
      },
      [&](auto p, auto q) { CHECK(p != q); ++moves; *p = std::move(*q); },
      [&](It p, It q) { CHECK(p != q); ++swaps; std::ranges::iter_swap(p, q); },
      [&](It p) { ++saves; return std::move(*p); },
      [&](It p, elem& v) { ++loads; *p = std::move(v); });
    CHECK(actual == expected);
    CHECK(a == stable_sorted(input));
    CHECK(saves == loads);
    if (bufsize == full_buffer(s, n)) CHECK(swaps == 0);
  }
}

TEST_CASE("merge_sort_adaptive makes N-1 comparisons on sorted input", "[merge]") {
  auto const n = static_cast<std::size_t>(GENERATE(values(sizes)));
  auto a = stable_sorted(random_elems(n, 1, 100));
  auto const expected = a;
  std::vector<elem> buf(n/2);
  std::size_t count = 0;
  rf::merge_sort_adaptive(a, buf, [&](elem const& x, elem const& y) { ++count; return key_less(x, y); });
  CHECK(a == expected);
  CHECK(count == (n == 0 ? 0 : n-1));
}

namespace {

// Operation counts of the indirect merge sorts. As in sort_bench --count-ops, saves and
// loads (moves to and from a temporary) are moves.
struct op_counts {
  std::size_t cmp = 0, move = 0, swap = 0;
};

op_counts count_ops(variant s, std::vector<elem> a, std::size_t bufsize) {
  op_counts c;
  std::vector<elem> buf(bufsize);
  auto const expected = stable_sorted(a);
  sort_indirect(s, a, buf,
    rf::overloads{
      [&](auto p, auto q) requires std::input_iterator<decltype(p)> { ++c.cmp; return key_less(*p, *q); },
      [&](elem const& v, It q) { ++c.cmp; return key_less(v, *q); }
    },
    [&](auto p, auto q) { ++c.move; *p = std::move(*q); },
    [&](It p, It q) { ++c.swap; std::ranges::iter_swap(p, q); },
    [&](It p) { ++c.move; return std::move(*p); },
    [&](It p, elem& v) { ++c.move; *p = std::move(v); });
  CHECK(a == expected);
  return c;
}

// Distinct keys: ties would change the counts.
std::vector<elem> with_keys(std::vector<int> const& keys) {
  std::vector<elem> v(keys.size());
  for (std::size_t i = 0; i < keys.size(); ++i) v[i] = {keys[i], static_cast<int>(i)};
  return v;
}

std::vector<int> iota_keys(std::size_t n) {
  std::vector<int> k(n);
  std::iota(k.begin(), k.end(), 0);
  return k;
}

// Arranges the sorted keys so that every merge of the top-down halving is as costly as
// possible: the left half gets the keys of odd rank, the right half those of even rank, so
// that the runs alternate (n-1 comparisons), and the greatest key of each merge of an even
// number of elements is in the left run (no right tail). Ranges of at most leaf_size elements
// are reversed instead (worst case of merge_insertion).
void worst_arrangement(std::vector<int> sorted, std::size_t leaf_size, std::vector<int>& out) {
  if (sorted.size() <= leaf_size) {
    out.insert(out.end(), sorted.rbegin(), sorted.rend());
    return;
  }
  std::vector<int> left, right;
  for (std::size_t i = 0; i < sorted.size(); ++i) (i % 2 == 1 ? left : right).push_back(sorted[i]);
  worst_arrangement(std::move(left), leaf_size, out);
  worst_arrangement(std::move(right), leaf_size, out);
}

std::vector<elem> worst_input(std::size_t n, std::size_t leaf_size) {
  std::vector<int> keys;
  worst_arrangement(iota_keys(n), leaf_size, keys);
  return with_keys(keys);
}

std::vector<elem> random_permutation(std::size_t n, unsigned seed) {
  auto keys = iota_keys(n);
  std::mt19937 rng(seed);
  std::ranges::shuffle(keys, rng);
  return with_keys(keys);
}

// α = Σ_{j<k} 1/(2^j+1), for N = 2^k (see the comment above the top-down merge sorts).
double alpha(std::size_t k) {
  double a = 0;
  for (std::size_t j = 0; j < k; ++j) a += 1.0 / (static_cast<double>(std::size_t{1} << j) + 1);
  return a;
}

} // namespace

TEST_CASE("merge sort operation counts match the formulas of merge_sort.hpp", "[merge][complexity]") {
  auto const k = static_cast<std::size_t>(GENERATE(range(1, 13)));
  std::size_t const n = std::size_t{1} << k;
  CAPTURE(n);
  auto const sorted = with_keys(iota_keys(n));
  auto reversed_keys = iota_keys(n);
  std::ranges::reverse(reversed_keys);
  auto const reversed = with_keys(reversed_keys);
  auto const worst = worst_input(n, 1);
  auto const worst_hybrid = worst_input(n, 16); // blocks of 16 reversed: merge_insertion below 32

  SECTION("merge_sort and merge_sort_stack") {
    auto const s = GENERATE(variant::plain, variant::stack);
    auto const best = count_ops(s, sorted, n);
    CHECK(best.cmp == n/2 * k);
    CHECK(best.move == n * k);
    auto const w = count_ops(s, worst, n);
    CHECK(w.cmp == n*k - n + 1);
    CHECK(w.move == 2*n*k - n + 1);
    CHECK(best.swap + w.swap == 0);
  }
  SECTION("merge_sort_left_buffer") {
    auto const best = count_ops(variant::left_buffer, sorted, n/2);
    CHECK(best.cmp == n/2 * k);
    CHECK(best.move == n * k);
    auto const w = count_ops(variant::left_buffer, worst, n/2);
    CHECK(w.cmp == n*k - n + 1);
    CHECK(2 * w.move == 3*n*k);
    CHECK(best.swap + w.swap == 0);
  }
  if (n >= 32) {
    SECTION("merge_sort_hybrid") {
      auto const best = count_ops(variant::hybrid, sorted, n/2);
      CHECK(best.cmp == n/2 * k);
      CHECK(best.move == n * (k-4));
      auto const w = count_ops(variant::hybrid, worst_hybrid, n/2);
      CHECK(2 * w.cmp == 2*n*k + 9*n + 2);  // N lg N + 4.5N + 1
      CHECK(2 * w.move == 3*n*k + 11*n);    // 1.5 N lg N + 5.5N
      CHECK(2 * count_ops(variant::hybrid, reversed, n/2).move == 3*n*k + 11*n);
      CHECK(best.swap + w.swap == 0);
    }
    SECTION("merge_sort_adaptive") {
      auto const best = count_ops(variant::adaptive, sorted, n/2);
      CHECK(best.cmp == n - 1);
      CHECK(best.move == 0);
      auto const w = count_ops(variant::adaptive, worst_hybrid, n/2);
      CHECK(2 * w.cmp == 2*n*k + 11*n);     // N lg N + 5.5N
      CHECK(2 * w.move == 3*n*k + 11*n);    // 1.5 N lg N + 5.5N
      CHECK(best.swap + w.swap == 0);
    }
  }
}

TEST_CASE("merge_sort worst-case comparisons for any N", "[merge][complexity]") {
  auto const n = static_cast<std::size_t>(GENERATE(range(1, 300)));
  CAPTURE(n);
  std::size_t const ceil_lg = static_cast<std::size_t>(std::bit_width(n - 1)); // ⌈lg n⌉
  std::size_t const formula = n*ceil_lg - (std::size_t{1} << ceil_lg) + 1;
  CHECK(count_ops(variant::plain, worst_input(n, 1), n).cmp == formula);
  // No input does worse: the merges of random inputs stay within the bound.
  CHECK(count_ops(variant::plain, random_permutation(n, 3), n).cmp <= formula);
}

TEST_CASE("merge sort average operation counts match the formulas of merge_sort.hpp", "[merge][complexity]") {
  std::size_t const k = 12, n = std::size_t{1} << k;
  int const runs = 20;
  double const nlg = static_cast<double>(n * k), dn = static_cast<double>(n), a = alpha(k);
  auto const s = GENERATE(values(all_variants));
  CAPTURE(static_cast<int>(s));
  double cmp = 0, move = 0;
  for (int r = 0; r < runs; ++r) {
    auto const c = count_ops(s, random_permutation(n, static_cast<unsigned>(100 + r)), full_buffer(s, n));
    cmp += static_cast<double>(c.cmp) / runs;
    move += static_cast<double>(c.move) / runs;
  }
  // Expected values in units of N, compared within 0.05N (the spread of the mean of 20
  // runs is about 0.01N).
  auto const per_n = [&](double x) { return (x - nlg) / dn; };
  auto const approx = [](double x, double expected) { return std::abs(x - expected) < 0.05; };
  switch (s) {
    case variant::plain:
    case variant::stack:
      CHECK(approx(per_n(cmp), -a));
      CHECK(approx((move - 2*nlg) / dn, -1.5*a));
      break;
    case variant::left_buffer:
      CHECK(approx(per_n(cmp), -a));
      CHECK(approx((move - 1.5*nlg) / dn, -a/2));
      break;
    case variant::hybrid:
      CHECK(approx(per_n(cmp), 41.0/32 + 103.0/90 - a));
      CHECK(approx((move - 1.5*nlg) / dn, 53.0/45 - a/2));
      break;
    case variant::adaptive:
      CHECK(approx(per_n(cmp), 1.82));
      CHECK(approx((move - 1.5*nlg) / dn, 53.0/45 - a/2));
      break;
  }
}

TEST_CASE("merge_insertion with an empty left run sorts the right run", "[merge]") {
  auto const n = static_cast<std::size_t>(GENERATE(values(sizes)));
  auto const input = random_elems(n, 11, 10);
  auto a = input;
  rf::merge_insertion(a.begin(), a.begin(), a.end(), key_less);
  CHECK(a == stable_sorted(input));
}

TEST_CASE("indirect merge sorts with default operations on elements that are iterators", "[merge]") {
  // The pointees decrease while the pointers increase: comparing the pointees instead of the
  // pointers would sort in reverse.
  std::size_t const n = 100;
  std::vector<int> storage(n);
  for (std::size_t i = 0; i < n; ++i) storage[i] = static_cast<int>(n - i);
  std::vector<int*> input;
  for (int& x : storage) input.push_back(&x);
  std::ranges::shuffle(input, std::mt19937(12));
  for (auto s : all_variants) {
    CAPTURE(static_cast<int>(s));
    auto a = input;
    std::vector<int*> buf(n);
    auto const b = a.begin(), e = a.end(), bb = buf.begin(), eb = buf.end();
    switch (s) {
      case variant::plain: rf::merge_sort_indirect(b, e, bb, eb); break;
      case variant::left_buffer: rf::merge_sort_left_buffer_indirect(b, e, bb, eb); break;
      case variant::hybrid: rf::merge_sort_hybrid_indirect(b, e, bb, eb); break;
      case variant::adaptive: rf::merge_sort_adaptive_indirect(b, e, bb, eb); break;
      case variant::stack: rf::merge_sort_stack_indirect(b, e, bb, eb); break;
    }
    CHECK(std::ranges::is_sorted(a));
  }
}

namespace {

enum class parallel { balanced, unbalanced };
auto const all_parallel = {parallel::balanced, parallel::unbalanced};

template<typename... Args>
void sort_parallel(parallel p, Args&&... args) {
  if (p == parallel::balanced) {
    rf::merge_sort_parallel(std::forward<Args>(args)...);
  } else {
    rf::merge_sort_parallel_unbalanced(std::forward<Args>(args)...);
  }
}

// Element whose moves are counted (copies are not), from any thread.
struct counted {
  int key = 0;
  int pos = 0;
  static inline std::atomic<std::size_t> moves = 0;
  counted() = default;
  counted(int k, int p) : key(k), pos(p) {}
  counted(counted const&) = default;
  counted& operator=(counted const&) = default;
  counted(counted&& o) noexcept : key(o.key), pos(o.pos) { ++moves; }
  counted& operator=(counted&& o) noexcept { key = o.key; pos = o.pos; ++moves; return *this; }
  ~counted() = default;
  bool operator==(counted const&) const = default;
};

} // namespace

TEST_CASE("parallel merge sorts sort stably", "[merge]") {
  auto const p = GENERATE(values(all_parallel));
  auto const n = static_cast<std::size_t>(GENERATE(values(sizes)));
  auto const input = random_elems(n, 3, 10);
  for (std::ptrdiff_t block : {std::ptrdiff_t{1}, std::ptrdiff_t{7}, std::max<std::ptrdiff_t>(std::ssize(input), 1)}) {
    CAPTURE(static_cast<int>(p), n, block);
    auto a = input;
    std::vector<elem> buf(n/2);
    sort_parallel(p, a, buf, key_less, block);
    CHECK(a == stable_sorted(input));
  }
}

TEST_CASE("parallel merge sorts with default less and block size", "[merge]") {
  // several default-size blocks plus a partial one, so parallel merges happen
  auto const p = GENERATE(values(all_parallel));
  CAPTURE(static_cast<int>(p));
  auto const n = static_cast<std::size_t>(5*rf::parallel_block_size + 123);
  auto const input = random_elems(n, 4, 1000);
  auto const expected = stable_sorted(input); // positions are distinct: same as std::less<> order
  std::vector<elem> buf(n/2);

  auto a = input;
  sort_parallel(p, a, buf);
  CHECK(a == expected);

  auto b = input;
  sort_parallel(p, b.begin(), b.end(), buf.begin(), buf.end());
  CHECK(b == expected);
}

TEST_CASE("parallel merge sorts with default less and small block size", "[merge]") {
  // block_size much smaller than n: a deep tree of parallel merges
  auto const p = GENERATE(values(all_parallel));
  CAPTURE(static_cast<int>(p));
  std::size_t const n = 10'000;
  std::ptrdiff_t const block = 64;
  auto const input = random_elems(n, 5, 100);
  auto const expected = stable_sorted(input);
  std::vector<elem> buf(n/2);

  auto a = input;
  sort_parallel(p, a, buf, std::less<>{}, block);
  CHECK(a == expected);

  auto b = input;
  sort_parallel(p, b.begin(), b.end(), buf.begin(), buf.end(), std::less<>{}, block);
  CHECK(b == expected);
}

TEST_CASE("merge_sort_parallel makes the comparisons and moves of merge_sort_adaptive", "[merge]") {
  // With a buffer of N/2 elements, no merge of merge_sort_parallel is done in place, whatever
  // the number of blocks. merge_sort_parallel_unbalanced does in-place merges unless the
  // number of blocks is a power of 2 and they are all full.
  std::ptrdiff_t const block = 100;
  auto const n = GENERATE(100, 137, 237, 300, 337, 1000, 1537);
  CAPTURE(n);
  std::mt19937 rng(9);
  std::uniform_int_distribution<int> dist(0, 50);
  std::vector<counted> input;
  for (int i = 0; i < n; ++i) input.emplace_back(dist(rng), i);
  auto expected = input;
  std::ranges::stable_sort(expected, {}, &counted::key);

  std::atomic<std::size_t> cmps = 0;
  auto const less = [&cmps](counted const& x, counted const& y) { ++cmps; return x.key < y.key; };
  auto const run = [&](auto sort) {
    auto a = input;
    std::vector<counted> buf(static_cast<std::size_t>(n/2));
    cmps = 0;
    counted::moves = 0;
    sort(a, buf);
    CHECK(a == expected);
    return std::pair{cmps.load(), counted::moves.load()};
  };
  auto const adaptive = run([&](auto& a, auto& buf) { rf::merge_sort_adaptive(a, buf, less); });
  auto const balanced = run([&](auto& a, auto& buf) { rf::merge_sort_parallel(a, buf, less, block); });
  auto const unbalanced = run([&](auto& a, auto& buf) { rf::merge_sort_parallel_unbalanced(a, buf, less, block); });
  CHECK(balanced == adaptive);
  // Shows that the check above detects in-place merges (the parallel sorts are sequential
  // with a single hardware thread).
  if (std::thread::hardware_concurrency() > 1 && (n == 137 || n == 237 || n == 300 || n == 337 || n == 1537)) {
    CHECK(unbalanced != adaptive);
  }
}
