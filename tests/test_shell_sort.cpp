#include <catch2/catch_template_test_macros.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/generators/catch_generators_range.hpp>

#include <algorithm>
#include <array>
#include <cstddef>
#include <deque>
#include <forward_list>
#include <functional>
#include <iterator>
#include <list>
#include <memory>
#include <numeric>
#include <random>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

#include <refine/insertion_sort.hpp>
#include <refine/shell_sort.hpp>

namespace {

constexpr auto swap_values = [](auto& x, auto& y) { std::ranges::swap(x, y); };

template<typename T> T make_value(int n) { return static_cast<T>(n); }
template<> std::string make_value<std::string>(int n) { return std::to_string(n); }

std::vector<int> random_ints(std::size_t n, unsigned seed, int max) {
  std::mt19937 rng(seed);
  std::uniform_int_distribution<int> dist(0, max);
  std::vector<int> v(n);
  std::ranges::generate(v, [&] { return dist(rng); });
  return v;
}

// empty, tiny, sorted, reversed, all equal, few distinct values, random
std::vector<std::vector<int>> input_shapes() {
  std::vector<std::vector<int>> shapes = {
    {}, {7}, {1, 2}, {2, 1}, {3, 3},
    {1, 2, 3, 4, 5, 6, 7, 8},
    {8, 7, 6, 5, 4, 3, 2, 1},
    {5, 5, 5, 5, 5, 5},
    {2, 1, 2, 1, 2, 1, 2, 1},
  };
  for (unsigned n = 0; n <= 32; ++n) {
    shapes.push_back(random_ints(n, n, 3));
    shapes.push_back(random_ints(n, 100 + n, 1000));
  }
  shapes.push_back(random_ints(1000, 42, 1'000'000));
  return shapes;
}

// Shell sort is not stable: the result must be sorted and a permutation of the input, but equivalent
// elements may be reordered.
template<typename Container, typename Less>
void check_sorted_permutation(Container const& c, std::vector<typename Container::value_type> const& input,
                              Less less) {
  CHECK(std::ranges::is_sorted(c, less));
  CHECK(std::ranges::is_permutation(c, input));
}

template<typename Container, typename Less>
void check_sort(Container c, Less less) {
  std::vector<typename Container::value_type> const input(c.begin(), c.end());
  rf::shell_sort_swap(c.begin(), c.end(), less);
  check_sorted_permutation(c, input, less);
}

template<typename Container>
Container to_container(std::vector<int> const& input) {
  Container c;
  for (int n : input) c.push_back(make_value<typename Container::value_type>(n));
  return c;
}

std::vector<int> sorted(std::vector<int> v, auto less) {
  std::ranges::sort(v, less);
  return v;
}

// An iterator that offers nothing but the bidirectional operations.
template<typename T>
class bidi_iterator {
  T* p = nullptr;
public:
  using iterator_concept = std::bidirectional_iterator_tag;
  using value_type = T;
  using difference_type = std::ptrdiff_t;
  bidi_iterator() = default;
  explicit bidi_iterator(T* p) : p(p) {}
  T& operator*() const { return *p; }
  bidi_iterator& operator++() { ++p; return *this; }
  bidi_iterator operator++(int) { auto t = *this; ++p; return t; }
  bidi_iterator& operator--() { --p; return *this; }
  bidi_iterator operator--(int) { auto t = *this; --p; return t; }
  friend bool operator==(bidi_iterator, bidi_iterator) = default;
};
static_assert(std::bidirectional_iterator<bidi_iterator<int>>);
static_assert(!std::random_access_iterator<bidi_iterator<int>>);

// Sentinel of a null-terminated character string: not a sized sentinel.
struct null_sentinel {
  friend bool operator==(char* p, null_sentinel) { return *p == '\0'; }
};
static_assert(std::sentinel_for<null_sentinel, char*>);
static_assert(!std::sized_sentinel_for<null_sentinel, char*>);

struct keyed {
  int key;
  int tag;
  friend bool operator==(keyed const&, keyed const&) = default;
};

struct no_default {
  explicit no_default(int v) : v(v) {}
  int v;
  friend bool operator==(no_default const&, no_default const&) = default;
};

bool int_less(int const& a, int const& b) { return a < b; }

struct mod_less {
  int k;
  bool operator()(int a, int b) const { return a % k < b % k; }
};

struct counting_less {
  std::size_t* count;
  bool operator()(int a, int b) const { ++*count; return a < b; }
};

struct observed;
using swap_observer = std::function<void(observed const&, observed const&)>;

// Element with its own swap, found by argument-dependent lookup, which reports each call to `*on_swap`.
struct observed {
  int v;
  swap_observer const* on_swap;
  friend bool operator<(observed const& a, observed const& b) { return a.v < b.v; }
  friend void swap(observed& a, observed& b) {
    (*a.on_swap)(a, b);
    std::swap(a.v, b.v);
  }
};

std::vector<observed> observe(std::vector<int> const& input, swap_observer const& on_swap) {
  std::vector<observed> v;
  for (int n : input) v.push_back({n, &on_swap});
  return v;
}

std::vector<int> values(std::vector<observed> const& v) {
  std::vector<int> result;
  for (observed const& x : v) result.push_back(x.v);
  return result;
}

// Move-only element without a default constructor. It counts its moves (constructions and assignments)
// in `*moves`, and clears `*ok` if it is compared or moved from while moved-from, or moved into itself.
struct move_counted {
  int v;
  std::size_t* moves;
  bool* ok;
  bool moved_from = false;

  move_counted(int v, std::size_t* moves, bool* ok) : v(v), moves(moves), ok(ok) {}
  move_counted(move_counted&& o) noexcept : v(o.v), moves(o.moves), ok(o.ok) { o.leave(); }
  move_counted& operator=(move_counted&& o) noexcept {
    if (this == &o) { *ok = false; return *this; }
    v = o.v;
    moves = o.moves;
    ok = o.ok;
    moved_from = false;
    o.leave();
    return *this;
  }
  void leave() {
    *ok = *ok && ! moved_from;
    moved_from = true;
    ++*moves;
  }
  friend bool operator<(move_counted const& a, move_counted const& b) {
    *a.ok = *a.ok && ! a.moved_from && ! b.moved_from;
    return a.v < b.v;
  }
};

std::vector<move_counted> move_counted_values(std::vector<int> const& input, std::size_t* moves, bool* ok) {
  std::vector<move_counted> v;
  v.reserve(input.size());
  for (int n : input) v.emplace_back(n, moves, ok);
  return v;
}

// A call to the comparator ('<'), the swapper ('s') or a move ('m'), with the positions of its
// arguments, or -1 for the temporary.
struct event {
  char kind;
  std::ptrdiff_t p;
  std::ptrdiff_t q;
  friend bool operator==(event const&, event const&) = default;
};

std::size_t count(std::vector<event> const& events, char kind) {
  return static_cast<std::size_t>(std::ranges::count(events, kind, &event::kind));
}

// The gaps used on a range of n elements, in decreasing order, computed independently of rf::compute_h:
// the largest Knuth gap g (1, 4, 13, 40, ...) such that g == 1 or the previous gap is below n/3, then
// the smaller Knuth gaps.
std::vector<std::ptrdiff_t> reference_gaps(std::ptrdiff_t n) {
  std::vector<std::ptrdiff_t> knuth = {1};
  while (knuth.back() < n) knuth.push_back(3 * knuth.back() + 1);
  std::vector<std::ptrdiff_t> gaps;
  for (std::ptrdiff_t g : knuth | std::views::reverse) {
    if (gaps.empty() && ! (g == 1 || (g - 1) / 3 < n / 3)) continue;
    gaps.push_back(g);
  }
  return gaps;
}

bool is_gap(std::ptrdiff_t n, std::ptrdiff_t d) { return std::ranges::contains(reference_gaps(n), d); }

// Straightforward shell sort by swaps on indices, recording its comparisons and swaps.
std::vector<event> reference_shell_sort_swap(std::vector<int>& v) {
  std::vector<event> events;
  auto const n = std::ssize(v);
  if (n == 0) return events;
  for (std::ptrdiff_t h : reference_gaps(n)) {
    for (std::ptrdiff_t i = h; i < n; ++i) {
      for (std::ptrdiff_t j = i; j >= h; j -= h) {
        events.push_back({'<', j, j - h});
        if (! (v[j] < v[j - h])) break;
        events.push_back({'s', j, j - h});
        std::swap(v[j], v[j - h]);
      }
    }
  }
  return events;
}

// Straightforward shell sort by moves on indices: the element at i is saved to a temporary, the greater
// elements at its left (by steps of h) are moved right by h, and the temporary is loaded into the hole.
std::vector<event> reference_shell_sort_move(std::vector<int>& v) {
  std::vector<event> events;
  auto const n = std::ssize(v);
  if (n == 0) return events;
  for (std::ptrdiff_t h : reference_gaps(n)) {
    for (std::ptrdiff_t i = h; i < n; ++i) {
      events.push_back({'<', i, i - h});
      if (! (v[i] < v[i - h])) continue;
      events.push_back({'m', -1, i});
      int const tmp = v[i];
      std::ptrdiff_t hole = i;
      while (true) {
        events.push_back({'m', hole, hole - h});
        v[hole] = v[hole - h];
        hole -= h;
        if (hole < h) break;
        events.push_back({'<', -1, hole - h});
        if (! (tmp < v[hole - h])) break;
      }
      events.push_back({'m', hole, -1});
      v[hole] = tmp;
    }
  }
  return events;
}

// Comparisons made on a sorted range of n elements: n-h for each gap h.
std::size_t sorted_comparisons(std::size_t n) {
  if (n == 0) return 0;
  std::size_t c = 0;
  for (auto h : reference_gaps(static_cast<std::ptrdiff_t>(n))) c += n - static_cast<std::size_t>(h);
  return c;
}

template<typename I, typename S = I>
constexpr bool iterators_sortable = requires(I b, S e) { rf::shell_sort_swap(b, e); };

template<typename R, typename... Args>
constexpr bool range_sortable = requires(R&& r, Args... args) {
  rf::shell_sort_swap(std::forward<R>(r), args...);
};

} // namespace

// compute_h

TEST_CASE("compute_h on known lengths", "[shell][compute_h]") {
  using row = std::pair<int, int>;
  auto const [len, h] = GENERATE(
    row{0, 1}, row{1, 1}, row{2, 1}, row{3, 1}, row{5, 1},
    row{6, 4}, row{14, 4},
    row{15, 13}, row{41, 13},
    row{42, 40}, row{122, 40},
    row{123, 121}, row{365, 121},
    row{366, 364}, row{1000, 364}, row{1094, 364}, row{1095, 1093});
  CAPTURE(len);
  CHECK(rf::compute_h(len) == h);
}

TEST_CASE("compute_h is the largest Knuth gap whose predecessor is below len/3", "[shell][compute_h]") {
  for (std::ptrdiff_t len = 0; len <= 3000; ++len) {
    CAPTURE(len);
    auto const h = rf::compute_h(len);
    std::ptrdiff_t g = 1;
    while (g < h) g = 3 * g + 1;
    CHECK(g == h);
    CHECK((h == 1 || (h - 1) / 3 < len / 3));
    CHECK_FALSE(h < len / 3);
    CHECK(h == reference_gaps(len).front());
  }
}

TEMPLATE_TEST_CASE("compute_h works on integral types", "[shell][compute_h]",
                   int, unsigned, short, std::size_t, std::ptrdiff_t) {
  STATIC_CHECK(std::same_as<decltype(rf::compute_h(TestType{})), TestType>);
  CHECK(rf::compute_h(TestType{0}) == TestType{1});
  CHECK(rf::compute_h(TestType{100}) == TestType{40});
  CHECK(rf::compute_h(TestType{1000}) == TestType{364});
}

// shell_sort_swap

TEMPLATE_PRODUCT_TEST_CASE("shell_sort_swap sorts standard containers",
                           "[shell]",
                           (std::vector, std::deque),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("shell_sort_swap makes the calls of a reference shell sort", "[shell]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<int> w = input;
  auto const expected = reference_shell_sort_swap(w);

  std::vector<event> actual;
  observed const* base = nullptr;
  swap_observer const record_swap = [&](observed const& x, observed const& y) {
    actual.push_back({'s', &x - base, &y - base});
  };
  std::vector<observed> v = observe(input, record_swap);
  base = v.data();
  rf::shell_sort_swap(v.begin(), v.end(), [&](observed const& x, observed const& y) {
    actual.push_back({'<', &x - base, &y - base});
    return x < y;
  });

  CHECK(actual == expected);
  CHECK(values(v) == w);
}

TEST_CASE("shell_sort_swap compares and swaps elements a gap apart", "[shell]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  auto const n = std::ssize(input);
  std::vector<observed> v;
  bool ok = true;
  auto check = [&](observed const& x, observed const& y) {
    observed const* first = v.data();
    observed const* last = v.data() + v.size();
    ok = ok && first <= &y && &x < last && is_gap(n, &x - &y);
  };
  swap_observer const checked_swap = check;
  v = observe(input, checked_swap);
  rf::shell_sort_swap(v.begin(), v.end(), [&](observed const& x, observed const& y) {
    check(x, y);
    return x < y;
  });
  CHECK(ok);
  CHECK(std::ranges::is_sorted(v, std::less<>{}));
}

TEST_CASE("shell_sort_swap comparison and swap counts", "[shell]") {
  std::size_t comparisons = 0;
  std::size_t swaps = 0;
  swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
  auto less = [&](observed const& a, observed const& b) { ++comparisons; return a < b; };
  auto sort = [&](std::vector<int>& v) {
    comparisons = swaps = 0;
    std::vector<observed> w = observe(v, counting_swap);
    rf::shell_sort_swap(w.begin(), w.end(), less);
    v = values(w);
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 5, 6, 10, 100, 1000);
  CAPTURE(n);

  SECTION("sorted input: sum of N-h comparisons over the gaps, no swaps") {
    std::vector<int> v(n);
    std::iota(v.begin(), v.end(), 0);
    sort(v);
    CHECK(comparisons == sorted_comparisons(n));
    CHECK(swaps == 0);
  }
  SECTION("reversed and random inputs: the counts of the reference") {
    std::vector<int> v(n);
    SECTION("reversed") { std::iota(v.rbegin(), v.rend(), 0); }
    SECTION("random") { v = random_ints(n, 3, 10); }
    std::vector<int> w = v;
    auto const events = reference_shell_sort_swap(w);
    sort(v);
    CHECK(comparisons == count(events, '<'));
    CHECK(swaps == count(events, 's'));
    CHECK(v == w);
  }
}

TEST_CASE("shell_sort_swap makes fewer comparisons than insertion sort on large inputs", "[shell]") {
  std::vector<int> v(1000);
  std::iota(v.rbegin(), v.rend(), 0);
  std::vector<int> w = v;
  std::size_t shell = 0;
  std::size_t insertion = 0;
  rf::shell_sort_swap(v, counting_less{&shell});
  rf::insertion_sort_swap(w.begin(), w.end(), counting_less{&insertion});
  CHECK(v == w);
  CHECK(insertion == 1000 * 999 / 2);
  CHECK(shell * 10 < insertion);
}

TEST_CASE("shell_sort_swap is not stable", "[shell]") {
  // Shell sort exchanges elements a gap apart, jumping over equivalent elements in between.
  std::size_t unstable = 0;
  for (auto const& input : input_shapes()) {
    CAPTURE(input);
    std::vector<keyed> v;
    for (int i = 0; int n : input) v.push_back({n % 5, i++});
    std::vector<keyed> const original = v;
    auto by_key = [](keyed const& a, keyed const& b) { return a.key < b.key; };
    rf::shell_sort_swap(v, by_key);
    check_sorted_permutation(v, original, by_key);
    std::vector<keyed> stable = original;
    std::ranges::stable_sort(stable, by_key);
    unstable += v != stable;
  }
  CHECK(unstable > 0);
}

TEST_CASE("shell_sort_swap works with other iterator kinds", "[shell]") {
  SECTION("C array via pointers") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::shell_sort_swap(std::begin(a), std::end(a), std::less<>{});
    CHECK(std::ranges::equal(a, std::array{0, 1, 1, 3, 5, 7, 9}));
  }
  SECTION("std::array") {
    auto const seed = GENERATE(range(0u, 20u));
    std::array<int, 20> a;
    std::ranges::copy(random_ints(a.size(), seed, 5), a.begin());
    check_sort(a, std::less<>{});
  }
  SECTION("reverse iterators sort in descending order") {
    std::vector<int> v = random_ints(50, 1, 20);
    rf::shell_sort_swap(v.rbegin(), v.rend(), std::less<>{});
    CHECK(std::ranges::is_sorted(v, std::greater<>{}));
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    // std::ranges::iter_swap exchanges the bits, not the proxies
    rf::shell_sort_swap(v.begin(), v.end());
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

TEST_CASE("shell_sort_swap handles value types with restrictions", "[shell]") {
  SECTION("move-only") {
    std::vector<std::unique_ptr<int>> v;
    for (int n : random_ints(30, 7, 100)) v.push_back(std::make_unique<int>(n));
    auto less = [](auto const& a, auto const& b) { return *a < *b; };
    rf::shell_sort_swap(v.begin(), v.end(), less);
    CHECK(std::ranges::is_sorted(v, less));
    CHECK(std::ranges::none_of(v, [](auto const& p) { return p == nullptr; }));
  }
  SECTION("not default-constructible") {
    std::vector<no_default> v;
    for (int n : random_ints(30, 8, 100)) v.emplace_back(n);
    check_sort(v, [](no_default const& a, no_default const& b) { return a.v < b.v; });
  }
}

TEST_CASE("shell_sort_swap accepts different comparators", "[shell]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  SECTION("std::less<int>") { check_sort(input, std::less<int>{}); }
  SECTION("std::greater<>") { check_sort(input, std::greater<>{}); }
  SECTION("std::ranges::less") { check_sort(input, std::ranges::less{}); }
  SECTION("lambda") { check_sort(input, [](int a, int b) { return a > b; }); }
  SECTION("function pointer") { check_sort(input, &int_less); }
  SECTION("stateful functor") { check_sort(input, mod_less{7}); }
}

TEST_CASE("shell_sort_swap accepts mutable function objects", "[shell]") {
  std::vector<int> v = random_ints(30, 12, 100);
  auto const expected = sorted(v, std::less<>{});
  std::size_t n = 0;
  auto less = [n](int a, int b) mutable { ++n; return a < b; };
  SECTION("iterator version") { rf::shell_sort_swap(v.begin(), v.end(), less); }
  SECTION("range version") { rf::shell_sort_swap(v, less); }
  CHECK(v == expected);
}

TEST_CASE("shell_sort_swap leaves elements outside the range untouched", "[shell]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::shell_sort_swap(b, e, std::less<>{});
  CHECK(std::ranges::is_sorted(b, e));
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("shell_sort_swap uses the swap found by argument-dependent lookup", "[shell][defaults]") {
  std::size_t swaps = 0;
  swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
  std::vector<int> const input = random_ints(30, 11, 100);
  std::vector<int> w = input;
  auto const events = reference_shell_sort_swap(w);
  std::vector<observed> v = observe(input, counting_swap);
  rf::shell_sort_swap(v.begin(), v.end());
  CHECK(values(v) == w);
  CHECK(swaps == count(events, 's'));
}

TEST_CASE("shell_sort_swap with a sized sentinel", "[shell][sentinel]") {
  std::vector<int> const input = random_ints(20, 13, 100);
  auto const n = GENERATE(0, 1, 2, 6, 10, 20);
  CAPTURE(n);
  std::vector<int> expected = input;
  std::sort(expected.begin(), expected.begin() + n);
  SECTION("counted iterator over a vector") {
    std::vector<int> v = input;
    rf::shell_sort_swap(std::counted_iterator(v.begin(), n), std::default_sentinel);
    CHECK(v == expected);
  }
  SECTION("counted iterator over a deque") {
    std::deque<int> d(input.begin(), input.end());
    rf::shell_sort_swap(std::counted_iterator(d.begin(), n), std::default_sentinel, std::less<>{});
    CHECK(std::ranges::equal(d, expected));
  }
  SECTION("elements past the sentinel are neither compared nor swapped") {
    char buf[] = {'c', 'b', 'a', 'z', 'y'};
    std::size_t comparisons = 0;
    auto less = [&](char a, char b) { ++comparisons; return a < b; };
    rf::shell_sort_swap(std::counted_iterator(+buf, 3), std::default_sentinel, less);
    CHECK(std::string_view(buf, 5) == "abczy");
    CHECK(comparisons == 3);
  }
}

TEMPLATE_PRODUCT_TEST_CASE("shell_sort_swap range version sorts standard containers",
                           "[shell][range]",
                           (std::vector, std::deque),
                           (int, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  auto c = to_container<TestType>(input);
  std::vector<typename TestType::value_type> expected(c.begin(), c.end());

  SECTION("default comparator") {
    std::ranges::sort(expected, std::less<>{});
    rf::shell_sort_swap(c);
  }
  SECTION("custom comparator") {
    std::ranges::sort(expected, std::greater<>{});
    rf::shell_sort_swap(c, std::greater<>{});
  }
  CHECK(std::ranges::equal(c, expected));
}

TEST_CASE("shell_sort_swap range version on other ranges", "[shell][range]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  std::vector<int> v = input;

  SECTION("C array") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::shell_sort_swap(a);
    CHECK(std::ranges::equal(a, std::array{0, 1, 1, 3, 5, 7, 9}));
  }
  SECTION("std::array") {
    std::array<int, 7> a = {5, 3, 9, 1, 1, 0, 7};
    rf::shell_sort_swap(a);
    CHECK(a == std::array{0, 1, 1, 3, 5, 7, 9});
  }
  SECTION("reverse view sorts in descending order") {
    rf::shell_sort_swap(v | std::views::reverse);
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("take view sorts a prefix") {
    rf::shell_sort_swap(std::views::take(v, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(v == expected);
  }
  SECTION("drop view sorts a suffix") {
    rf::shell_sort_swap(std::views::drop(v, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin() + 10, expected.end());
    CHECK(v == expected);
  }
  SECTION("std::span") {
    rf::shell_sort_swap(std::span(v).subspan(5, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin() + 5, expected.begin() + 15);
    CHECK(v == expected);
  }
  SECTION("subrange") {
    rf::shell_sort_swap(std::ranges::subrange(v.begin(), v.end()), std::greater<>{});
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("subrange with a sized sentinel") {
    rf::shell_sort_swap(std::ranges::subrange(std::counted_iterator(v.begin(), 10), std::default_sentinel));
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(v == expected);
  }
  SECTION("counted view over a deque") {
    std::deque<int> d(input.begin(), input.end());
    rf::shell_sort_swap(std::views::counted(d.begin(), 10));
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(std::ranges::equal(d, expected));
  }
  SECTION("temporary container") {
    // the result is lost, but the call is valid and must sort
    std::size_t swaps = 0;
    swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
    rf::shell_sort_swap(observe(input, counting_swap));
    std::vector<int> w = input;
    CHECK(swaps == count(reference_shell_sort_swap(w), 's'));
  }
}

TEST_CASE("shell_sort_swap iterator version constraints", "[shell]") {
  STATIC_CHECK(iterators_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(iterators_sortable<std::deque<int>::iterator>);
  STATIC_CHECK(iterators_sortable<int*>);
  STATIC_CHECK(iterators_sortable<std::vector<bool>::iterator>);
  STATIC_CHECK(iterators_sortable<std::counted_iterator<int*>, std::default_sentinel_t>);
  // random access iterators are needed
  STATIC_CHECK_FALSE(iterators_sortable<std::list<int>::iterator>);
  STATIC_CHECK_FALSE(iterators_sortable<std::forward_list<int>::iterator>);
  STATIC_CHECK_FALSE(iterators_sortable<bidi_iterator<int>>);
  // the sentinel must be sized
  STATIC_CHECK_FALSE(iterators_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(iterators_sortable<std::counted_iterator<std::list<int>::iterator>, std::default_sentinel_t>);
  // elements not writable
  STATIC_CHECK_FALSE(iterators_sortable<std::vector<int>::const_iterator>);
  STATIC_CHECK_FALSE(iterators_sortable<int const*>);
  STATIC_CHECK_FALSE(iterators_sortable<std::ranges::iterator_t<std::ranges::iota_view<int, int>>>);
}

TEST_CASE("shell_sort_swap range version constraints", "[shell][range]") {
  STATIC_CHECK(range_sortable<std::vector<int>&>);
  STATIC_CHECK(range_sortable<std::vector<int>>);
  STATIC_CHECK(range_sortable<std::deque<int>&>);
  STATIC_CHECK(range_sortable<int (&)[3]>);
  STATIC_CHECK(range_sortable<std::vector<int>&, std::greater<>>);
  STATIC_CHECK(range_sortable<std::span<int>>);
  STATIC_CHECK(range_sortable<std::ranges::subrange<std::counted_iterator<int*>, std::default_sentinel_t>>);
  STATIC_CHECK_FALSE(range_sortable<std::list<int>&>);
  STATIC_CHECK_FALSE(range_sortable<std::forward_list<int>&>);
  STATIC_CHECK_FALSE(range_sortable<std::ranges::subrange<char*, null_sentinel>>);
  STATIC_CHECK_FALSE(range_sortable<int>);
  // no operator< for the default comparator
  STATIC_CHECK_FALSE(range_sortable<std::vector<no_default>&>);
  // comparator not applicable to the elements
  STATIC_CHECK_FALSE(range_sortable<std::vector<int>&, std::less<std::string>>);
  // elements not writable
  STATIC_CHECK_FALSE(range_sortable<std::vector<int> const&>);
  STATIC_CHECK_FALSE(range_sortable<std::span<int const>>);
  // elements are prvalues: sorting would silently do nothing
  STATIC_CHECK_FALSE(range_sortable<std::ranges::iota_view<int, int>>);
  STATIC_CHECK_FALSE(range_sortable<decltype(std::views::iota(0, 5) | std::views::reverse)>);
}

// Indirect version.

namespace {

constexpr auto iter_less = [](auto p, auto q) -> decltype(*p < *q) { return *p < *q; };
constexpr auto iter_swap = [](auto p, auto q) -> decltype(std::ranges::iter_swap(p, q)) {
  std::ranges::iter_swap(p, q);
};

template<typename Container, typename Less>
void check_sort_indirect(Container c, Less less) {
  std::vector<typename Container::value_type> const input(c.begin(), c.end());
  rf::shell_sort_swap_indirect(c.begin(), c.end(), [&](auto p, auto q) { return less(*p, *q); }, iter_swap);
  check_sorted_permutation(c, input, less);
}

template<typename I, typename S = I, typename Less = decltype(iter_less), typename Swap = decltype(iter_swap)>
constexpr bool indirect_sortable = requires(I b, S e, Less less, Swap swap) {
  rf::shell_sort_swap_indirect(b, e, less, swap);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("shell_sort_swap_indirect sorts standard containers",
                           "[shell][indirect]",
                           (std::vector, std::deque),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort_indirect(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("shell_sort_swap_indirect makes the calls of a reference shell sort", "[shell][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<int> expected_values = input;
  auto const expected = reference_shell_sort_swap(expected_values);

  std::vector<int> w = input;
  std::vector<event> actual;
  auto const b = w.begin();
  rf::shell_sort_swap_indirect(w.begin(), w.end(),
    [&](auto p, auto q) { actual.push_back({'<', p - b, q - b}); return *p < *q; },
    [&](auto p, auto q) { actual.push_back({'s', p - b, q - b}); std::ranges::iter_swap(p, q); });

  CHECK(actual == expected);
  CHECK(w == expected_values);
}

TEST_CASE("shell_sort_swap_indirect default function objects", "[shell][indirect][defaults]") {
  std::vector<int> const input = random_ints(50, 19, 100);
  std::vector<int> v = input;
  SECTION("iterator version") { rf::shell_sort_swap_indirect(v.begin(), v.end()); }
  SECTION("range version") { rf::shell_sort_swap_indirect(v); }
  SECTION("custom comparator, default swapper") {
    rf::shell_sort_swap_indirect(v | std::views::reverse, [](auto p, auto q) { return *p > *q; });
  }
  CHECK(v == sorted(input, std::less<>{}));
}

TEST_CASE("shell_sort_swap_indirect leaves elements outside the range untouched", "[shell][indirect]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::shell_sort_swap_indirect(b, e, iter_less, iter_swap);
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("shell_sort_swap_indirect works with other iterator kinds", "[shell][indirect]") {
  std::vector<int> const input = random_ints(30, 11, 50);
  std::vector<int> expected = input;
  std::ranges::sort(expected);
  SECTION("raw pointers") {
    int a[30];
    std::ranges::copy(input, a);
    rf::shell_sort_swap_indirect(std::begin(a), std::end(a), iter_less, iter_swap);
    CHECK(std::ranges::equal(a, expected));
  }
  SECTION("reverse iterators") {
    std::vector<int> v = input;
    rf::shell_sort_swap_indirect(v.rbegin(), v.rend(), iter_less, iter_swap);
    CHECK(std::ranges::equal(v | std::views::reverse, expected));
  }
  SECTION("counted iterator") {
    std::vector<int> v = input;
    rf::shell_sort_swap_indirect(std::counted_iterator(v.begin(), 30), std::default_sentinel, iter_less, iter_swap);
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    rf::shell_sort_swap_indirect(v.begin(), v.end(), iter_less, iter_swap);
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

// The positions given to the comparator and swapper let them act on other sequences than [b, e).
TEST_CASE("shell_sort_swap_indirect sorts parallel sequences", "[shell][indirect]") {
  std::vector<int> keys = random_ints(30, 17, 10);
  std::vector<std::string> values;
  for (int k : keys) values.push_back(std::to_string(k));
  std::vector<std::size_t> positions(keys.size());
  std::iota(positions.begin(), positions.end(), 0);

  std::vector<int> expected_keys = keys;
  std::ranges::sort(expected_keys);

  // Sort `positions`, an index range, by comparing and swapping `keys` and `values`.
  auto const b = positions.begin();
  rf::shell_sort_swap_indirect(positions,
    [&](auto p, auto q) { return keys[p - b] < keys[q - b]; },
    [&](auto p, auto q) {
      std::swap(keys[p - b], keys[q - b]);
      std::swap(values[p - b], values[q - b]);
    });

  CHECK(keys == expected_keys);
  for (std::size_t i = 0; i < keys.size(); ++i) CHECK(values[i] == std::to_string(keys[i]));
}

TEST_CASE("shell_sort_swap_indirect accepts mutable function objects", "[shell][indirect]") {
  std::vector<int> v = random_ints(20, 7, 100);
  auto less = [n = 0](auto p, auto q) mutable { ++n; return *p < *q; };
  auto swap = [n = 0](auto p, auto q) mutable { ++n; std::ranges::iter_swap(p, q); };
  rf::shell_sort_swap_indirect(v.begin(), v.end(), less, swap);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("shell_sort_swap_indirect constraints", "[shell][indirect]") {
  STATIC_CHECK(indirect_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(indirect_sortable<std::deque<int>::iterator>);
  STATIC_CHECK(indirect_sortable<std::counted_iterator<int*>, std::default_sentinel_t>);
  STATIC_CHECK_FALSE(indirect_sortable<std::list<int>::iterator>);
  STATIC_CHECK_FALSE(indirect_sortable<bidi_iterator<int>>);
  STATIC_CHECK_FALSE(indirect_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(indirect_sortable<std::vector<int>::const_iterator>);
  STATIC_CHECK_FALSE(indirect_sortable<int const*>);
  STATIC_CHECK_FALSE(indirect_sortable<std::ranges::iterator_t<std::ranges::iota_view<int, int>>>);
  // comparator and swapper take iterators, not elements
  using I = std::vector<int>::iterator;
  STATIC_CHECK_FALSE(indirect_sortable<I, I, decltype(&int_less), decltype(iter_swap)>);
  STATIC_CHECK_FALSE(indirect_sortable<I, I, decltype(iter_less), decltype(swap_values)>);
}

// Move version.

namespace {

template<typename Container, typename Less>
void check_sort_move(Container c, Less less) {
  std::vector<typename Container::value_type> const input(c.begin(), c.end());
  rf::shell_sort_move(c.begin(), c.end(), less);
  check_sorted_permutation(c, input, less);
}

template<typename I, typename S = I>
constexpr bool move_sortable = requires(I b, S e) { rf::shell_sort_move(b, e); };

template<typename R, typename... Args>
constexpr bool range_move_sortable = requires(R&& r, Args... args) {
  rf::shell_sort_move(std::forward<R>(r), args...);
};

struct trace;

// Element whose comparisons and moves are recorded in `*t`.
struct traced {
  int v;
  trace* t;
  traced(int v, trace* t) : v(v), t(t) {}
  traced(traced&& o) noexcept;
  traced& operator=(traced&& o) noexcept;
  friend bool operator<(traced const& a, traced const& b);
};

// Records the comparisons ('<') and moves ('m') of `traced` elements as events, with the positions of the
// elements in `elems`, or -1 for an element outside (the temporary).
struct trace {
  std::vector<event> events;
  std::span<traced const> elems;
  std::ptrdiff_t pos(traced const* p) const {
    std::less<> lt;
    if (lt(p, elems.data()) || ! lt(p, elems.data() + elems.size())) return -1;
    return p - elems.data();
  }
};

traced::traced(traced&& o) noexcept : v(o.v), t(o.t) { t->events.push_back({'m', t->pos(this), t->pos(&o)}); }

traced& traced::operator=(traced&& o) noexcept {
  v = o.v;
  t = o.t;
  t->events.push_back({'m', t->pos(this), t->pos(&o)});
  return *this;
}

bool operator<(traced const& a, traced const& b) {
  a.t->events.push_back({'<', a.t->pos(&a), a.t->pos(&b)});
  return a.v < b.v;
}

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("shell_sort_move sorts standard containers",
                           "[shell][move]",
                           (std::vector, std::deque),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort_move(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("shell_sort_move makes the calls of a reference shell sort", "[shell][move]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<int> expected_values = input;
  auto const expected = reference_shell_sort_move(expected_values);

  trace t;
  std::vector<traced> v;
  v.reserve(input.size());
  for (int n : input) v.emplace_back(n, &t);
  t.elems = v;
  rf::shell_sort_move(v.begin(), v.end());

  CHECK(t.events == expected);
  std::vector<int> actual_values;
  for (traced const& x : v) actual_values.push_back(x.v);
  CHECK(actual_values == expected_values);
}

TEST_CASE("shell_sort_move works with other iterator kinds", "[shell][move]") {
  SECTION("C array via pointers") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::shell_sort_move(std::begin(a), std::end(a), std::less<>{});
    CHECK(std::ranges::equal(a, std::array{0, 1, 1, 3, 5, 7, 9}));
  }
  SECTION("reverse iterators sort in descending order") {
    std::vector<int> v = random_ints(50, 1, 20);
    rf::shell_sort_move(v.rbegin(), v.rend(), std::less<>{});
    CHECK(std::ranges::is_sorted(v, std::greater<>{}));
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    rf::shell_sort_move(v.begin(), v.end());
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

TEST_CASE("shell_sort_move handles value types with restrictions", "[shell][move]") {
  SECTION("move-only") {
    std::vector<std::unique_ptr<int>> v;
    for (int n : random_ints(30, 7, 100)) v.push_back(std::make_unique<int>(n));
    auto less = [](auto const& a, auto const& b) { return *a < *b; };
    rf::shell_sort_move(v.begin(), v.end(), less);
    CHECK(std::ranges::is_sorted(v, less));
    CHECK(std::ranges::none_of(v, [](auto const& p) { return p == nullptr; }));
  }
  SECTION("not default-constructible") {
    std::vector<no_default> v;
    for (int n : random_ints(30, 8, 100)) v.emplace_back(n);
    check_sort_move(v, [](no_default const& a, no_default const& b) { return a.v < b.v; });
  }
}

TEST_CASE("shell_sort_move accepts different comparators", "[shell][move]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  SECTION("std::greater<>") { check_sort_move(input, std::greater<>{}); }
  SECTION("function pointer") { check_sort_move(input, &int_less); }
  SECTION("stateful functor") { check_sort_move(input, mod_less{7}); }
  SECTION("keyed elements") {
    std::vector<keyed> v;
    for (int i = 0; int n : input) v.push_back({n % 5, i++});
    check_sort_move(v, [](keyed const& a, keyed const& b) { return a.key < b.key; });
  }
}

TEST_CASE("shell_sort_move comparison and move counts", "[shell][move]") {
  std::size_t comparisons = 0;
  std::size_t moves = 0;
  bool ok = true;
  auto less = [&](move_counted const& a, move_counted const& b) { ++comparisons; return a < b; };
  auto sort = [&](std::vector<int>& v) {
    std::vector<move_counted> w = move_counted_values(v, &moves, &ok);
    comparisons = moves = 0;
    rf::shell_sort_move(w.begin(), w.end(), less);
    std::ranges::transform(w, v.begin(), &move_counted::v);
    CHECK(ok);
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 3, 6, 10, 100, 1000);
  CAPTURE(n);

  SECTION("sorted input: sum of N-h comparisons over the gaps, no moves") {
    std::vector<int> v(n);
    std::iota(v.begin(), v.end(), 0);
    sort(v);
    CHECK(comparisons == sorted_comparisons(n));
    CHECK(moves == 0);
  }
  SECTION("reversed and random inputs: the counts of the reference, the comparisons of shell_sort_swap") {
    std::vector<int> v(n);
    SECTION("reversed") { std::iota(v.rbegin(), v.rend(), 0); }
    SECTION("random") { v = random_ints(n, 3, 10); }
    std::vector<int> w = v;
    auto const events = reference_shell_sort_move(w);
    std::vector<int> x = v;
    std::size_t swap_comparisons = 0;
    rf::shell_sort_swap(x, counting_less{&swap_comparisons});
    sort(v);
    CHECK(comparisons == count(events, '<'));
    CHECK(comparisons == swap_comparisons);
    CHECK(moves == count(events, 'm'));
    CHECK(v == w);
    CHECK(v == x);
  }
}

TEST_CASE("shell_sort_move never compares or moves from a moved-from element", "[shell][move]") {
  std::size_t moves = 0;
  bool ok = true;
  std::vector<move_counted> v = move_counted_values(random_ints(200, 7, 20), &moves, &ok);
  rf::shell_sort_move(v.begin(), v.end());
  CHECK(ok);
  CHECK(std::ranges::none_of(v, &move_counted::moved_from));
  CHECK(std::ranges::is_sorted(v, std::less<>{}));
}

TEST_CASE("shell_sort_move leaves elements outside the range untouched", "[shell][move]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::shell_sort_move(b, e, std::less<>{});
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("shell_sort_move default arguments, sentinels and range version", "[shell][move][defaults]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  std::vector<int> v = input;
  SECTION("default comparator") {
    rf::shell_sort_move(v.begin(), v.end());
    CHECK(v == sorted(input, std::less<>{}));
  }
  SECTION("custom comparator") {
    rf::shell_sort_move(v.begin(), v.end(), std::greater<>{});
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("counted iterator") {
    rf::shell_sort_move(std::counted_iterator(v.begin(), 10), std::default_sentinel);
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(v == expected);
  }
  SECTION("range version") {
    rf::shell_sort_move(v);
    CHECK(v == sorted(input, std::less<>{}));
  }
  SECTION("range version on a view") {
    rf::shell_sort_move(v | std::views::reverse, std::less<>{});
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("range version on a deque") {
    std::deque<int> d(input.begin(), input.end());
    rf::shell_sort_move(d, std::greater<>{});
    CHECK(std::ranges::equal(d, sorted(input, std::greater<>{})));
  }
  SECTION("range version on a mutable function object") {
    std::size_t n = 0;
    rf::shell_sort_move(v, [n](int a, int b) mutable { ++n; return a < b; });
    CHECK(v == sorted(input, std::less<>{}));
  }
}

TEST_CASE("shell_sort_move constraints", "[shell][move]") {
  STATIC_CHECK(move_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(move_sortable<std::deque<int>::iterator>);
  STATIC_CHECK(move_sortable<std::counted_iterator<int*>, std::default_sentinel_t>);
  STATIC_CHECK(move_sortable<std::vector<std::unique_ptr<int>>::iterator>);
  // the temporary is move constructed, so no default constructor is needed
  STATIC_CHECK(move_sortable<std::vector<move_counted>::iterator>);
  STATIC_CHECK(move_sortable<std::vector<bool>::iterator>);
  STATIC_CHECK_FALSE(move_sortable<std::list<int>::iterator>);
  STATIC_CHECK_FALSE(move_sortable<std::forward_list<int>::iterator>);
  STATIC_CHECK_FALSE(move_sortable<bidi_iterator<int>>);
  STATIC_CHECK_FALSE(move_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(move_sortable<std::vector<int>::const_iterator>);
  STATIC_CHECK_FALSE(move_sortable<std::ranges::iterator_t<std::ranges::iota_view<int, int>>>);

  STATIC_CHECK(range_move_sortable<std::vector<int>&>);
  STATIC_CHECK(range_move_sortable<std::vector<int>>);
  STATIC_CHECK(range_move_sortable<std::vector<int>&, std::greater<>>);
  STATIC_CHECK_FALSE(range_move_sortable<std::list<int>&>);
  STATIC_CHECK_FALSE(range_move_sortable<std::forward_list<int>&>);
  STATIC_CHECK_FALSE(range_move_sortable<std::vector<int> const&>);
  STATIC_CHECK_FALSE(range_move_sortable<std::vector<int>&, std::less<std::string>>);
  STATIC_CHECK_FALSE(range_move_sortable<std::ranges::iota_view<int, int>>);
}

// Indirect move version.

namespace {

// The element at an iterator, or the temporary itself.
template<typename T>
decltype(auto) elem(T const& x) {
  if constexpr (std::input_or_output_iterator<T>) return *x;
  else return (x);
}

constexpr auto iter_or_value_less = [](auto const& x, auto q) -> decltype(elem(x) < *q) {
  return elem(x) < *q;
};
constexpr auto iter_move_to = [](auto p, auto q) -> decltype(void(*p = std::ranges::iter_move(q))) {
  *p = std::ranges::iter_move(q);
};
constexpr auto iter_save = [](auto p) -> std::iter_value_t<decltype(p)> { return std::ranges::iter_move(p); };
constexpr auto iter_load = [](auto p, auto& v) -> decltype(void(*p = std::move(v))) { *p = std::move(v); };

template<typename I, typename S>
void sort_move_indirect(I b, S e) {
  rf::shell_sort_move_indirect(b, e, iter_or_value_less, iter_move_to, iter_save, iter_load);
}

template<typename Container, typename Less>
void check_sort_move_indirect(Container c, Less less) {
  std::vector<typename Container::value_type> const input(c.begin(), c.end());
  rf::shell_sort_move_indirect(c.begin(), c.end(),
    [&](auto const& x, auto q) { return less(elem(x), *q); }, iter_move_to, iter_save, iter_load);
  check_sorted_permutation(c, input, less);
}

template<typename I, typename S = I,
         typename Less = decltype(iter_or_value_less), typename Move = decltype(iter_move_to),
         typename Save = decltype(iter_save), typename Load = decltype(iter_load)>
constexpr bool move_indirect_sortable = requires(I b, S e, Less less, Move move, Save save, Load load) {
  rf::shell_sort_move_indirect(b, e, less, move, save, load);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("shell_sort_move_indirect sorts standard containers",
                           "[shell][move][indirect]",
                           (std::vector, std::deque),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort_move_indirect(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("shell_sort_move_indirect makes the calls of a reference shell sort", "[shell][move][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<int> expected_values = input;
  auto const expected = reference_shell_sort_move(expected_values);

  std::vector<int> w = input;
  std::vector<event> actual;
  auto const b = w.begin();
  auto pos = [&](auto const& x) -> std::ptrdiff_t {
    if constexpr (std::input_or_output_iterator<std::remove_cvref_t<decltype(x)>>) return x - b;
    else return -1;
  };
  rf::shell_sort_move_indirect(w.begin(), w.end(),
    [&](auto const& x, auto q) { actual.push_back({'<', pos(x), q - b}); return elem(x) < *q; },
    [&](auto p, auto q) { actual.push_back({'m', p - b, q - b}); *p = std::move(*q); },
    [&](auto p) { actual.push_back({'m', -1, p - b}); return std::move(*p); },
    [&](auto p, int& x) { actual.push_back({'m', p - b, -1}); *p = std::move(x); });

  CHECK(actual == expected);
  CHECK(w == expected_values);
}

TEST_CASE("shell_sort_move_indirect moves an element by a gap", "[shell][move][indirect]") {
  std::vector<int> v = random_ints(200, 9, 10);
  auto const b = v.begin();
  auto const e = v.end();
  auto const n = std::ssize(v);
  bool ok = true;
  auto in_range = [&](auto p) { ok = ok && b <= p && p < e; };
  rf::shell_sort_move_indirect(b, e,
    [&](auto const& x, auto q) {
      in_range(q);
      if constexpr (std::same_as<std::remove_cvref_t<decltype(x)>, decltype(q)>) ok = ok && is_gap(n, x - q);
      return elem(x) < *q;
    },
    [&](auto p, auto q) { in_range(p); in_range(q); ok = ok && p != q && is_gap(n, p - q); *p = *q; },
    [&](auto p) { in_range(p); return *p; },
    [&](auto p, int& x) { in_range(p); *p = x; });
  CHECK(ok);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("shell_sort_move_indirect comparison and move counts", "[shell][move][indirect]") {
  std::size_t comparisons = 0;
  std::size_t moves = 0;
  std::size_t saves = 0;
  std::size_t loads = 0;
  auto sort = [&](std::vector<int>& v) {
    comparisons = moves = saves = loads = 0;
    rf::shell_sort_move_indirect(v.begin(), v.end(),
      [&](auto const& x, auto q) { ++comparisons; return elem(x) < *q; },
      [&](auto p, auto q) { ++moves; *p = *q; },
      [&](auto p) { ++saves; return *p; },
      [&](auto p, int& x) { ++loads; *p = x; });
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 3, 6, 10, 100, 1000);
  CAPTURE(n);

  SECTION("sorted input: sum of N-h comparisons over the gaps, no moves") {
    std::vector<int> v(n);
    std::iota(v.begin(), v.end(), 0);
    sort(v);
    CHECK(comparisons == sorted_comparisons(n));
    CHECK(moves + saves + loads == 0);
  }
  SECTION("random input: the comparisons of shell_sort_swap, one save and one load per insertion") {
    std::vector<int> v = random_ints(n, 3, 10);
    std::vector<int> w = v;
    std::size_t swap_comparisons = 0;
    rf::shell_sort_swap(w, counting_less{&swap_comparisons});
    sort(v);
    CHECK(comparisons == swap_comparisons);
    CHECK(saves == loads);
    CHECK(moves >= saves);
    CHECK(v == w);
  }
  SECTION("#move = S + 2K: one shift per swap of shell_sort_swap, K <= sum of N-h over the gaps") {
    auto const max = GENERATE(10, 1000000);
    std::vector<int> v = random_ints(n, 5, max);
    std::vector<int> w = v;
    std::size_t swaps = 0;
    rf::shell_sort_swap_indirect(w.begin(), w.end(), rf::iter_less{},
      [&](auto p, auto q) { ++swaps; std::ranges::iter_swap(p, q); });
    sort(v);
    CHECK(moves == swaps);   // S shifts
    CHECK(saves == loads);   // K insertions move their element out and back in
    CHECK(saves <= sorted_comparisons(n));
    CHECK(v == w);
  }
}

TEST_CASE("shell_sort_move_indirect handles value types with restrictions", "[shell][move][indirect]") {
  SECTION("move-only") {
    std::vector<std::unique_ptr<int>> v;
    for (int n : random_ints(30, 7, 100)) v.push_back(std::make_unique<int>(n));
    rf::shell_sort_move_indirect(v.begin(), v.end(),
      [](auto const& x, auto q) { return *elem(x) < **q; }, iter_move_to, iter_save, iter_load);
    CHECK(std::ranges::is_sorted(v, [](auto const& a, auto const& b) { return *a < *b; }));
    CHECK(std::ranges::none_of(v, [](auto const& p) { return p == nullptr; }));
  }
  SECTION("not default-constructible") {
    std::vector<no_default> v;
    for (int n : random_ints(30, 8, 100)) v.emplace_back(n);
    check_sort_move_indirect(v, [](no_default const& a, no_default const& b) { return a.v < b.v; });
  }
  SECTION("never compares or moves from a moved-from element") {
    std::size_t moves = 0;
    bool ok = true;
    std::vector<move_counted> v = move_counted_values(random_ints(200, 7, 20), &moves, &ok);
    sort_move_indirect(v.begin(), v.end());
    CHECK(ok);
    CHECK(std::ranges::none_of(v, &move_counted::moved_from));
    CHECK(std::ranges::is_sorted(v, std::less<>{}));
  }
}

TEST_CASE("shell_sort_move_indirect default function objects", "[shell][move][indirect][defaults]") {
  std::vector<int> const input = random_ints(50, 19, 100);
  std::vector<int> v = input;
  SECTION("iterator version") { rf::shell_sort_move_indirect(v.begin(), v.end()); }
  SECTION("range version") { rf::shell_sort_move_indirect(v); }
  CHECK(v == sorted(input, std::less<>{}));
}

TEST_CASE("shell_sort_move_indirect leaves elements outside the range untouched",
          "[shell][move][indirect]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  sort_move_indirect(b, e);
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("shell_sort_move_indirect works with other iterator kinds", "[shell][move][indirect]") {
  std::vector<int> const input = random_ints(30, 11, 50);
  std::vector<int> expected = input;
  std::ranges::sort(expected);
  SECTION("raw pointers") {
    int a[30];
    std::ranges::copy(input, a);
    sort_move_indirect(std::begin(a), std::end(a));
    CHECK(std::ranges::equal(a, expected));
  }
  SECTION("reverse iterators") {
    std::vector<int> v = input;
    sort_move_indirect(v.rbegin(), v.rend());
    CHECK(std::ranges::equal(v | std::views::reverse, expected));
  }
  SECTION("counted iterator") {
    std::vector<int> v = input;
    sort_move_indirect(std::counted_iterator(v.begin(), 30), std::default_sentinel);
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    sort_move_indirect(v.begin(), v.end());
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

// The positions given to the functions let them act on other sequences than [b, e), and the temporary
// can be kept outside the algorithm.
TEST_CASE("shell_sort_move_indirect sorts parallel sequences", "[shell][move][indirect]") {
  std::vector<int> keys = random_ints(30, 17, 10);
  std::vector<std::string> values;
  for (int k : keys) values.push_back(std::to_string(k));
  std::vector<std::size_t> positions(keys.size());
  std::iota(positions.begin(), positions.end(), 0);

  std::vector<int> expected_keys = keys;
  std::ranges::sort(expected_keys);

  // Sort `positions`, an index range, by comparing and moving `keys` and `values`. The temporary the
  // algorithm holds is the position the saved key and value come from.
  auto const b = positions.begin();
  int saved_key = 0;
  std::string saved_value;
  rf::shell_sort_move_indirect(positions,
    [&](auto const& x, auto q) {
      if constexpr (std::same_as<std::remove_cvref_t<decltype(x)>, std::size_t>) return saved_key < keys[q - b];
      else return keys[x - b] < keys[q - b];
    },
    [&](auto p, auto q) {
      keys[p - b] = keys[q - b];
      values[p - b] = std::move(values[q - b]);
    },
    [&](auto p) {
      saved_key = keys[p - b];
      saved_value = std::move(values[p - b]);
      return static_cast<std::size_t>(p - b);
    },
    [&](auto p, std::size_t&) {
      keys[p - b] = saved_key;
      values[p - b] = std::move(saved_value);
    });

  CHECK(keys == expected_keys);
  for (std::size_t i = 0; i < keys.size(); ++i) CHECK(values[i] == std::to_string(keys[i]));
}

TEST_CASE("shell_sort_move_indirect accepts mutable function objects", "[shell][move][indirect]") {
  std::vector<int> v = random_ints(20, 7, 100);
  auto less = [n = 0](auto const& x, auto q) mutable { ++n; return elem(x) < *q; };
  auto move = [n = 0](auto p, auto q) mutable { ++n; *p = *q; };
  auto save = [n = 0](auto p) mutable { ++n; return *p; };
  auto load = [n = 0](auto p, int& x) mutable { ++n; *p = x; };
  rf::shell_sort_move_indirect(v.begin(), v.end(), less, move, save, load);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("shell_sort_move_indirect constraints", "[shell][move][indirect]") {
  STATIC_CHECK(move_indirect_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(move_indirect_sortable<std::deque<int>::iterator>);
  STATIC_CHECK(move_indirect_sortable<std::counted_iterator<int*>, std::default_sentinel_t>);
  STATIC_CHECK(move_indirect_sortable<std::vector<std::unique_ptr<int>>::iterator>);
  STATIC_CHECK(move_indirect_sortable<std::vector<bool>::iterator>);
  // the temporary is returned by save, so no default constructor is needed
  STATIC_CHECK(move_indirect_sortable<std::vector<move_counted>::iterator>);
  STATIC_CHECK_FALSE(move_indirect_sortable<std::list<int>::iterator>);
  STATIC_CHECK_FALSE(move_indirect_sortable<bidi_iterator<int>>);
  STATIC_CHECK_FALSE(move_indirect_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(move_indirect_sortable<std::vector<int>::const_iterator>);
  STATIC_CHECK_FALSE(move_indirect_sortable<int const*>);
  STATIC_CHECK_FALSE(move_indirect_sortable<std::ranges::iterator_t<std::ranges::iota_view<int, int>>>);
  using I = std::vector<int>::iterator;
  // the comparator compares two positions, and the temporary with a position
  STATIC_CHECK_FALSE(move_indirect_sortable<I, I, decltype(iter_less)>);
  STATIC_CHECK_FALSE(move_indirect_sortable<I, I, decltype(&int_less)>);
  // the mover takes iterators, not elements
  STATIC_CHECK_FALSE(move_indirect_sortable<I, I, decltype(iter_or_value_less), decltype(swap_values)>);
  // save takes an iterator and returns the temporary
  auto const save_nothing = [](I) {};
  STATIC_CHECK_FALSE(move_indirect_sortable<I, I, decltype(iter_or_value_less), decltype(iter_move_to),
                                            decltype(save_nothing)>);
}

TEST_CASE("shell_sort_move_indirect with default operations on elements that are iterators") {
  // The pointees decrease while the pointers increase: comparing the pointees instead of the
  // pointers would sort in reverse.
  std::size_t const n = 100;
  std::vector<int> storage(n);
  for (std::size_t i = 0; i < n; ++i) storage[i] = static_cast<int>(n - i);
  std::vector<int*> a;
  for (int& x : storage) a.push_back(&x);
  std::ranges::shuffle(a, std::mt19937(13));
  rf::shell_sort_move_indirect(a);
  CHECK(std::ranges::is_sorted(a));
}

// Function objects allowed by the constraints.

namespace {

// std::indirect_strict_weak_order only guarantees calls with non-const references.
constexpr auto nonconst_less = [](int& a, int& b) { return a < b; };

// Can only be called as an lvalue, which is how the algorithms call their function objects.
struct lvalue_only_iter_less {
  template<typename I> bool operator()(I p, I q) & { return *p < *q; }
  template<typename I> bool operator()(I p, I q) && = delete;
};

} // namespace

TEST_CASE("shell sorts accept comparators taking non-const references", "[shell]") {
  std::vector<int> const input = random_ints(100, 14, 1000);
  std::vector<int> v = input;
  SECTION("shell_sort_swap") { rf::shell_sort_swap(v, nonconst_less); }
  SECTION("shell_sort_move") { rf::shell_sort_move(v, nonconst_less); }
  CHECK(std::ranges::is_sorted(v));
  CHECK(std::ranges::is_permutation(v, input));
}

TEST_CASE("shell_sort_swap_indirect accepts function objects callable only as lvalues", "[shell][indirect]") {
  std::vector<int> const input = random_ints(100, 14, 1000);
  std::vector<int> v = input;
  rf::shell_sort_swap_indirect(v.begin(), v.end(), lvalue_only_iter_less{});
  CHECK(std::ranges::is_sorted(v));
  CHECK(std::ranges::is_permutation(v, input));
}
