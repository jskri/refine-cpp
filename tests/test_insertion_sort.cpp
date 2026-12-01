#include <catch2/catch_template_test_macros.hpp>
#include <catch2/catch_test_macros.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <catch2/generators/catch_generators_range.hpp>

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdlib>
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

// insertion_sort_swap is stable, so its result must equal std::ranges::stable_sort's. This also checks
// that the output is a permutation of the input.
template<typename Container, typename Less>
void check_sort(Container c, Less less) {
  std::vector<typename Container::value_type> expected(c.begin(), c.end());
  std::ranges::stable_sort(expected, less);
  rf::insertion_sort_swap(c.begin(), c.end(), less);
  CHECK(std::ranges::equal(c, expected));
}

template<typename Container>
Container to_container(std::vector<int> const& input) {
  //? Why not: return Container(input.begin(), input.end())
  Container c;
  for (int n : input) c.push_back(make_value<typename Container::value_type>(n));
  return c;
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

std::size_t inversions(std::vector<int> const& v) {
  std::size_t n = 0;
  for (std::size_t i = 0; i < v.size(); ++i)
    for (std::size_t j = i + 1; j < v.size(); ++j)
      n += v[j] < v[i];
  return n;
}

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("insertion_sort_swap sorts standard containers",
                           "[insertion]",
                           (std::vector, std::deque, std::list),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("insertion_sort_swap works with other iterator kinds", "[insertion]") {
  SECTION("C array via pointers") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::insertion_sort_swap(std::begin(a), std::end(a), std::less<>{});
    CHECK(std::ranges::equal(a, std::array{0, 1, 1, 3, 5, 7, 9}));
  }
  SECTION("std::array") {
    auto const seed = GENERATE(range(0u, 20u));
    std::array<int, 8> a;
    std::ranges::copy(random_ints(a.size(), seed, 5), a.begin());
    check_sort(a, std::less<>{});
  }
  SECTION("reverse iterators sort in descending order") {
    std::vector<int> v = random_ints(50, 1, 20);
    rf::insertion_sort_swap(v.rbegin(), v.rend(), std::less<>{});
    CHECK(std::ranges::is_sorted(v, std::greater<>{}));
  }
  SECTION("bidirectional-only iterator") {
    auto const input = GENERATE(from_range(input_shapes()));
    CAPTURE(input);
    std::vector<int> v = input;
    rf::insertion_sort_swap(bidi_iterator(v.data()), bidi_iterator(v.data() + v.size()), std::less<>{});
    std::vector<int> expected = input;
    std::ranges::sort(expected);
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    // std::ranges::iter_swap exchanges the bits, not the proxies
    rf::insertion_sort_swap(v.begin(), v.end());
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

// must be a template so that an unsatisfied constraint makes the requires-expression false
template<typename I>
constexpr bool insertion_sort_swappable = requires(I b, I e) {
  rf::insertion_sort_swap(b, e, std::less<>{});
};

TEST_CASE("insertion_sort_swap rejects forward-only iterators", "[insertion]") {
  STATIC_CHECK(insertion_sort_swappable<std::list<int>::iterator>);
  STATIC_CHECK_FALSE(insertion_sort_swappable<std::forward_list<int>::iterator>);
}

TEST_CASE("insertion_sort_swap handles value types with restrictions", "[insertion]") {
  SECTION("move-only") {
    std::vector<std::unique_ptr<int>> v;
    for (int n : random_ints(30, 7, 100)) v.push_back(std::make_unique<int>(n));
    auto less = [](auto const& a, auto const& b) { return *a < *b; };
    rf::insertion_sort_swap(v.begin(), v.end(), less);
    CHECK(std::ranges::is_sorted(v, less));
    CHECK(std::ranges::none_of(v, [](auto const& p) { return p == nullptr; }));
  }
  SECTION("not default-constructible") {
    std::vector<no_default> v;
    for (int n : random_ints(30, 8, 100)) v.emplace_back(n);
    check_sort(v, [](no_default const& a, no_default const& b) { return a.v < b.v; });
  }
}

TEST_CASE("insertion_sort_swap is stable", "[insertion]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<keyed> v;
  for (int i = 0; int n : input) v.push_back({n % 5, i++});
  // check_sort compares whole elements (key and tag) with std::ranges::stable_sort's output
  check_sort(v, [](keyed const& a, keyed const& b) { return a.key < b.key; });
}

TEST_CASE("insertion_sort_swap accepts different comparators", "[insertion]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  SECTION("std::less<int>") { check_sort(input, std::less<int>{}); }
  SECTION("std::greater<>") { check_sort(input, std::greater<>{}); }
  SECTION("std::ranges::less") { check_sort(input, std::ranges::less{}); }
  SECTION("lambda") { check_sort(input, [](int a, int b) { return a > b; }); }
  SECTION("function pointer") { check_sort(input, &int_less); }
  SECTION("stateful functor") { check_sort(input, mod_less{7}); }
}

TEST_CASE("insertion_sort_swap comparison and swap counts", "[insertion]") {
  std::size_t comparisons = 0;
  std::size_t swaps = 0;
  swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
  auto less = [&](observed const& a, observed const& b) { ++comparisons; return a < b; };
  auto sort = [&](std::vector<int>& v) {
    comparisons = swaps = 0;
    std::vector<observed> w = observe(v, counting_swap);
    rf::insertion_sort_swap(w.begin(), w.end(), less);
    v = values(w);
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 10, 100);
  CAPTURE(n);

  SECTION("sorted input: N-1 comparisons, no swaps") {
    std::vector<int> v(n);
    std::iota(v.begin(), v.end(), 0);
    sort(v);
    CHECK(comparisons == (n == 0 ? 0 : n - 1));
    CHECK(swaps == 0);
  }
  SECTION("reversed input: N(N-1)/2 comparisons and swaps") {
    std::vector<int> v(n);
    std::iota(v.rbegin(), v.rend(), 0);
    sort(v);
    CHECK(comparisons == n * (n - 1) / 2);
    CHECK(swaps == n * (n - 1) / 2);
  }
  SECTION("random input: one swap per inversion") {
    std::vector<int> v = random_ints(n, 3, 10);
    auto const expected_swaps = inversions(v);
    sort(v);
    CHECK(swaps == expected_swaps);
    CHECK(std::ranges::is_sorted(v));
  }
}

TEST_CASE("insertion_sort_swap leaves elements outside the range untouched", "[insertion]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::insertion_sort_swap(b, e, std::less<>{});
  CHECK(std::ranges::is_sorted(b, e));
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("insertion_sort_swap only swaps adjacent elements of the range", "[insertion]") {
  std::vector<observed> v;
  bool ok = true;
  swap_observer const checked_swap = [&](observed const& x, observed const& y) {
    observed const* first = v.data();
    observed const* last = v.data() + v.size();
    ok = ok && first <= &x && &x < last && first <= &y && &y < last && std::abs(&x - &y) == 1;
  };
  v = observe(random_ints(40, 9, 10), checked_swap);
  rf::insertion_sort_swap(v.begin(), v.end());
  CHECK(ok);
  CHECK(std::ranges::is_sorted(v, std::less<>{}));
}

// Default arguments, sentinels and the range version.

namespace {

// Sentinel of a null-terminated character string.
struct null_sentinel {
  friend bool operator==(char* p, null_sentinel) { return *p == '\0'; }
};
static_assert(std::sentinel_for<null_sentinel, char*>);

std::vector<int> sorted(std::vector<int> v, auto less) {
  std::ranges::stable_sort(v, less);
  return v;
}

template<typename R, typename... Args>
constexpr bool range_sortable = requires(R&& r, Args... args) {
  rf::insertion_sort_swap(std::forward<R>(r), args...);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("insertion_sort_swap default arguments", "[insertion][defaults]",
                           (std::vector, std::deque, std::list),
                           (int, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  auto c = to_container<TestType>(input);
  std::vector<typename TestType::value_type> expected(c.begin(), c.end());

  SECTION("default comparator") {
    std::ranges::stable_sort(expected, std::less<>{});
    rf::insertion_sort_swap(c.begin(), c.end());
  }
  SECTION("custom comparator") {
    std::ranges::stable_sort(expected, std::greater<>{});
    rf::insertion_sort_swap(c.begin(), c.end(), std::greater<>{});
  }
  CHECK(std::ranges::equal(c, expected));
}

TEST_CASE("insertion_sort_swap uses the swap found by argument-dependent lookup", "[insertion][defaults]") {
  std::size_t swaps = 0;
  swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
  std::vector<int> const input = random_ints(30, 11, 100);
  std::vector<observed> v = observe(input, counting_swap);
  rf::insertion_sort_swap(v.begin(), v.end());
  CHECK(std::ranges::is_sorted(v, std::less<>{}));
  CHECK(swaps == inversions(input));
}

TEST_CASE("insertion_sort_swap accepts mutable function objects", "[insertion]") {
  std::vector<int> v = random_ints(30, 12, 100);
  auto const expected = sorted(v, std::less<>{});
  std::size_t n = 0;
  auto less = [n](int a, int b) mutable { ++n; return a < b; };
  SECTION("iterator version") { rf::insertion_sort_swap(v.begin(), v.end(), less); }
  SECTION("range version") { rf::insertion_sort_swap(v, less); }
  CHECK(v == expected);
}

TEST_CASE("insertion_sort_swap with a sentinel", "[insertion][sentinel]") {
  SECTION("null-terminated string") {
    auto const s = GENERATE(as<std::string>{}, "", "a", "ba", "abc", "cba", "hello world", "zzzaaa");
    CAPTURE(s);
    std::string buf = s + '\0' + "tail";
    rf::insertion_sort_swap(buf.data(), null_sentinel{});
    std::string expected = s;
    std::ranges::sort(expected);
    CHECK(buf == expected + '\0' + "tail");
  }
  SECTION("counted iterator over a list") {
    std::vector<int> const input = random_ints(20, 13, 100);
    auto const count = GENERATE(0, 1, 2, 10, 20);
    CAPTURE(count);
    std::list<int> l(input.begin(), input.end());
    rf::insertion_sort_swap(std::counted_iterator(l.begin(), count), std::default_sentinel);
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + count);
    CHECK(std::ranges::equal(l, expected));
  }
  SECTION("elements past the sentinel are neither compared nor swapped") {
    char buf[] = {'c', 'b', 'a', '\0', 'z', 'y'};
    std::size_t comparisons = 0;
    auto less = [&](char a, char b) { ++comparisons; return a < b; };
    rf::insertion_sort_swap(+buf, null_sentinel{}, less);
    CHECK(std::string_view(buf, 6) == std::string_view("abc\0zy", 6));
    CHECK(comparisons == 3);
  }
}

TEMPLATE_PRODUCT_TEST_CASE("insertion_sort_swap range version sorts standard containers",
                           "[insertion][range]",
                           (std::vector, std::deque, std::list),
                           (int, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  auto c = to_container<TestType>(input);
  std::vector<typename TestType::value_type> expected(c.begin(), c.end());

  SECTION("default comparator") {
    std::ranges::stable_sort(expected, std::less<>{});
    rf::insertion_sort_swap(c);
  }
  SECTION("custom comparator") {
    std::ranges::stable_sort(expected, std::greater<>{});
    rf::insertion_sort_swap(c, std::greater<>{});
  }
  CHECK(std::ranges::equal(c, expected));
}

TEST_CASE("insertion_sort_swap range version on other ranges", "[insertion][range]") {
  std::vector<int> const input = random_ints(30, 14, 100);

  SECTION("C array") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::insertion_sort_swap(a);
    CHECK(std::ranges::equal(a, std::array{0, 1, 1, 3, 5, 7, 9}));
  }
  SECTION("std::array") {
    std::array<int, 7> a = {5, 3, 9, 1, 1, 0, 7};
    rf::insertion_sort_swap(a);
    CHECK(a == std::array{0, 1, 1, 3, 5, 7, 9});
  }
  SECTION("subrange with a sentinel") {
    std::string buf("hello\0tail", 10);
    rf::insertion_sort_swap(std::ranges::subrange(buf.data(), null_sentinel{}));
    CHECK(buf == std::string("ehllo") + '\0' + "tail");
  }
  SECTION("counted view over a list") {
    std::list<int> l(input.begin(), input.end());
    rf::insertion_sort_swap(std::views::counted(l.begin(), 10));
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(std::ranges::equal(l, expected));
  }
  SECTION("comparison and swap counts are those of the iterator version") {
    std::size_t comparisons = 0;
    std::size_t swaps = 0;
    swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
    std::vector<int> input(20);
    std::iota(input.rbegin(), input.rend(), 0);
    std::vector<observed> v = observe(input, counting_swap);
    rf::insertion_sort_swap(v, [&](observed const& a, observed const& b) { ++comparisons; return a < b; });
    CHECK(comparisons == 20 * 19 / 2);
    CHECK(swaps == 20 * 19 / 2);
    CHECK(std::ranges::is_sorted(v, std::less<>{}));
  }
}

TEST_CASE("insertion_sort_swap range version on rvalue ranges", "[insertion][range]") {
  std::vector<int> const input = random_ints(30, 15, 100);
  std::vector<int> v = input;

  SECTION("reverse view sorts in descending order") {
    rf::insertion_sort_swap(v | std::views::reverse);
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("take view sorts a prefix") {
    rf::insertion_sort_swap(std::views::take(v, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(v == expected);
  }
  SECTION("drop view sorts a suffix") {
    rf::insertion_sort_swap(std::views::drop(v, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin() + 10, expected.end());
    CHECK(v == expected);
  }
  SECTION("std::span") {
    rf::insertion_sort_swap(std::span(v).subspan(5, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin() + 5, expected.begin() + 15);
    CHECK(v == expected);
  }
  SECTION("subrange") {
    rf::insertion_sort_swap(std::ranges::subrange(v.begin(), v.end()), std::greater<>{});
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("temporary container") {
    // the result is lost, but the call is valid and must sort
    std::size_t swaps = 0;
    swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
    rf::insertion_sort_swap(observe(input, counting_swap));
    CHECK(swaps == inversions(input));
  }
}

TEST_CASE("insertion_sort_swap range version constraints", "[insertion][range]") {
  STATIC_CHECK(range_sortable<std::vector<int>&>);
  STATIC_CHECK(range_sortable<std::vector<int>>);
  STATIC_CHECK(range_sortable<std::list<int>&>);
  STATIC_CHECK(range_sortable<int (&)[3]>);
  STATIC_CHECK(range_sortable<std::vector<int>&, std::greater<>>);
  STATIC_CHECK(range_sortable<std::span<int>>);
  STATIC_CHECK(range_sortable<std::ranges::subrange<char*, null_sentinel>>);
  STATIC_CHECK_FALSE(range_sortable<std::forward_list<int>&>);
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

template<typename I, typename S = I>
constexpr bool iterators_sortable = requires(I b, S e) { rf::insertion_sort_swap(b, e); };

TEST_CASE("insertion_sort_swap iterator version constraints", "[insertion]") {
  STATIC_CHECK(iterators_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(iterators_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(iterators_sortable<std::vector<int>::const_iterator>);
  STATIC_CHECK_FALSE(iterators_sortable<int const*>);
  STATIC_CHECK_FALSE(iterators_sortable<std::ranges::iterator_t<std::ranges::iota_view<int, int>>>);
}

// Indirect version.

namespace {

constexpr auto iter_less = [](auto p, auto q) -> decltype(*p < *q) { return *p < *q; };
constexpr auto iter_swap = [](auto p, auto q) -> decltype(std::ranges::iter_swap(p, q)) {
  std::ranges::iter_swap(p, q);
};

template<typename Container, typename Less>
void check_sort_indirect(Container c, Less less) {
  std::vector<typename Container::value_type> expected(c.begin(), c.end());
  std::ranges::stable_sort(expected, less);
  rf::insertion_sort_swap_indirect(c.begin(), c.end(),
                                   [&](auto p, auto q) { return less(*p, *q); }, iter_swap);
  CHECK(std::ranges::equal(c, expected));
}

// A call to the comparator ('<') or the swapper ('s'), with the positions of its arguments.
struct event {
  char kind;
  std::ptrdiff_t p;
  std::ptrdiff_t q;
  friend bool operator==(event const&, event const&) = default;
};

template<typename I, typename S = I, typename Less = decltype(iter_less), typename Swap = decltype(iter_swap)>
constexpr bool indirect_sortable = requires(I b, S e, Less less, Swap swap) {
  rf::insertion_sort_swap_indirect(b, e, less, swap);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("insertion_sort_swap_indirect sorts standard containers",
                           "[insertion][indirect]",
                           (std::vector, std::deque, std::list),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort_indirect(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("insertion_sort_swap_indirect makes the same calls as insertion_sort_swap", "[insertion][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);

  std::vector<event> expected;
  observed const* base = nullptr;
  swap_observer const record_swap = [&](observed const& x, observed const& y) {
    expected.push_back({'s', &x - base, &y - base});
  };
  std::vector<observed> v = observe(input, record_swap);
  base = v.data();
  rf::insertion_sort_swap(v.begin(), v.end(), [&](observed const& x, observed const& y) {
    expected.push_back({'<', &x - base, &y - base});
    return x < y;
  });

  std::vector<int> w = input;
  std::vector<event> actual;
  auto const b = w.begin();
  rf::insertion_sort_swap_indirect(w.begin(), w.end(),
    [&](auto p, auto q) { actual.push_back({'<', p - b, q - b}); return *p < *q; },
    [&](auto p, auto q) { actual.push_back({'s', p - b, q - b}); std::ranges::iter_swap(p, q); });

  CHECK(actual == expected);
  CHECK(w == values(v));
}

TEST_CASE("insertion_sort_swap_indirect compares and swaps an element with its left neighbour",
          "[insertion][indirect]") {
  std::vector<int> v = random_ints(40, 9, 10);
  auto const b = v.begin();
  auto const e = v.end();
  bool ok = true;
  auto check = [&](auto p, auto q) { ok = ok && b <= q && p < e && p - q == 1; };
  rf::insertion_sort_swap_indirect(b, e,
    [&](auto p, auto q) { check(p, q); return *p < *q; },
    [&](auto p, auto q) { check(p, q); std::ranges::iter_swap(p, q); });
  CHECK(ok);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("insertion_sort_swap_indirect comparison and swap counts", "[insertion][indirect]") {
  std::size_t comparisons = 0;
  std::size_t swaps = 0;
  auto sort = [&](std::vector<int>& v) {
    comparisons = swaps = 0;
    rf::insertion_sort_swap_indirect(v.begin(), v.end(),
      [&](auto p, auto q) { ++comparisons; return *p < *q; },
      [&](auto p, auto q) { ++swaps; std::ranges::iter_swap(p, q); });
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 10, 100);
  CAPTURE(n);

  SECTION("sorted input: N-1 comparisons, no swaps") {
    std::vector<int> v(n);
    std::iota(v.begin(), v.end(), 0);
    sort(v);
    CHECK(comparisons == (n == 0 ? 0 : n - 1));
    CHECK(swaps == 0);
  }
  SECTION("reversed input: N(N-1)/2 comparisons and swaps") {
    std::vector<int> v(n);
    std::iota(v.rbegin(), v.rend(), 0);
    sort(v);
    CHECK(comparisons == n * (n - 1) / 2);
    CHECK(swaps == n * (n - 1) / 2);
  }
  SECTION("random input: one swap per inversion") {
    std::vector<int> v = random_ints(n, 3, 10);
    auto const expected_swaps = inversions(v);
    sort(v);
    CHECK(swaps == expected_swaps);
    CHECK(std::ranges::is_sorted(v));
  }
}

TEST_CASE("insertion_sort_swap_indirect leaves elements outside the range untouched", "[insertion][indirect]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::insertion_sort_swap_indirect(b, e, iter_less, iter_swap);
  CHECK(std::ranges::is_sorted(b, e));
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("insertion_sort_swap_indirect works with other iterator kinds", "[insertion][indirect]") {
  std::vector<int> const input = random_ints(30, 11, 50);
  std::vector<int> expected = input;
  std::ranges::sort(expected);
  SECTION("raw pointers") {
    int a[30];
    std::ranges::copy(input, a);
    rf::insertion_sort_swap_indirect(std::begin(a), std::end(a), iter_less, iter_swap);
    CHECK(std::ranges::equal(a, expected));
  }
  SECTION("reverse iterators") {
    std::vector<int> v = input;
    rf::insertion_sort_swap_indirect(v.rbegin(), v.rend(), iter_less, iter_swap);
    CHECK(std::ranges::equal(v | std::views::reverse, expected));
  }
  SECTION("minimal bidirectional iterator") {
    std::vector<int> v = input;
    rf::insertion_sort_swap_indirect(bidi_iterator(v.data()), bidi_iterator(v.data() + v.size()),
                                     iter_less, iter_swap);
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    rf::insertion_sort_swap_indirect(v.begin(), v.end(), iter_less, iter_swap);
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

TEST_CASE("insertion_sort_swap_indirect with a sentinel", "[insertion][indirect][sentinel]") {
  SECTION("null-terminated string") {
    auto const s = GENERATE(as<std::string>{}, "", "a", "ba", "abc", "cba", "hello world", "zzzaaa");
    CAPTURE(s);
    std::string buf = s + '\0' + "tail";
    rf::insertion_sort_swap_indirect(buf.data(), null_sentinel{}, iter_less, iter_swap);
    std::string expected = s;
    std::ranges::sort(expected);
    CHECK(buf == expected + '\0' + "tail");
  }
  SECTION("counted iterator over a list") {
    std::vector<int> const input = random_ints(20, 13, 100);
    auto const count = GENERATE(0, 1, 2, 10, 20);
    CAPTURE(count);
    std::list<int> l(input.begin(), input.end());
    rf::insertion_sort_swap_indirect(std::counted_iterator(l.begin(), count), std::default_sentinel,
                                     iter_less, iter_swap);
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + count);
    CHECK(std::ranges::equal(l, expected));
  }
}

TEST_CASE("insertion_sort_swap_indirect is stable", "[insertion][indirect]") {
  std::vector<keyed> v;
  for (int i = 0; i < 50; ++i) v.push_back({(i * 7) % 5, i});
  auto by_key = [](keyed const& a, keyed const& b) { return a.key < b.key; };
  check_sort_indirect(v, by_key);
}

// The positions given to the comparator and swapper let them act on other sequences than [b, e).
TEST_CASE("insertion_sort_swap_indirect sorts parallel sequences", "[insertion][indirect]") {
  std::vector<int> keys = random_ints(30, 17, 10);
  std::vector<std::string> values;
  for (int k : keys) values.push_back(std::to_string(k));
  std::vector<std::size_t> positions(keys.size());
  std::iota(positions.begin(), positions.end(), 0);

  std::vector<int> expected_keys = keys;
  std::ranges::sort(expected_keys);

  // Sort `positions`, an index range, by comparing and swapping `keys` and `values`.
  auto const b = positions.begin();
  rf::insertion_sort_swap_indirect(b, positions.end(),
    [&](auto p, auto q) { return keys[p - b] < keys[q - b]; },
    [&](auto p, auto q) {
      std::swap(keys[p - b], keys[q - b]);
      std::swap(values[p - b], values[q - b]);
    });

  CHECK(keys == expected_keys);
  for (std::size_t i = 0; i < keys.size(); ++i) CHECK(values[i] == std::to_string(keys[i]));
}

TEST_CASE("insertion_sort_swap_indirect accepts mutable function objects", "[insertion][indirect]") {
  std::vector<int> v = random_ints(20, 7, 100);
  auto less = [n = 0](auto p, auto q) mutable { ++n; return *p < *q; };
  auto swap = [n = 0](auto p, auto q) mutable { ++n; std::ranges::iter_swap(p, q); };
  rf::insertion_sort_swap_indirect(v.begin(), v.end(), less, swap);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("insertion_sort_swap_indirect constraints", "[insertion][indirect]") {
  STATIC_CHECK(indirect_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(indirect_sortable<std::list<int>::iterator>);
  STATIC_CHECK(indirect_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(indirect_sortable<std::forward_list<int>::iterator>);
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
  std::vector<typename Container::value_type> expected(c.begin(), c.end());
  std::ranges::stable_sort(expected, less);
  rf::insertion_sort_move(c.begin(), c.end(), less);
  CHECK(std::ranges::equal(c, expected));
}

// Number of elements having a greater element at their left.
std::size_t displaced(std::vector<int> const& v) {
  std::size_t n = 0;
  for (std::size_t i = 1; i < v.size(); ++i)
    n += std::any_of(v.begin(), v.begin() + i, [&](int x) { return v[i] < x; });
  return n;
}

template<typename I, typename S = I>
constexpr bool move_sortable = requires(I b, S e) { rf::insertion_sort_move(b, e); };

template<typename R, typename... Args>
constexpr bool range_move_sortable = requires(R&& r, Args... args) {
  rf::insertion_sort_move(std::forward<R>(r), args...);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("insertion_sort_move sorts standard containers",
                           "[insertion][move]",
                           (std::vector, std::deque, std::list),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort_move(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("insertion_sort_move works with other iterator kinds", "[insertion][move]") {
  SECTION("C array via pointers") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::insertion_sort_move(std::begin(a), std::end(a), std::less<>{});
    CHECK(std::ranges::equal(a, std::array{0, 1, 1, 3, 5, 7, 9}));
  }
  SECTION("reverse iterators sort in descending order") {
    std::vector<int> v = random_ints(50, 1, 20);
    rf::insertion_sort_move(v.rbegin(), v.rend(), std::less<>{});
    CHECK(std::ranges::is_sorted(v, std::greater<>{}));
  }
  SECTION("bidirectional-only iterator") {
    auto const input = GENERATE(from_range(input_shapes()));
    CAPTURE(input);
    std::vector<int> v = input;
    rf::insertion_sort_move(bidi_iterator(v.data()), bidi_iterator(v.data() + v.size()), std::less<>{});
    std::vector<int> expected = input;
    std::ranges::sort(expected);
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    rf::insertion_sort_move(v.begin(), v.end());
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

TEST_CASE("insertion_sort_move handles value types with restrictions", "[insertion][move]") {
  SECTION("move-only") {
    std::vector<std::unique_ptr<int>> v;
    for (int n : random_ints(30, 7, 100)) v.push_back(std::make_unique<int>(n));
    auto less = [](auto const& a, auto const& b) { return *a < *b; };
    rf::insertion_sort_move(v.begin(), v.end(), less);
    CHECK(std::ranges::is_sorted(v, less));
    CHECK(std::ranges::none_of(v, [](auto const& p) { return p == nullptr; }));
  }
  SECTION("not default-constructible") {
    std::vector<no_default> v;
    for (int n : random_ints(30, 8, 100)) v.emplace_back(n);
    check_sort_move(v, [](no_default const& a, no_default const& b) { return a.v < b.v; });
  }
}

TEST_CASE("insertion_sort_move is stable", "[insertion][move]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<keyed> v;
  for (int i = 0; int n : input) v.push_back({n % 5, i++});
  check_sort_move(v, [](keyed const& a, keyed const& b) { return a.key < b.key; });
}

TEST_CASE("insertion_sort_move accepts different comparators", "[insertion][move]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  SECTION("std::greater<>") { check_sort_move(input, std::greater<>{}); }
  SECTION("function pointer") { check_sort_move(input, &int_less); }
  SECTION("stateful functor") { check_sort_move(input, mod_less{7}); }
}

TEST_CASE("insertion_sort_move comparison and move counts", "[insertion][move]") {
  std::size_t comparisons = 0;
  std::size_t moves = 0;
  bool ok = true;
  auto less = [&](move_counted const& a, move_counted const& b) { ++comparisons; return a < b; };
  auto sort = [&](std::vector<int>& v) {
    std::vector<move_counted> w = move_counted_values(v, &moves, &ok);
    comparisons = moves = 0;
    rf::insertion_sort_move(w.begin(), w.end(), less);
    std::ranges::transform(w, v.begin(), &move_counted::v);
    CHECK(ok);
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 3, 10, 100);
  CAPTURE(n);

  SECTION("sorted input: N-1 comparisons, no moves") {
    std::vector<int> v(n);
    std::iota(v.begin(), v.end(), 0);
    sort(v);
    CHECK(comparisons == (n == 0 ? 0 : n - 1));
    CHECK(moves == 0);
  }
  SECTION("reversed input: N(N-1)/2 comparisons, (N-1)(N+4)/2 moves") {
    std::vector<int> v(n);
    std::iota(v.rbegin(), v.rend(), 0);
    sort(v);
    CHECK(comparisons == n * (n - 1) / 2);
    CHECK(moves == (n == 0 ? 0 : (n - 1) * (n + 4) / 2));
  }
  SECTION("random input: I + 2K moves, same comparisons as insertion_sort_swap") {
    std::vector<int> v = random_ints(n, 3, 10);
    auto const expected_moves = inversions(v) + 2 * displaced(v);
    std::vector<int> w = v;
    std::size_t swap_comparisons = 0;
    rf::insertion_sort_swap(w.begin(), w.end(), counting_less{&swap_comparisons});
    sort(v);
    CHECK(moves == expected_moves);
    CHECK(comparisons == swap_comparisons);
    CHECK(v == w);
  }
}

TEST_CASE("insertion_sort_move never compares or moves from a moved-from element", "[insertion][move]") {
  std::size_t moves = 0;
  bool ok = true;
  std::vector<move_counted> v = move_counted_values(random_ints(50, 7, 20), &moves, &ok);
  rf::insertion_sort_move(v.begin(), v.end());
  CHECK(ok);
  CHECK(std::ranges::none_of(v, &move_counted::moved_from));
  CHECK(std::ranges::is_sorted(v, std::less<>{}));
}

TEST_CASE("insertion_sort_move leaves elements outside the range untouched", "[insertion][move]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::insertion_sort_move(b, e, std::less<>{});
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("insertion_sort_move default arguments, sentinels and range version", "[insertion][move][defaults]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  std::vector<int> v = input;
  SECTION("default comparator") {
    rf::insertion_sort_move(v.begin(), v.end());
    CHECK(v == sorted(input, std::less<>{}));
  }
  SECTION("custom comparator") {
    rf::insertion_sort_move(v.begin(), v.end(), std::greater<>{});
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("null-terminated string") {
    std::string buf("hello\0tail", 10);
    rf::insertion_sort_move(buf.data(), null_sentinel{});
    CHECK(buf == std::string("ehllo") + '\0' + "tail");
  }
  SECTION("range version") {
    rf::insertion_sort_move(v);
    CHECK(v == sorted(input, std::less<>{}));
  }
  SECTION("range version on a view") {
    rf::insertion_sort_move(v | std::views::reverse, std::less<>{});
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("range version on a list") {
    std::list<int> l(input.begin(), input.end());
    rf::insertion_sort_move(l, std::greater<>{});
    CHECK(std::ranges::equal(l, sorted(input, std::greater<>{})));
  }
}

TEST_CASE("insertion_sort_move constraints", "[insertion][move]") {
  STATIC_CHECK(move_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(move_sortable<std::list<int>::iterator>);
  STATIC_CHECK(move_sortable<char*, null_sentinel>);
  STATIC_CHECK(move_sortable<std::vector<std::unique_ptr<int>>::iterator>);
  STATIC_CHECK_FALSE(move_sortable<std::forward_list<int>::iterator>);
  STATIC_CHECK_FALSE(move_sortable<std::vector<int>::const_iterator>);
  STATIC_CHECK_FALSE(move_sortable<std::ranges::iterator_t<std::ranges::iota_view<int, int>>>);
  // the temporary is move constructed, so no default constructor is needed
  STATIC_CHECK(move_sortable<std::vector<move_counted>::iterator>);
  STATIC_CHECK(move_sortable<std::vector<bool>::iterator>);

  STATIC_CHECK(range_move_sortable<std::vector<int>&>);
  STATIC_CHECK(range_move_sortable<std::vector<int>>);
  STATIC_CHECK(range_move_sortable<std::vector<int>&, std::greater<>>);
  STATIC_CHECK_FALSE(range_move_sortable<std::forward_list<int>&>);
  STATIC_CHECK_FALSE(range_move_sortable<std::vector<int> const&>);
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
  rf::insertion_sort_move_indirect(b, e, iter_or_value_less, iter_move_to, iter_save, iter_load);
}

template<typename Container, typename Less>
void check_sort_move_indirect(Container c, Less less) {
  std::vector<typename Container::value_type> expected(c.begin(), c.end());
  std::ranges::stable_sort(expected, less);
  rf::insertion_sort_move_indirect(c.begin(), c.end(),
    [&](auto const& x, auto q) { return less(elem(x), *q); }, iter_move_to, iter_save, iter_load);
  CHECK(std::ranges::equal(c, expected));
}

struct traced;

// Records the comparisons ('<') and moves ('m') of `traced` elements as events, with the positions of the
// elements in `elems`, or -1 for an element outside (the temporary).
// Non-copyable: elements point to their trace. Declaring the copy constructor also avoids its implicit
// declaration, which makes libc++ instantiate std::span<traced const> while traced is incomplete.
struct trace {
  trace() = default;
  trace(trace const&) = delete;
  trace& operator=(trace const&) = delete;
  std::vector<event> events;
  std::span<traced const> elems;
  std::ptrdiff_t pos(traced const* p) const;
};

struct traced {
  int v;
  trace* t;
  traced(int v, trace* t) : v(v), t(t) {}
  traced(traced&& o) noexcept : v(o.v), t(o.t) { t->events.push_back({'m', t->pos(this), t->pos(&o)}); }
  traced& operator=(traced&& o) noexcept {
    v = o.v;
    t = o.t;
    t->events.push_back({'m', t->pos(this), t->pos(&o)});
    return *this;
  }
  friend bool operator<(traced const& a, traced const& b) {
    a.t->events.push_back({'<', a.t->pos(&a), a.t->pos(&b)});
    return a.v < b.v;
  }
};

std::ptrdiff_t trace::pos(traced const* p) const {
  std::less<> lt;
  if (lt(p, elems.data()) || ! lt(p, elems.data() + elems.size())) return -1;
  return p - elems.data();
}

template<typename I, typename S = I,
         typename Less = decltype(iter_or_value_less), typename Move = decltype(iter_move_to),
         typename Save = decltype(iter_save), typename Load = decltype(iter_load)>
constexpr bool move_indirect_sortable = requires(I b, S e, Less less, Move move, Save save, Load load) {
  rf::insertion_sort_move_indirect(b, e, less, move, save, load);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("insertion_sort_move_indirect sorts standard containers",
                           "[insertion][move][indirect]",
                           (std::vector, std::deque, std::list),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort_move_indirect(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("insertion_sort_move_indirect makes the same calls as insertion_sort_move",
          "[insertion][move][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);

  trace t;
  std::vector<traced> v;
  v.reserve(input.size());
  for (int n : input) v.emplace_back(n, &t);
  t.elems = v;
  rf::insertion_sort_move(v.begin(), v.end());

  std::vector<int> w = input;
  std::vector<event> actual;
  auto const b = w.begin();
  auto pos = [&](auto const& x) -> std::ptrdiff_t {
    if constexpr (std::input_or_output_iterator<std::remove_cvref_t<decltype(x)>>) return x - b;
    else return -1;
  };
  rf::insertion_sort_move_indirect(w.begin(), w.end(),
    [&](auto const& x, auto q) { actual.push_back({'<', pos(x), q - b}); return elem(x) < *q; },
    [&](auto p, auto q) { actual.push_back({'m', p - b, q - b}); *p = std::move(*q); },
    [&](auto p) { actual.push_back({'m', -1, p - b}); return std::move(*p); },
    [&](auto p, int& x) { actual.push_back({'m', p - b, -1}); *p = std::move(x); });

  CHECK(actual == t.events);
  std::vector<int> expected;
  for (traced const& x : v) expected.push_back(x.v);
  CHECK(w == expected);
}

TEST_CASE("insertion_sort_move_indirect moves an element to its left neighbour", "[insertion][move][indirect]") {
  std::vector<int> v = random_ints(40, 9, 10);
  auto const b = v.begin();
  auto const e = v.end();
  bool ok = true;
  auto in_range = [&](auto p) { ok = ok && b <= p && p < e; };
  rf::insertion_sort_move_indirect(b, e,
    [&](auto const& x, auto q) {
      in_range(q);
      if constexpr (std::same_as<std::remove_cvref_t<decltype(x)>, decltype(q)>) ok = ok && x - q == 1;
      return elem(x) < *q;
    },
    [&](auto p, auto q) { in_range(q); ok = ok && p - q == 1; *p = *q; },
    [&](auto p) { in_range(p); return *p; },
    [&](auto p, int& x) { in_range(p); *p = x; });
  CHECK(ok);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("insertion_sort_move_indirect comparison and move counts", "[insertion][move][indirect]") {
  std::size_t comparisons = 0;
  std::size_t moves = 0;
  std::size_t saves = 0;
  std::size_t loads = 0;
  auto sort = [&](std::vector<int>& v) {
    comparisons = moves = saves = loads = 0;
    rf::insertion_sort_move_indirect(v.begin(), v.end(),
      [&](auto const& x, auto q) { ++comparisons; return elem(x) < *q; },
      [&](auto p, auto q) { ++moves; *p = *q; },
      [&](auto p) { ++saves; return *p; },
      [&](auto p, int& x) { ++loads; *p = x; });
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 3, 10, 100);
  CAPTURE(n);

  SECTION("sorted input: N-1 comparisons, no moves") {
    std::vector<int> v(n);
    std::iota(v.begin(), v.end(), 0);
    sort(v);
    CHECK(comparisons == (n == 0 ? 0 : n - 1));
    CHECK(moves + saves + loads == 0);
  }
  SECTION("reversed input: N(N-1)/2 comparisons, (N-1)(N+4)/2 moves") {
    std::vector<int> v(n);
    std::iota(v.rbegin(), v.rend(), 0);
    sort(v);
    CHECK(comparisons == n * (n - 1) / 2);
    CHECK(moves + saves + loads == (n == 0 ? 0 : (n - 1) * (n + 4) / 2));
  }
  SECTION("random input: one move per inversion, one save and load per displaced element") {
    std::vector<int> v = random_ints(n, 3, 10);
    auto const expected_moves = inversions(v);
    auto const expected_saves = displaced(v);
    std::vector<int> w = v;
    std::size_t swap_comparisons = 0;
    rf::insertion_sort_swap(w.begin(), w.end(), counting_less{&swap_comparisons});
    sort(v);
    CHECK(moves == expected_moves);
    CHECK(saves == expected_saves);
    CHECK(loads == expected_saves);
    CHECK(comparisons == swap_comparisons);
    CHECK(v == w);
  }
}

TEST_CASE("insertion_sort_move_indirect handles value types with restrictions", "[insertion][move][indirect]") {
  SECTION("move-only") {
    std::vector<std::unique_ptr<int>> v;
    for (int n : random_ints(30, 7, 100)) v.push_back(std::make_unique<int>(n));
    rf::insertion_sort_move_indirect(v.begin(), v.end(),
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
    std::vector<move_counted> v = move_counted_values(random_ints(50, 7, 20), &moves, &ok);
    sort_move_indirect(v.begin(), v.end());
    CHECK(ok);
    CHECK(std::ranges::none_of(v, &move_counted::moved_from));
    CHECK(std::ranges::is_sorted(v, std::less<>{}));
  }
}

TEST_CASE("insertion_sort_move_indirect leaves elements outside the range untouched",
          "[insertion][move][indirect]") {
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

TEST_CASE("insertion_sort_move_indirect works with other iterator kinds", "[insertion][move][indirect]") {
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
  SECTION("minimal bidirectional iterator") {
    std::vector<int> v = input;
    sort_move_indirect(bidi_iterator(v.data()), bidi_iterator(v.data() + v.size()));
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    sort_move_indirect(v.begin(), v.end());
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

TEST_CASE("insertion_sort_move_indirect with a sentinel", "[insertion][move][indirect][sentinel]") {
  SECTION("null-terminated string") {
    auto const s = GENERATE(as<std::string>{}, "", "a", "ba", "abc", "cba", "hello world", "zzzaaa");
    CAPTURE(s);
    std::string buf = s + '\0' + "tail";
    sort_move_indirect(buf.data(), null_sentinel{});
    std::string expected = s;
    std::ranges::sort(expected);
    CHECK(buf == expected + '\0' + "tail");
  }
  SECTION("counted iterator over a list") {
    std::vector<int> const input = random_ints(20, 13, 100);
    auto const count = GENERATE(0, 1, 2, 10, 20);
    CAPTURE(count);
    std::list<int> l(input.begin(), input.end());
    sort_move_indirect(std::counted_iterator(l.begin(), count), std::default_sentinel);
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + count);
    CHECK(std::ranges::equal(l, expected));
  }
}

TEST_CASE("insertion_sort_move_indirect is stable", "[insertion][move][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<keyed> v;
  for (int i = 0; int n : input) v.push_back({n % 5, i++});
  check_sort_move_indirect(v, [](keyed const& a, keyed const& b) { return a.key < b.key; });
}

// The positions given to the functions let them act on other sequences than [b, e), and the temporary
// can be kept outside the algorithm.
TEST_CASE("insertion_sort_move_indirect sorts parallel sequences", "[insertion][move][indirect]") {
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
  rf::insertion_sort_move_indirect(b, positions.end(),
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

TEST_CASE("insertion_sort_move_indirect accepts mutable function objects", "[insertion][move][indirect]") {
  std::vector<int> v = random_ints(20, 7, 100);
  auto less = [n = 0](auto const& x, auto q) mutable { ++n; return elem(x) < *q; };
  auto move = [n = 0](auto p, auto q) mutable { ++n; *p = *q; };
  auto save = [n = 0](auto p) mutable { ++n; return *p; };
  auto load = [n = 0](auto p, int& x) mutable { ++n; *p = x; };
  rf::insertion_sort_move_indirect(v.begin(), v.end(), less, move, save, load);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("insertion_sort_move_indirect constraints", "[insertion][move][indirect]") {
  STATIC_CHECK(move_indirect_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(move_indirect_sortable<std::list<int>::iterator>);
  STATIC_CHECK(move_indirect_sortable<char*, null_sentinel>);
  STATIC_CHECK(move_indirect_sortable<std::vector<std::unique_ptr<int>>::iterator>);
  STATIC_CHECK(move_indirect_sortable<std::vector<bool>::iterator>);
  // the temporary is returned by save, so no default constructor is needed
  STATIC_CHECK(move_indirect_sortable<std::vector<move_counted>::iterator>);
  STATIC_CHECK_FALSE(move_indirect_sortable<std::forward_list<int>::iterator>);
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

// Function objects allowed by the constraints.

namespace {

// std::indirect_strict_weak_order only guarantees calls with non-const references.
constexpr auto nonconst_less = [](int& a, int& b) { return a < b; };

// Can only be called as an lvalue, which is how the algorithms call their function objects.
struct lvalue_only_iter_less {
  template<typename I> bool operator()(I p, I q) & { return *p < *q; }
  template<typename I> bool operator()(I p, I q) && = delete;
};

template<typename R>
constexpr bool range_swap_indirect_sortable = requires(R&& r) {
  rf::insertion_sort_swap_indirect(std::forward<R>(r));
};

template<typename R>
constexpr bool range_move_indirect_sortable = requires(R&& r) {
  rf::insertion_sort_move_indirect(std::forward<R>(r));
};

} // namespace

TEST_CASE("insertion sorts accept comparators taking non-const references", "[insertion]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  std::vector<int> v = input;
  SECTION("insertion_sort_swap") { rf::insertion_sort_swap(v, nonconst_less); }
  SECTION("insertion_sort_move") { rf::insertion_sort_move(v, nonconst_less); }
  CHECK(v == sorted(input, std::less<>{}));
}

TEST_CASE("insertion_sort_swap_indirect accepts function objects callable only as lvalues",
          "[insertion][indirect]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  std::vector<int> v = input;
  rf::insertion_sort_swap_indirect(v.begin(), v.end(), lvalue_only_iter_less{});
  CHECK(v == sorted(input, std::less<>{}));
}

TEST_CASE("insertion_sort_swap_indirect range version", "[insertion][indirect][range]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  SECTION("vector") {
    std::vector<int> v = input;
    rf::insertion_sort_swap_indirect(v);
    CHECK(v == sorted(input, std::less<>{}));
  }
  SECTION("list") {
    std::list<int> l(input.begin(), input.end());
    rf::insertion_sort_swap_indirect(l);
    CHECK(std::ranges::equal(l, sorted(input, std::less<>{})));
  }
  SECTION("view") {
    std::vector<int> v = input;
    rf::insertion_sort_swap_indirect(v | std::views::reverse);
    CHECK(v == sorted(input, std::greater<>{}));
  }
  STATIC_CHECK(range_swap_indirect_sortable<std::vector<int>&>);
  STATIC_CHECK(range_swap_indirect_sortable<std::list<int>&>);
  STATIC_CHECK_FALSE(range_swap_indirect_sortable<std::forward_list<int>&>);
  STATIC_CHECK_FALSE(range_swap_indirect_sortable<std::vector<int> const&>);
}

TEST_CASE("insertion_sort_move_indirect range version", "[insertion][move][indirect][range]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  SECTION("vector") {
    std::vector<int> v = input;
    rf::insertion_sort_move_indirect(v);
    CHECK(v == sorted(input, std::less<>{}));
  }
  SECTION("list (no sized sentinel)") {
    std::list<int> l(input.begin(), input.end());
    rf::insertion_sort_move_indirect(l);
    CHECK(std::ranges::equal(l, sorted(input, std::less<>{})));
  }
  STATIC_CHECK(range_move_indirect_sortable<std::vector<int>&>);
  STATIC_CHECK(range_move_indirect_sortable<std::list<int>&>);
  STATIC_CHECK_FALSE(range_move_indirect_sortable<std::forward_list<int>&>);
  STATIC_CHECK_FALSE(range_move_indirect_sortable<std::vector<int> const&>);
}
