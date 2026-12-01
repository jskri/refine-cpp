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
#include <istream>
#include <iterator>
#include <list>
#include <memory>
#include <numeric>
#include <random>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#include <refine/selection_sort.hpp>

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

// Straightforward selection sort on indices: swaps the first minimum of each suffix with the first
// element of the suffix.
template<typename T, typename Less>
void reference_selection_sort(std::vector<T>& v, Less less) {
  for (std::size_t i = 0; i < v.size(); ++i) {
    std::size_t min = i;
    for (std::size_t j = i + 1; j < v.size(); ++j)
      if (less(v[j], v[min])) min = j;
    std::ranges::swap(v[i], v[min]);
  }
}

// selection_sort is not stable, but it is deterministic: its result must equal the reference's, including
// the order of equivalent elements. The result must also be a sorted permutation of the input.
template<typename Container, typename Less>
void check_sort(Container c, Less less) {
  std::vector<typename Container::value_type> const input(c.begin(), c.end());
  std::vector<typename Container::value_type> expected = input;
  reference_selection_sort(expected, less);
  rf::selection_sort(c.begin(), c.end(), less);
  CHECK(std::ranges::equal(c, expected));
  CHECK(std::ranges::is_sorted(c, less));
  CHECK(std::ranges::is_permutation(c, input));
}

template<typename Container>
Container to_container(std::vector<int> const& input) {
  // through a vector, as std::forward_list has no push_back
  std::vector<typename Container::value_type> v;
  for (int n : input) v.push_back(make_value<typename Container::value_type>(n));
  return Container(v.begin(), v.end());
}

// An iterator that offers nothing but the forward operations.
template<typename T>
class fwd_iterator {
  T* p = nullptr;
public:
  using iterator_concept = std::forward_iterator_tag;
  using value_type = T;
  using difference_type = std::ptrdiff_t;
  fwd_iterator() = default;
  explicit fwd_iterator(T* p) : p(p) {}
  T& operator*() const { return *p; }
  fwd_iterator& operator++() { ++p; return *this; }
  fwd_iterator operator++(int) { auto t = *this; ++p; return t; }
  friend bool operator==(fwd_iterator, fwd_iterator) = default;
};
static_assert(std::forward_iterator<fwd_iterator<int>>);
static_assert(!std::bidirectional_iterator<fwd_iterator<int>>);

// An iterator that is not a forward iterator.
using input_iterator = std::ranges::iterator_t<std::ranges::istream_view<int>>;
static_assert(std::input_iterator<input_iterator>);
static_assert(!std::forward_iterator<input_iterator>);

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

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("selection_sort sorts standard containers",
                           "[selection]",
                           (std::vector, std::deque, std::list, std::forward_list),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("selection_sort works with other iterator kinds", "[selection]") {
  SECTION("C array via pointers") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::selection_sort(std::begin(a), std::end(a), std::less<>{});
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
    rf::selection_sort(v.rbegin(), v.rend(), std::less<>{});
    CHECK(std::ranges::is_sorted(v, std::greater<>{}));
  }
  SECTION("forward-only iterator") {
    auto const input = GENERATE(from_range(input_shapes()));
    CAPTURE(input);
    std::vector<int> v = input;
    rf::selection_sort(fwd_iterator(v.data()), fwd_iterator(v.data() + v.size()), std::less<>{});
    std::vector<int> expected = input;
    std::ranges::sort(expected);
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    // std::ranges::iter_swap exchanges the bits, not the proxies
    rf::selection_sort(v.begin(), v.end());
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

// must be a template so that an unsatisfied constraint makes the requires-expression false
template<typename I>
constexpr bool selection_sortable = requires(I b, I e) {
  rf::selection_sort(b, e, std::less<>{});
};

TEST_CASE("selection_sort accepts forward iterators, not input iterators", "[selection]") {
  STATIC_CHECK(selection_sortable<std::forward_list<int>::iterator>);
  STATIC_CHECK(selection_sortable<fwd_iterator<int>>);
  STATIC_CHECK_FALSE(selection_sortable<input_iterator>);
}

TEST_CASE("selection_sort handles value types with restrictions", "[selection]") {
  SECTION("move-only") {
    std::vector<std::unique_ptr<int>> v;
    for (int n : random_ints(30, 7, 100)) v.push_back(std::make_unique<int>(n));
    auto less = [](auto const& a, auto const& b) { return *a < *b; };
    rf::selection_sort(v.begin(), v.end(), less);
    CHECK(std::ranges::is_sorted(v, less));
    CHECK(std::ranges::none_of(v, [](auto const& p) { return p == nullptr; }));
  }
  SECTION("not default-constructible") {
    std::vector<no_default> v;
    for (int n : random_ints(30, 8, 100)) v.emplace_back(n);
    check_sort(v, [](no_default const& a, no_default const& b) { return a.v < b.v; });
  }
}

TEST_CASE("selection_sort is not stable", "[selection]") {
  auto by_key = [](keyed const& a, keyed const& b) { return a.key < b.key; };
  SECTION("the first swap moves an element past an equivalent one") {
    std::vector<keyed> v = {{1, 0}, {1, 1}, {0, 2}};
    rf::selection_sort(v, by_key);
    CHECK(v == std::vector<keyed>{{0, 2}, {1, 1}, {1, 0}});
  }
  SECTION("equivalent elements are ordered as by the reference") {
    auto const input = GENERATE(from_range(input_shapes()));
    CAPTURE(input);
    std::vector<keyed> v;
    for (int i = 0; int n : input) v.push_back({n % 5, i++});
    // check_sort compares whole elements (key and tag) with the reference's output
    check_sort(v, by_key);
  }
}

TEST_CASE("selection_sort accepts different comparators", "[selection]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  SECTION("std::less<int>") { check_sort(input, std::less<int>{}); }
  SECTION("std::greater<>") { check_sort(input, std::greater<>{}); }
  SECTION("std::ranges::less") { check_sort(input, std::ranges::less{}); }
  SECTION("lambda") { check_sort(input, [](int a, int b) { return a > b; }); }
  SECTION("function pointer") { check_sort(input, &int_less); }
  SECTION("stateful functor") { check_sort(input, mod_less{7}); }
}

TEST_CASE("selection_sort comparison and swap counts do not depend on the input", "[selection]") {
  std::size_t comparisons = 0;
  std::size_t swaps = 0;
  swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
  auto less = [&](observed const& a, observed const& b) { ++comparisons; return a < b; };
  auto sort = [&](std::vector<int>& v) {
    comparisons = swaps = 0;
    std::vector<observed> w = observe(v, counting_swap);
    rf::selection_sort(w.begin(), w.end(), less);
    v = values(w);
  };
  auto const n = GENERATE(std::size_t{0}, 1, 2, 10, 100);
  CAPTURE(n);
  std::vector<int> v(n);

  SECTION("sorted input") { std::iota(v.begin(), v.end(), 0); }
  SECTION("reversed input") { std::iota(v.rbegin(), v.rend(), 0); }
  SECTION("all equal") { std::ranges::fill(v, 5); }
  SECTION("random input") { v = random_ints(n, 3, 10); }

  sort(v);
  CHECK(std::ranges::is_sorted(v));
  // N(N-1)/2 comparisons, N swaps (including self-swaps)
  CHECK(comparisons == n * (n - 1) / 2);
  CHECK(swaps == n);
}

TEST_CASE("selection_sort swaps the first minimum of the suffix with the first element of the suffix",
          "[selection]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<observed> v;
  std::ptrdiff_t k = 0;
  bool ok = true;
  swap_observer const checked_swap = [&](observed const& x, observed const& y) {
    observed const* first = v.data();
    observed const* min = &*std::ranges::min_element(v.begin() + k, v.end(), std::less<>{});
    ok = ok && &y - first == k && &x == min;
    ++k;
  };
  v = observe(input, checked_swap);
  rf::selection_sort(v.begin(), v.end());
  CHECK(ok);
  CHECK(k == std::ssize(input));
  CHECK(std::ranges::is_sorted(v, std::less<>{}));
}

TEST_CASE("selection_sort leaves elements outside the range untouched", "[selection]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::selection_sort(b, e, std::less<>{});
  CHECK(std::ranges::is_sorted(b, e));
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

// Default arguments, sentinels and the range version.

namespace {

// Sentinel of a null-terminated character string.
struct null_sentinel {
  friend bool operator==(char* p, null_sentinel) { return *p == '\0'; }
};
static_assert(std::sentinel_for<null_sentinel, char*>);

std::vector<int> sorted(std::vector<int> v, auto less) {
  std::ranges::sort(v, less);
  return v;
}

template<typename R, typename... Args>
constexpr bool range_sortable = requires(R&& r, Args... args) {
  rf::selection_sort(std::forward<R>(r), args...);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("selection_sort default arguments", "[selection][defaults]",
                           (std::vector, std::deque, std::list, std::forward_list),
                           (int, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  auto c = to_container<TestType>(input);
  std::vector<typename TestType::value_type> expected(c.begin(), c.end());

  SECTION("default comparator") {
    reference_selection_sort(expected, std::less<>{});
    rf::selection_sort(c.begin(), c.end());
  }
  SECTION("custom comparator") {
    reference_selection_sort(expected, std::greater<>{});
    rf::selection_sort(c.begin(), c.end(), std::greater<>{});
  }
  CHECK(std::ranges::equal(c, expected));
}

TEST_CASE("selection_sort uses the swap found by argument-dependent lookup", "[selection][defaults]") {
  std::size_t swaps = 0;
  swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
  std::vector<int> const input = random_ints(30, 11, 100);
  std::vector<observed> v = observe(input, counting_swap);
  rf::selection_sort(v.begin(), v.end());
  CHECK(std::ranges::is_sorted(v, std::less<>{}));
  CHECK(swaps == input.size());
}

TEST_CASE("selection_sort accepts mutable function objects", "[selection]") {
  std::vector<int> v = random_ints(30, 12, 100);
  auto const expected = sorted(v, std::less<>{});
  std::size_t n = 0;
  auto less = [n](int a, int b) mutable { ++n; return a < b; };
  SECTION("iterator version") { rf::selection_sort(v.begin(), v.end(), less); }
  SECTION("range version") { rf::selection_sort(v, less); }
  CHECK(v == expected);
}

TEST_CASE("selection_sort with a sentinel", "[selection][sentinel]") {
  SECTION("null-terminated string") {
    auto const s = GENERATE(as<std::string>{}, "", "a", "ba", "abc", "cba", "hello world", "zzzaaa");
    CAPTURE(s);
    std::string buf = s + '\0' + "tail";
    rf::selection_sort(buf.data(), null_sentinel{});
    std::string expected = s;
    std::ranges::sort(expected);
    CHECK(buf == expected + '\0' + "tail");
  }
  SECTION("counted iterator over a forward list") {
    std::vector<int> const input = random_ints(20, 13, 100);
    auto const count = GENERATE(0, 1, 2, 10, 20);
    CAPTURE(count);
    std::forward_list<int> l(input.begin(), input.end());
    rf::selection_sort(std::counted_iterator(l.begin(), count), std::default_sentinel);
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + count);
    CHECK(std::ranges::equal(l, expected));
  }
  SECTION("elements past the sentinel are neither compared nor swapped") {
    char buf[] = {'c', 'b', 'a', '\0', 'z', 'y'};
    std::size_t comparisons = 0;
    auto less = [&](char a, char b) { ++comparisons; return a < b; };
    rf::selection_sort(+buf, null_sentinel{}, less);
    CHECK(std::string_view(buf, 6) == std::string_view("abc\0zy", 6));
    CHECK(comparisons == 3);
  }
}

TEMPLATE_PRODUCT_TEST_CASE("selection_sort range version sorts standard containers",
                           "[selection][range]",
                           (std::vector, std::deque, std::list, std::forward_list),
                           (int, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  auto c = to_container<TestType>(input);
  std::vector<typename TestType::value_type> expected(c.begin(), c.end());

  SECTION("default comparator") {
    reference_selection_sort(expected, std::less<>{});
    rf::selection_sort(c);
  }
  SECTION("custom comparator") {
    reference_selection_sort(expected, std::greater<>{});
    rf::selection_sort(c, std::greater<>{});
  }
  CHECK(std::ranges::equal(c, expected));
}

TEST_CASE("selection_sort range version on other ranges", "[selection][range]") {
  std::vector<int> const input = random_ints(30, 14, 100);

  SECTION("C array") {
    int a[] = {5, 3, 9, 1, 1, 0, 7};
    rf::selection_sort(a);
    CHECK(std::ranges::equal(a, std::array{0, 1, 1, 3, 5, 7, 9}));
  }
  SECTION("std::array") {
    std::array a = {5, 3, 9, 1, 1, 0, 7};
    rf::selection_sort(a);
    CHECK(a == std::array{0, 1, 1, 3, 5, 7, 9});
  }
  SECTION("subrange with a sentinel") {
    std::string buf("hello\0tail", 10);
    rf::selection_sort(std::ranges::subrange(buf.data(), null_sentinel{}));
    CHECK(buf == std::string("ehllo") + '\0' + "tail");
  }
  SECTION("counted view over a forward list") {
    std::forward_list<int> l(input.begin(), input.end());
    rf::selection_sort(std::views::counted(l.begin(), 10));
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(std::ranges::equal(l, expected));
  }
  SECTION("comparison and swap counts are those of the iterator version") {
    std::size_t comparisons = 0;
    std::size_t swaps = 0;
    swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
    std::vector<observed> v = observe(input, counting_swap);
    rf::selection_sort(v, [&](observed const& a, observed const& b) { ++comparisons; return a < b; });
    CHECK(comparisons == 30 * 29 / 2);
    CHECK(swaps == 30);
    CHECK(std::ranges::is_sorted(v, std::less<>{}));
  }
}

TEST_CASE("selection_sort range version on rvalue ranges", "[selection][range]") {
  std::vector<int> const input = random_ints(30, 15, 100);
  std::vector<int> v = input;

  SECTION("reverse view sorts in descending order") {
    rf::selection_sort(v | std::views::reverse);
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("take view sorts a prefix") {
    rf::selection_sort(std::views::take(v, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + 10);
    CHECK(v == expected);
  }
  SECTION("drop view sorts a suffix") {
    rf::selection_sort(std::views::drop(v, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin() + 10, expected.end());
    CHECK(v == expected);
  }
  SECTION("std::span") {
    rf::selection_sort(std::span(v).subspan(5, 10));
    std::vector<int> expected = input;
    std::sort(expected.begin() + 5, expected.begin() + 15);
    CHECK(v == expected);
  }
  SECTION("subrange") {
    rf::selection_sort(std::ranges::subrange(v.begin(), v.end()), std::greater<>{});
    CHECK(v == sorted(input, std::greater<>{}));
  }
  SECTION("temporary container") {
    // the result is lost, but the call is valid and must sort
    std::size_t swaps = 0;
    swap_observer const counting_swap = [&](observed const&, observed const&) { ++swaps; };
    rf::selection_sort(observe(input, counting_swap));
    CHECK(swaps == input.size());
  }
}

TEST_CASE("selection_sort range version constraints", "[selection][range]") {
  STATIC_CHECK(range_sortable<std::vector<int>&>);
  STATIC_CHECK(range_sortable<std::vector<int>>);
  STATIC_CHECK(range_sortable<std::list<int>&>);
  STATIC_CHECK(range_sortable<std::forward_list<int>&>);
  STATIC_CHECK(range_sortable<int (&)[3]>);
  STATIC_CHECK(range_sortable<std::vector<int>&, std::greater<>>);
  STATIC_CHECK(range_sortable<std::span<int>>);
  STATIC_CHECK(range_sortable<std::ranges::subrange<char*, null_sentinel>>);
  STATIC_CHECK_FALSE(range_sortable<std::ranges::istream_view<int>&>);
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
constexpr bool iterators_sortable = requires(I b, S e) { rf::selection_sort(b, e); };

TEST_CASE("selection_sort iterator version constraints", "[selection]") {
  STATIC_CHECK(iterators_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(iterators_sortable<std::forward_list<int>::iterator>);
  STATIC_CHECK(iterators_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(iterators_sortable<input_iterator, std::default_sentinel_t>);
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
  reference_selection_sort(expected, less);
  rf::selection_sort_indirect(c.begin(), c.end(), [&](auto p, auto q) { return less(*p, *q); }, iter_swap);
  CHECK(std::ranges::equal(c, expected));
}

// A call to the comparator ('<') or the swapper ('s'), with the positions of its arguments.
struct event {
  char kind;
  std::ptrdiff_t p;
  std::ptrdiff_t q;
  friend bool operator==(event const&, event const&) = default;
};

std::vector<event> events_of_kind(std::vector<event> const& events, char kind) {
  std::vector<event> result;
  std::ranges::copy_if(events, std::back_inserter(result), [&](event const& x) { return x.kind == kind; });
  return result;
}

template<typename I, typename S = I, typename Less = decltype(iter_less), typename Swap = decltype(iter_swap)>
constexpr bool indirect_sortable = requires(I b, S e, Less less, Swap swap) {
  rf::selection_sort_indirect(b, e, less, swap);
};

} // namespace

TEMPLATE_PRODUCT_TEST_CASE("selection_sort_indirect sorts standard containers",
                           "[selection][indirect]",
                           (std::vector, std::deque, std::list, std::forward_list),
                           (int, double, std::string)) {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  check_sort_indirect(to_container<TestType>(input), std::less<>{});
}

TEST_CASE("selection_sort_indirect makes the same calls as selection_sort", "[selection][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);

  std::vector<event> expected;
  observed const* base = nullptr;
  swap_observer const record_swap = [&](observed const& x, observed const& y) {
    expected.push_back({'s', &x - base, &y - base});
  };
  std::vector<observed> v = observe(input, record_swap);
  base = v.data();
  rf::selection_sort(v.begin(), v.end(), [&](observed const& x, observed const& y) {
    expected.push_back({'<', &x - base, &y - base});
    return x < y;
  });

  std::vector<int> w = input;
  std::vector<event> actual;
  auto const b = w.begin();
  rf::selection_sort_indirect(w.begin(), w.end(),
    [&](auto p, auto q) { actual.push_back({'<', p - b, q - b}); return *p < *q; },
    [&](auto p, auto q) { actual.push_back({'s', p - b, q - b}); std::ranges::iter_swap(p, q); });

  // the standard specifies the swaps and the number of comparisons
  CHECK(events_of_kind(actual, 's') == events_of_kind(expected, 's'));
  CHECK(events_of_kind(actual, '<').size() == events_of_kind(expected, '<').size());
#if defined(__GLIBCXX__) || defined(_LIBCPP_VERSION)
  // libstdc++'s and libc++'s std::ranges::min_element compare each element with the current minimum, in order
  CHECK(actual == expected);
#endif
  CHECK(w == values(v));
}

TEST_CASE("selection_sort_indirect compares with the current minimum and swaps it with the first element "
          "of the suffix", "[selection][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<int> v = input;
  auto const b = v.begin();
  auto const e = v.end();
  std::ptrdiff_t k = 0; // position of the first element of the suffix
  bool ok = true;
  rf::selection_sort_indirect(b, e,
    [&](auto p, auto q) { ok = ok && k <= q - b && q < p && p < e; return *p < *q; },
    [&](auto p, auto q) {
      ok = ok && q - b == k && p == std::ranges::min_element(q, e);
      ++k;
      std::ranges::iter_swap(p, q);
    });
  CHECK(ok);
  CHECK(k == std::ssize(input));
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("selection_sort_indirect comparison and swap counts do not depend on the input",
          "[selection][indirect]") {
  std::size_t comparisons = 0;
  std::size_t swaps = 0;
  auto const n = GENERATE(std::size_t{0}, 1, 2, 10, 100);
  CAPTURE(n);
  std::vector<int> v(n);

  SECTION("sorted input") { std::iota(v.begin(), v.end(), 0); }
  SECTION("reversed input") { std::iota(v.rbegin(), v.rend(), 0); }
  SECTION("all equal") { std::ranges::fill(v, 5); }
  SECTION("random input") { v = random_ints(n, 3, 10); }

  rf::selection_sort_indirect(v.begin(), v.end(),
    [&](auto p, auto q) { ++comparisons; return *p < *q; },
    [&](auto p, auto q) { ++swaps; std::ranges::iter_swap(p, q); });
  CHECK(std::ranges::is_sorted(v));
  CHECK(comparisons == n * (n - 1) / 2);
  CHECK(swaps == n);
}

TEST_CASE("selection_sort_indirect leaves elements outside the range untouched", "[selection][indirect]") {
  std::vector<int> const input = random_ints(20, 5, 100);
  std::vector<int> v = input;
  auto b = v.begin() + 3;
  auto e = v.end() - 2;
  rf::selection_sort_indirect(b, e, iter_less, iter_swap);
  CHECK(std::ranges::is_sorted(b, e));
  CHECK(std::equal(v.begin(), b, input.begin()));
  CHECK(std::equal(e, v.end(), input.end() - 2));
  std::vector<int> inside(b, e), expected(input.begin() + 3, input.end() - 2);
  std::ranges::sort(expected);
  CHECK(inside == expected);
}

TEST_CASE("selection_sort_indirect works with other iterator kinds", "[selection][indirect]") {
  std::vector<int> const input = random_ints(30, 11, 50);
  std::vector<int> expected = input;
  std::ranges::sort(expected);
  SECTION("raw pointers") {
    int a[30];
    std::ranges::copy(input, a);
    rf::selection_sort_indirect(std::begin(a), std::end(a), iter_less, iter_swap);
    CHECK(std::ranges::equal(a, expected));
  }
  SECTION("reverse iterators") {
    std::vector<int> v = input;
    rf::selection_sort_indirect(v.rbegin(), v.rend(), iter_less, iter_swap);
    CHECK(std::ranges::equal(v | std::views::reverse, expected));
  }
  SECTION("minimal forward iterator") {
    std::vector<int> v = input;
    rf::selection_sort_indirect(fwd_iterator(v.data()), fwd_iterator(v.data() + v.size()),
                                iter_less, iter_swap);
    CHECK(v == expected);
  }
  SECTION("proxy iterator: std::vector<bool>") {
    std::vector v = {true, false, true, true, false, false, true, false};
    rf::selection_sort_indirect(v.begin(), v.end(), iter_less, iter_swap);
    CHECK(v == std::vector{false, false, false, false, true, true, true, true});
  }
}

TEST_CASE("selection_sort_indirect with a sentinel", "[selection][indirect][sentinel]") {
  SECTION("null-terminated string") {
    auto const s = GENERATE(as<std::string>{}, "", "a", "ba", "abc", "cba", "hello world", "zzzaaa");
    CAPTURE(s);
    std::string buf = s + '\0' + "tail";
    rf::selection_sort_indirect(buf.data(), null_sentinel{}, iter_less, iter_swap);
    std::string expected = s;
    std::ranges::sort(expected);
    CHECK(buf == expected + '\0' + "tail");
  }
  SECTION("counted iterator over a forward list") {
    std::vector<int> const input = random_ints(20, 13, 100);
    auto const count = GENERATE(0, 1, 2, 10, 20);
    CAPTURE(count);
    std::forward_list<int> l(input.begin(), input.end());
    rf::selection_sort_indirect(std::counted_iterator(l.begin(), count), std::default_sentinel,
                                iter_less, iter_swap);
    std::vector<int> expected = input;
    std::sort(expected.begin(), expected.begin() + count);
    CHECK(std::ranges::equal(l, expected));
  }
}

TEST_CASE("selection_sort_indirect orders equivalent elements as selection_sort", "[selection][indirect]") {
  auto const input = GENERATE(from_range(input_shapes()));
  CAPTURE(input);
  std::vector<keyed> v;
  for (int i = 0; int n : input) v.push_back({n % 5, i++});
  check_sort_indirect(v, [](keyed const& a, keyed const& b) { return a.key < b.key; });
}

// The positions given to the comparator and swapper let them act on other sequences than [b, e).
TEST_CASE("selection_sort_indirect sorts parallel sequences", "[selection][indirect]") {
  std::vector<int> keys = random_ints(30, 17, 10);
  std::vector<std::string> values;
  for (int k : keys) values.push_back(std::to_string(k));
  std::vector<std::size_t> positions(keys.size());
  std::iota(positions.begin(), positions.end(), 0);

  std::vector<int> expected_keys = keys;
  std::ranges::sort(expected_keys);

  // Sort `positions`, an index range, by comparing and swapping `keys` and `values`.
  auto const b = positions.begin();
  rf::selection_sort_indirect(b, positions.end(),
    [&](auto p, auto q) { return keys[p - b] < keys[q - b]; },
    [&](auto p, auto q) {
      std::swap(keys[p - b], keys[q - b]);
      std::swap(values[p - b], values[q - b]);
    });

  CHECK(keys == expected_keys);
  for (std::size_t i = 0; i < keys.size(); ++i) CHECK(values[i] == std::to_string(keys[i]));
}

TEST_CASE("selection_sort_indirect accepts mutable function objects", "[selection][indirect]") {
  std::vector<int> v = random_ints(20, 7, 100);
  auto less = [n = 0](auto p, auto q) mutable { ++n; return *p < *q; };
  auto swap = [n = 0](auto p, auto q) mutable { ++n; std::ranges::iter_swap(p, q); };
  rf::selection_sort_indirect(v.begin(), v.end(), less, swap);
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("selection_sort_indirect constraints", "[selection][indirect]") {
  STATIC_CHECK(indirect_sortable<std::vector<int>::iterator>);
  STATIC_CHECK(indirect_sortable<std::list<int>::iterator>);
  STATIC_CHECK(indirect_sortable<std::forward_list<int>::iterator>);
  STATIC_CHECK(indirect_sortable<char*, null_sentinel>);
  STATIC_CHECK_FALSE(indirect_sortable<input_iterator, std::default_sentinel_t>);
  STATIC_CHECK_FALSE(indirect_sortable<std::vector<int>::const_iterator>);
  STATIC_CHECK_FALSE(indirect_sortable<int const*>);
  STATIC_CHECK_FALSE(indirect_sortable<std::ranges::iterator_t<std::ranges::iota_view<int, int>>>);
  // comparator and swapper take iterators, not elements
  using I = std::vector<int>::iterator;
  STATIC_CHECK_FALSE(indirect_sortable<I, I, decltype(&int_less), decltype(iter_swap)>);
  STATIC_CHECK_FALSE(indirect_sortable<I, I, decltype(iter_less), decltype(swap_values)>);
}

// Function objects allowed by the constraints, and range version of selection_sort_indirect.

namespace {

// Can only be called as an lvalue, which is how the algorithms call their function objects.
struct lvalue_only_iter_less {
  template<typename I> bool operator()(I p, I q) & { return *p < *q; }
  template<typename I> bool operator()(I p, I q) && = delete;
};

template<typename R>
constexpr bool range_indirect_sortable = requires(R&& r) { rf::selection_sort_indirect(std::forward<R>(r)); };

} // namespace

TEST_CASE("selection_sort_indirect accepts function objects callable only as lvalues", "[selection][indirect]") {
  std::vector<int> v = random_ints(30, 14, 100);
  rf::selection_sort_indirect(v.begin(), v.end(), lvalue_only_iter_less{});
  CHECK(std::ranges::is_sorted(v));
}

TEST_CASE("selection_sort_indirect range version", "[selection][indirect][range]") {
  std::vector<int> const input = random_ints(30, 14, 100);
  SECTION("vector") {
    std::vector<int> v = input;
    rf::selection_sort_indirect(v);
    CHECK(std::ranges::is_sorted(v));
    CHECK(std::ranges::is_permutation(v, input));
  }
  SECTION("forward_list") {
    std::forward_list<int> l(input.begin(), input.end());
    rf::selection_sort_indirect(l);
    CHECK(std::ranges::is_sorted(l));
    CHECK(std::ranges::is_permutation(l, input));
  }
  STATIC_CHECK(range_indirect_sortable<std::vector<int>&>);
  STATIC_CHECK(range_indirect_sortable<std::forward_list<int>&>);
  STATIC_CHECK_FALSE(range_indirect_sortable<std::vector<int> const&>);
  STATIC_CHECK_FALSE(range_indirect_sortable<std::ranges::iota_view<int, int>>);
}
