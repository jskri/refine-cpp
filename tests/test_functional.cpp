#include <catch2/catch_test_macros.hpp>

#include <concepts>
#include <functional>
#include <iterator>
#include <type_traits>

#include <refine/functional.hpp>

namespace {

using rf::detail::iter_less_from;
using std::invocable;

/////////////////////////////////////////////
// iter_less_from: transparent wrapper of a comparator of values
/////////////////////////////////////////////

constexpr auto nc_less = [](int& x, int& y) { return x < y; };            // non-const references
constexpr auto c_less = [](int const& x, int const& y) { return x < y; }; // const references
constexpr auto rv_less = [](int&& x, int const& y) { return x < y; };     // rvalue value
using NC = iter_less_from<int*, std::remove_const_t<decltype(nc_less)>>;
using C = iter_less_from<int*, std::remove_const_t<decltype(c_less)>>;
using RV = iter_less_from<int*, std::remove_const_t<decltype(rv_less)>>;

// Two iterators, possibly of different types.
static_assert(invocable<NC&, int*, int*>);
static_assert(invocable<C&, int*, int const*>);
static_assert(!invocable<NC&, int*, int const*>); // nc_less cannot take *q: int const&

// A value and an iterator: the constness and value category of the value are forwarded.
static_assert(invocable<NC&, int&, int*>);
static_assert(!invocable<NC&, int const&, int*>);
static_assert(!invocable<NC&, int, int*>);
static_assert(invocable<C&, int&, int*>);
static_assert(invocable<C&, int const&, int*>);
static_assert(invocable<C&, int, int*>);
static_assert(invocable<RV&, int, int*>);
static_assert(!invocable<RV&, int&, int*>);

// Only values of I are accepted (no conversion).
static_assert(!invocable<C&, long&, int*>);

// The constness and value category of the wrapper are forwarded to the comparator.
struct non_const_only {
  bool operator()(int x, int y) { return x < y; }
};
struct lvalue_only {
  bool operator()(int x, int y) & { return x < y; }
  bool operator()(int, int) && = delete;
};
struct rvalue_only {
  bool operator()(int x, int y) && { return x < y; }
};
static_assert(invocable<iter_less_from<int*, non_const_only>&, int*, int*>);
static_assert(!invocable<iter_less_from<int*, non_const_only> const&, int*, int*>);
static_assert(invocable<iter_less_from<int*, std::less<>> const&, int*, int*>);
static_assert(invocable<iter_less_from<int*, lvalue_only>&, int*, int*>);
static_assert(!invocable<iter_less_from<int*, lvalue_only>, int*, int*>);
static_assert(invocable<iter_less_from<int*, rvalue_only>, int, int*>);
static_assert(!invocable<iter_less_from<int*, rvalue_only>&, int, int*>);

// A value type that is itself an iterator (sorting a vector<int*>): no ambiguity.
using P = iter_less_from<int**, std::less<>>;
static_assert(invocable<P&, int*&, int**>);
static_assert(invocable<P&, int* const&, int**>);
static_assert(invocable<P&, int*, int**>);
static_assert(invocable<P&, int**, int**>);

// Usable in constant expressions.
constexpr bool iter_less_from_constexpr() {
  int a[2]{1, 2};
  int v = 0;
  iter_less_from<int*, std::less<>> less{};
  return less(a, a + 1) && less(v, a) && ! less(a + 1, a);
}
static_assert(iter_less_from_constexpr());

// make_iter_less accepts comparators taking non-const references.
static_assert(std::same_as<decltype(rf::make_iter_less<int*>(nc_less)), NC>);

} // namespace

TEST_CASE("iter_less_from: a value that is an iterator is compared as a value") {
  int a[2]{0, 0};
  int* p[2]{a + 1, a}; // p[0] > p[1]
  P less{};
  int* v = a + 1;
  CHECK(! less(v, p + 1)); // a+1 < a is false: v is compared as a value, not dereferenced
  CHECK(less(p + 1, p));   // a < a+1
  int* w = a;
  CHECK(less(w, p));       // a < a+1
}

TEST_CASE("iter_less_from: non-const comparator called with values and iterators") {
  int a[3]{3, 1, 2};
  auto less = rf::make_iter_less<int*>(nc_less);
  CHECK(less(a + 1, a));
  CHECK(! less(a, a + 1));
  int v = 2;
  CHECK(less(v, a));
  CHECK(! less(v, a + 1));
}
