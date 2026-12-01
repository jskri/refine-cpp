#include "refine/sllist.hpp"
#include "test_helpers.hpp"
#include <catch2/catch_test_macros.hpp>
#include <array>
#include <limits>
#include <compare>
#include <cstddef>
#include <iterator>
#include <memory>
#include <memory_resource>
#include <new>
#include <ranges>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

// Tests are ordered so that a feature is only used once it has been tested.
// Only preconditions of models/sllist/main.tla are respected: e.g. no
// insertion/erasure after end(), erase_range_after(b, e) with b strictly
// before e.

namespace sl = rf::sl;
using namespace std::string_literals;

///////////////////////////////////////////////////////////////////////////////
// Test helpers
///////////////////////////////////////////////////////////////////////////////

namespace {

using test_helpers::AllocState;
using test_helpers::CountingAlloc;
using test_helpers::CA;
using test_helpers::CAFresh;
using test_helpers::CAPocca;
using test_helpers::CAPocma;
using test_helpers::CAPocs;

// memory_resource counting live bytes, to test std::pmr allocators.
struct CountingResource : std::pmr::memory_resource {
  long live = 0;
private:
  void* do_allocate(std::size_t bytes, std::size_t align) override {
    live += static_cast<long>(bytes);
    return std::pmr::new_delete_resource()->allocate(bytes, align);
  }
  void do_deallocate(void* p, std::size_t bytes, std::size_t align) override {
    live -= static_cast<long>(bytes);
    std::pmr::new_delete_resource()->deallocate(p, bytes, align);
  }
  bool do_is_equal(std::pmr::memory_resource const& o) const noexcept override {
    return this == &o;
  }
};

template<typename T> using PmrAlloc = std::pmr::polymorphic_allocator<sl::node<T>>;

// Equivalence is not equality: only `key` takes part in comparisons.
struct Keyed {
  int key;
  int payload;
  friend bool operator==(Keyed const& a, Keyed const& b) {return a.key == b.key;}
  friend std::weak_ordering operator<=>(Keyed const& a, Keyed const& b) {return a.key <=> b.key;}
};

// Only operator< (comparing `key` only), no == nor <=>.
struct LessOnly {
  int key;
  int payload;
  friend bool operator<(LessOnly const& a, LessOnly const& b) {return a.key < b.key;}
};

// Only operator== (comparing `key` only).
struct EqOnly {
  int key;
  int payload;
  friend bool operator==(EqOnly const& a, EqOnly const& b) {return a.key == b.key;}
};

struct NoOps {};

// Unary & is unusable: taking the address requires std::addressof.
struct AddrOverload {
  int v;
  void operator&() const = delete;
};

constexpr double qnan = std::numeric_limits<double>::quiet_NaN();

template<typename L> concept HasLess = requires(L const& l) {{l < l} -> std::same_as<bool>;};
template<typename L> concept HasThreeWay = requires(L const& l) {l <=> l;};

struct MoveOnly {
  std::unique_ptr<int> p;
  explicit MoveOnly(int i) : p(std::make_unique<int>(i)) {}
  friend bool operator==(MoveOnly const& a, MoveOnly const& b) {return *a.p == *b.p;}
};

struct NoDefault {
  int v;
  explicit NoDefault(int i) : v(i) {}
  friend bool operator==(NoDefault const&, NoDefault const&) = default;
};

// Copy construction and copy assignment throw once `copies_left` reaches 0.
// No move operations: moving copies.
struct Thrower {
  static inline int copies_left = -1; // -1: never throw
  int v;
  Thrower(int i) : v(i) {} // NOLINT(google-explicit-constructor)
  Thrower(Thrower const& o) : v(o.v) {tick();}
  Thrower& operator=(Thrower const& o) {tick(); v = o.v; return *this;}
  ~Thrower() = default;
  friend bool operator==(Thrower const&, Thrower const&) = default;
  static void tick() {
    if (copies_left == 0) throw std::runtime_error("Thrower copy");
    if (copies_left > 0) --copies_left;
  }
};

// Disarm Thrower on scope exit, whatever happens.
struct ThrowerGuard {
  ThrowerGuard() = default;
  ThrowerGuard(ThrowerGuard const&) = delete;
  ThrowerGuard& operator=(ThrowerGuard const&) = delete;
  ~ThrowerGuard() {Thrower::copies_left = -1;}
};

} // namespace

///////////////////////////////////////////////////////////////////////////////
// Default construction and observers
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: default construct, element type without any operator") {
  sl::list<NoOps> l; // does compile
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: default construct, begin == end") {
  sl::list<int> l;
  REQUIRE(l.begin() == l.end());
}

TEST_CASE("sl::list: default construct, cbegin == cend") {
  sl::list<int> l;
  REQUIRE(l.cbegin() == l.cend());
}

TEST_CASE("sl::list: default construct, const list begin == end") {
  sl::list<int> const l;
  REQUIRE(l.begin() == l.end());
}

TEST_CASE("sl::list: default construct, empty") {
  sl::list<int> l;
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: allocator construct, get_allocator") {
  CA<int> a;
  sl::list<int, CA<int>> l(a);
  REQUIRE(l.empty());
  REQUIRE(l.get_allocator() == a);
  REQUIRE(a.state->total == 0);
}

TEST_CASE("sl::list: default construct, default allocator") {
  sl::list<int, CA<int>> l1, l2;
  REQUIRE(l1.get_allocator() != l2.get_allocator());
}

///////////////////////////////////////////////////////////////////////////////
// push_front (first way to fill a list)
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: push_front, to empty") {
  sl::list<int> l;
  auto it = l.push_front(23); // {23}
  REQUIRE(it == l.begin());
  REQUIRE(*it == 23);
  REQUIRE(! l.empty());
  REQUIRE(++l.begin() == l.end());
}

TEST_CASE("sl::list: push_front, to not empty") {
  sl::list<int> l;
  l.push_front(23);
  auto it = l.push_front(45); // {45, 23}
  REQUIRE(it == l.begin());
  REQUIRE(*l.begin() == 45);
  REQUIRE(*++l.begin() == 23);
  REQUIRE(++ ++l.begin() == l.end());
}

TEST_CASE("sl::list: push_front, returned iterators are stable") {
  sl::list<int> l;
  auto it1 = l.push_front(1);
  auto it2 = l.push_front(2); // {2, 1}
  REQUIRE(*it1 == 1);
  REQUIRE(*it2 == 2);
  REQUIRE(++it2 == it1);
}

TEST_CASE("sl::list: push_front, uses the allocator") {
  CA<int> a;
  sl::list<int, CA<int>> l(a);
  l.push_front(1);
  l.push_front(2);
  REQUIRE(a.state->live == 2);
  REQUIRE(a.state->total == 2);
}

///////////////////////////////////////////////////////////////////////////////
// Iterators
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: iterator concepts") {
  static_assert(std::forward_iterator<sl::list<int>::iterator>);
  static_assert(std::forward_iterator<sl::list<int>::const_iterator>);
  static_assert(std::ranges::forward_range<sl::list<int>>);
  static_assert(std::ranges::forward_range<sl::list<int> const>);
  static_assert(std::same_as<std::iter_reference_t<sl::list<int>::iterator>, int&>);
  static_assert(std::same_as<std::iter_reference_t<sl::list<int>::const_iterator>, int const&>);
  static_assert(std::same_as<std::ranges::iterator_t<sl::list<int> const>, sl::list<int>::const_iterator>);
  static_assert(std::convertible_to<sl::list<int>::iterator, sl::list<int>::const_iterator>);
  static_assert(! std::convertible_to<sl::list<int>::const_iterator, sl::list<int>::iterator>);
}

TEST_CASE("sl::list: iterator, pre-increment") {
  sl::list<int> l;
  l.push_front(2);
  l.push_front(1); // {1, 2}
  auto it = l.begin();
  auto& r = ++it;
  REQUIRE(&r == &it);
  REQUIRE(*it == 2);
}

TEST_CASE("sl::list: iterator, post-increment") {
  sl::list<int> l;
  l.push_front(2);
  l.push_front(1); // {1, 2}
  auto it = l.begin();
  auto old = it++;
  REQUIRE(*old == 1);
  REQUIRE(*it == 2);
  REQUIRE(it++ != l.end());
  REQUIRE(it == l.end());
}

TEST_CASE("sl::list: iterator, default constructed iterators are equal") {
  REQUIRE(sl::list<int>::iterator{} == sl::list<int>::iterator{});
  REQUIRE(sl::list<int>::const_iterator{} == sl::list<int>::const_iterator{});
}

TEST_CASE("sl::list: iterator, mutable") {
  sl::list<int> l;
  l.push_front(57);
  l.push_front(43);
  l.push_front(12); // {12, 43, 57}
  auto it = l.begin();
  *it = 98;
  ++it; ++it;
  *it = -62;
  REQUIRE(*l.begin() == 98);
  REQUIRE(*++l.begin() == 43);
  REQUIRE(*++ ++l.begin() == -62);
}

TEST_CASE("sl::list: iterator, cbegin") {
  sl::list<int> l;
  l.push_front(43);
  l.push_front(12); // {12, 43}
  auto it = l.cbegin();
  static_assert(std::same_as<decltype(it), sl::list<int>::const_iterator>);
  REQUIRE(*it == 12); ++it;
  REQUIRE(*it == 43); ++it;
  REQUIRE(it == l.cend());
}

TEST_CASE("sl::list: iterator, from const list") {
  sl::list<int> l;
  l.push_front(43);
  l.push_front(12); // {12, 43}
  auto const& cl = l;
  auto it = cl.begin();
  static_assert(std::same_as<decltype(it), sl::list<int>::const_iterator>);
  REQUIRE(*it == 12); ++it;
  REQUIRE(*it == 43); ++it;
  REQUIRE(it == cl.end());
}

TEST_CASE("sl::list: iterator, compares with const_iterator") {
  sl::list<int> l;
  l.push_front(1);
  REQUIRE(l.begin() == l.cbegin());
  REQUIRE(l.cbegin() == l.begin());
  REQUIRE(l.end() == l.cend());
  REQUIRE(l.begin() != l.cend());
  sl::list<int>::const_iterator ci = l.begin();
  REQUIRE(ci == l.cbegin());
}

TEST_CASE("sl::list: iterator, range-for") {
  sl::list<int> l;
  l.push_front(3);
  l.push_front(2);
  l.push_front(1);
  int expected = 1;
  for (int i : l) {
    REQUIRE(i == expected++);
  }
  REQUIRE(expected == 4);
}

TEST_CASE("sl::list: iterator, operator-> types") {
  using It = sl::list<Keyed>::iterator;
  using CIt = sl::list<Keyed>::const_iterator;
  static_assert(std::same_as<decltype(std::declval<It const&>().operator->()), Keyed*>);
  static_assert(std::same_as<decltype(std::declval<CIt const&>().operator->()), Keyed const*>);
  static_assert(std::same_as<decltype((std::declval<It const&>()->key)), int&>);
  static_assert(std::same_as<decltype((std::declval<CIt const&>()->key)), int const&>);
}

TEST_CASE("sl::list: iterator, operator-> reads members") {
  sl::list<Keyed> l;
  l.push_front({2, 20});
  l.push_front({1, 10}); // {{1, 10}, {2, 20}}
  REQUIRE(l.begin()->key == 1);
  REQUIRE(l.begin()->payload == 10);
  REQUIRE((++l.begin())->key == 2);
  REQUIRE((++l.begin())->payload == 20);
}

TEST_CASE("sl::list: iterator, operator-> points to the element") {
  sl::list<int> l;
  auto it = l.push_front(1);
  sl::list<int>::const_iterator cit = it;
  REQUIRE(it.operator->() == &*it);
  REQUIRE(cit.operator->() == &*cit);
  int* p = it.operator->();
  l.push_front(2);
  l.push_front(3); // {3, 2, 1}
  REQUIRE(it.operator->() == p);
  REQUIRE(*p == 1);
}

TEST_CASE("sl::list: iterator, operator-> mutable") {
  sl::list<Keyed> l;
  l.push_front({2, 20});
  l.push_front({1, 10}); // {{1, 10}, {2, 20}}
  l.begin()->payload = 99;
  (++l.begin())->key = 7;
  REQUIRE((*l.begin()).payload == 99);
  REQUIRE((*++l.begin()).key == 7);
}

namespace {
template<typename It> concept AssignableThroughArrow = requires(It it) {it->key = 1;};
} // namespace

TEST_CASE("sl::list: iterator, operator-> on const_iterator") {
  static_assert(AssignableThroughArrow<sl::list<Keyed>::iterator>);
  static_assert(! AssignableThroughArrow<sl::list<Keyed>::const_iterator>);
  sl::list<Keyed> l;
  l.push_front({1, 10});
  REQUIRE(l.cbegin()->key == 1);
  auto const& cl = l;
  REQUIRE(cl.begin()->payload == 10);
}

TEST_CASE("sl::list: iterator, operator-> calls member functions") {
  sl::list<std::string> l;
  l.push_front("");
  l.push_front("abc"); // {"abc", ""}
  REQUIRE(l.begin()->size() == 3);
  REQUIRE(l.cbegin()->size() == 3);
  REQUIRE((++l.cbegin())->empty());
  l.begin()->append("de");
  REQUIRE(*l.begin() == "abcde");
}

TEST_CASE("sl::list: iterator, operator-> with overloaded unary &") {
  sl::list<AddrOverload> l;
  l.push_front({42});
  REQUIRE(l.begin()->v == 42);
  REQUIRE(l.cbegin()->v == 42);
}

// From now on, lists are checked through vectors.
template<typename T, typename A>
std::vector<T> toVec(sl::list<T, A> const& l) {
  std::vector<T> v;
  for (auto const& x : l) v.push_back(x);
  return v;
}

///////////////////////////////////////////////////////////////////////////////
// initializer_list and range constructors
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: initializer list construct") {
  sl::list l{12, 43, 57};
  REQUIRE(toVec(l) == std::vector{12, 43, 57});
}

TEST_CASE("sl::list: initializer list construct, single") {
  sl::list l{12};
  REQUIRE(toVec(l) == std::vector{12});
}

TEST_CASE("sl::list: initializer list construct, empty") {
  sl::list l(std::initializer_list<int>{});
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: initializer list construct, converting values") {
  sl::list<std::string> l{"ab", "", "cde"};
  REQUIRE(toVec(l) == std::vector{"ab"s, ""s, "cde"s});
}

TEST_CASE("sl::list: initializer list construct, with allocator") {
  CA<int> a;
  sl::list l({1, 2, 3}, a);
  static_assert(std::same_as<decltype(l), sl::list<int, CA<int>>>);
  REQUIRE(l.get_allocator() == a);
  REQUIRE(a.state->live == 3);
  REQUIRE(toVec(l) == std::vector{1, 2, 3});
}

TEST_CASE("sl::list: range construct") {
  std::vector vec{12, 43, 57};
  sl::list l(std::from_range, vec);
  REQUIRE(toVec(l) == vec);
}

TEST_CASE("sl::list: range construct, empty") {
  sl::list l(std::from_range, std::vector<int>{});
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: range construct, converting values") {
  sl::list<double> l(std::from_range, std::array{1, 2});
  REQUIRE(toVec(l) == std::vector{1.0, 2.0});
}

TEST_CASE("sl::list: range construct, input-only view") {
  auto r = std::views::iota(1, 8) | std::views::filter([](int i) {return i % 2 == 0;});
  sl::list l(std::from_range, r);
  REQUIRE(toVec(l) == std::vector{2, 4, 6});
}

TEST_CASE("sl::list: range construct, with allocator") {
  CA<int> a;
  sl::list l(std::from_range, std::array{1, 2}, a);
  static_assert(std::same_as<decltype(l), sl::list<int, CA<int>>>);
  REQUIRE(l.get_allocator() == a);
  REQUIRE(a.state->live == 2);
  REQUIRE(toVec(l) == std::vector{1, 2});
}

template<typename R>
concept range_deducible = requires(R&& r) {sl::list(std::from_range, std::forward<R>(r));};

TEST_CASE("sl::list: deduction guides, initializer list and range") {
  using V = std::vector<int>;
  // initializer list
  static_assert(std::same_as<decltype(sl::list{1, 2}), sl::list<int>>);
  static_assert(std::same_as<decltype(sl::list{1}), sl::list<int>>);
  static_assert(std::same_as<decltype(sl::list(std::initializer_list<long>{})), sl::list<long>>);
  static_assert(std::same_as<decltype(sl::list{"ab"s}), sl::list<std::string>>);
  static_assert(std::same_as<decltype(sl::list{"ab", "c"}), sl::list<char const*>>); // as std::forward_list
  static_assert(std::same_as<decltype(sl::list({1, 2}, CA<int>{})), sl::list<int, CA<int>>>);
  // range: value type, whatever the reference and constness
  static_assert(std::same_as<decltype(sl::list(std::from_range, std::declval<V&>())), sl::list<int>>);
  static_assert(std::same_as<decltype(sl::list(std::from_range, std::declval<V const&>())), sl::list<int>>);
  static_assert(std::same_as<decltype(sl::list(std::from_range, std::declval<V>())), sl::list<int>>);
  static_assert(std::same_as<decltype(sl::list(std::from_range, std::array{1.0})), sl::list<double>>);
  static_assert(std::same_as<decltype(sl::list(std::from_range, std::views::iota(1, 3))), sl::list<int>>);
  static_assert(std::same_as<decltype(sl::list(std::from_range, std::declval<V&>(), CA<int>{})),
                             sl::list<int, CA<int>>>);
  static_assert(range_deducible<V&>);
  static_assert(! range_deducible<int>);
}

///////////////////////////////////////////////////////////////////////////////
// push_range_front
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: push_range_front, empty to empty") {
  sl::list<int> l;
  auto it = l.push_range_front(std::vector<int>{});
  REQUIRE(l.empty());
  REQUIRE(it == l.end()); // spec: Begin(<<>>) = end
}

TEST_CASE("sl::list: push_range_front, empty to not empty") {
  sl::list l{98, 102, -3};
  auto it = l.push_range_front(std::vector<int>{});
  REQUIRE(toVec(l) == std::vector{98, 102, -3});
  REQUIRE(it == l.begin()); // spec: Begin(l)
}

TEST_CASE("sl::list: push_range_front, to empty") {
  sl::list<int> l;
  auto it = l.push_range_front(std::vector{98, 102, -3});
  REQUIRE(toVec(l) == std::vector{98, 102, -3});
  REQUIRE(it == ++ ++l.begin()); // last inserted
}

TEST_CASE("sl::list: push_range_front, to not empty") {
  sl::list l{45, 23, 89};
  auto it = l.push_range_front(std::array{98, 102, -3});
  REQUIRE(toVec(l) == std::vector{98, 102, -3, 45, 23, 89});
  REQUIRE(*it == -3);
  REQUIRE(*++it == 45); // linked to old head
}

TEST_CASE("sl::list: push_range_front, single value") {
  sl::list l{45};
  auto it = l.push_range_front(std::array{98});
  REQUIRE(toVec(l) == std::vector{98, 45});
  REQUIRE(it == l.begin());
}

TEST_CASE("sl::list: push_range_front, twice") {
  sl::list<int> l;
  auto it = l.push_range_front(std::array{8, 2}); // {8, 2}, it on 2
  REQUIRE(*it == 2);
  it = l.push_range_front(std::array{7, 4}); // {7, 4, 8, 2}, it on 4
  REQUIRE(toVec(l) == std::vector{7, 4, 8, 2});
  REQUIRE(*it == 4);
}

TEST_CASE("sl::list: push_range_front, self") {
  sl::list l{1, 2, 3};
  auto old_begin = l.begin();
  auto it = l.push_range_front(l);
  REQUIRE(toVec(l) == std::vector{1, 2, 3, 1, 2, 3});
  REQUIRE(*it == 3);
  REQUIRE(++it == old_begin); // old nodes are kept
}

TEST_CASE("sl::list: push_range_front, empty self") {
  sl::list<int> l;
  auto it = l.push_range_front(l);
  REQUIRE(l.empty());
  REQUIRE(it == l.end());
}

TEST_CASE("sl::list: push_range_front, input-only view") {
  sl::list l{0};
  l.push_range_front(std::views::iota(1, 4) | std::views::filter([](int) {return true;}));
  REQUIRE(toVec(l) == std::vector{1, 2, 3, 0});
}

TEST_CASE("sl::list: push_range_front, converting values") {
  sl::list l{0L};
  l.push_range_front(std::array{1, 2});
  REQUIRE(toVec(l) == std::vector{1L, 2L, 0L});
}

TEST_CASE("sl::list: push_range_front, existing nodes are kept") {
  sl::list l{1, 2};
  auto b = l.begin();
  l.push_range_front(std::array{8, 9});
  REQUIRE(*b == 1);
  REQUIRE(b == ++ ++l.begin());
}

///////////////////////////////////////////////////////////////////////////////
// pop_front
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: pop_front, empty") {
  sl::list<int> l;
  REQUIRE(l.pop_front() == std::nullopt);
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: pop_front, single") {
  sl::list l{45};
  REQUIRE(l.pop_front() == 45);
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: pop_front, until empty") {
  sl::list l{45, 23, 89};
  REQUIRE(l.pop_front() == 45);
  REQUIRE(toVec(l) == std::vector{23, 89});
  REQUIRE(l.pop_front() == 23);
  REQUIRE(l.pop_front() == 89);
  REQUIRE(l.pop_front() == std::nullopt);
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: pop_front, other nodes are kept") {
  sl::list l{45, 23, 89};
  auto second = ++l.begin();
  l.pop_front();
  REQUIRE(l.begin() == second);
}

TEST_CASE("sl::list: pop_front, frees the node") {
  CA<int> a;
  sl::list l({1, 2}, a);
  l.pop_front();
  REQUIRE(a.state->live == 1);
}

///////////////////////////////////////////////////////////////////////////////
// insert_after
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: insert_after, single, after begin") {
  sl::list l{23};
  auto it = l.insert_after(l.begin(), 45);
  REQUIRE(toVec(l) == std::vector{23, 45});
  REQUIRE(*it == 45);
  REQUIRE(it == ++l.begin());
}

TEST_CASE("sl::list: insert_after, begin") {
  sl::list l{7, 4, 8};
  auto it = l.insert_after(l.begin(), 1);
  REQUIRE(toVec(l) == std::vector{7, 1, 4, 8});
  REQUIRE(*it == 1);
  REQUIRE(*++it == 4);
}

TEST_CASE("sl::list: insert_after, middle") {
  sl::list l{7, 4, 8};
  auto it = l.insert_after(++l.begin(), 1);
  REQUIRE(toVec(l) == std::vector{7, 4, 1, 8});
  REQUIRE(*it == 1);
}

TEST_CASE("sl::list: insert_after, last") {
  sl::list<int> l;
  auto last = l.push_range_front(std::array{7, 4, 8});
  auto it = l.insert_after(last, 1);
  REQUIRE(toVec(l) == std::vector{7, 4, 8, 1});
  REQUIRE(++it == l.end());
}

TEST_CASE("sl::list: insert_after, chaining returned iterators") {
  sl::list<int> l;
  auto it = l.push_range_front(std::array{7, 4}); // {7, 4}, it on 4
  auto it2 = l.insert_after(it, 8);   // {7, 4, 8}, it2 on 8
  it2 = l.insert_after(it2, 2);       // {7, 4, 8, 2}, it2 on 2
  it = l.insert_after(it, 1);         // {7, 4, 1, 8, 2}, it on 1
  it = l.insert_after(it, 9);         // {7, 4, 1, 9, 8, 2}, it on 9
  REQUIRE(toVec(l) == std::vector{7, 4, 1, 9, 8, 2});
  REQUIRE(*it == 9);
  REQUIRE(*it2 == 2);
}

///////////////////////////////////////////////////////////////////////////////
// insert_range_after
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: insert_range_after, empty range") {
  sl::list l{1, 5, 3};
  auto it = l.insert_range_after(++l.begin(), std::vector<int>{});
  REQUIRE(toVec(l) == std::vector{1, 5, 3});
  REQUIRE(it == ++l.begin()); // spec: addr
}

TEST_CASE("sl::list: insert_range_after, begin") {
  sl::list l{1, 5, 3};
  auto it = l.insert_range_after(l.begin(), std::array{9, -1});
  REQUIRE(toVec(l) == std::vector{1, 9, -1, 5, 3});
  REQUIRE(*it == -1);
  REQUIRE(*++it == 5);
}

TEST_CASE("sl::list: insert_range_after, middle") {
  sl::list l{7, 4, 8, 2};
  auto it = l.insert_range_after(++l.begin(), std::vector{1, 9, 3});
  REQUIRE(toVec(l) == std::vector{7, 4, 1, 9, 3, 8, 2});
  REQUIRE(*it == 3);
}

TEST_CASE("sl::list: insert_range_after, last") {
  sl::list<int> l;
  auto last = l.push_range_front(std::array{1, 5});
  auto it = l.insert_range_after(last, std::array{9, -1});
  REQUIRE(toVec(l) == std::vector{1, 5, 9, -1});
  REQUIRE(++it == l.end());
}

TEST_CASE("sl::list: insert_range_after, single target") {
  sl::list l{4};
  l.insert_range_after(l.begin(), std::vector{1, 5, 3});
  REQUIRE(toVec(l) == std::vector{4, 1, 5, 3});
}

TEST_CASE("sl::list: insert_range_after, single value") {
  sl::list l{4, 2};
  auto it = l.insert_range_after(l.begin(), std::array{1});
  REQUIRE(toVec(l) == std::vector{4, 1, 2});
  REQUIRE(it == ++l.begin());
}

TEST_CASE("sl::list: insert_range_after, self") {
  sl::list l{1, 2, 3};
  auto it = l.insert_range_after(l.begin(), l);
  REQUIRE(toVec(l) == std::vector{1, 1, 2, 3, 2, 3});
  REQUIRE(*it == 3);
  REQUIRE(*++it == 2);
}

TEST_CASE("sl::list: insert_range_after, self, after last") {
  sl::list<int> l;
  auto last = l.push_range_front(std::array{1, 2});
  l.insert_range_after(last, l);
  REQUIRE(toVec(l) == std::vector{1, 2, 1, 2});
}

TEST_CASE("sl::list: insert_range_after, input-only view") {
  sl::list l{0, 9};
  l.insert_range_after(l.begin(), std::views::iota(1, 4) | std::views::filter([](int) {return true;}));
  REQUIRE(toVec(l) == std::vector{0, 1, 2, 3, 9});
}

TEST_CASE("sl::list: insert_range_after, uses the list allocator") {
  CA<int> a;
  sl::list l({1}, a);
  l.insert_range_after(l.begin(), std::array{2, 3});
  REQUIRE(a.state->live == 3);
}

///////////////////////////////////////////////////////////////////////////////
// erase_after
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: erase_after, begin") {
  sl::list l{12, 43, 57};
  auto it = l.erase_after(l.begin());
  REQUIRE(toVec(l) == std::vector{12, 57});
  REQUIRE(*it == 57);
}

TEST_CASE("sl::list: erase_after, before last") {
  sl::list l{12, 43, 57};
  auto it = l.erase_after(++l.begin());
  REQUIRE(toVec(l) == std::vector{12, 43});
  REQUIRE(it == l.end());
}

TEST_CASE("sl::list: erase_after, last") {
  sl::list<int> l;
  auto last = l.push_range_front(std::array{12, 43, 57});
  REQUIRE(l.erase_after(last) == l.end());
  REQUIRE(toVec(l) == std::vector{12, 43, 57});
}

TEST_CASE("sl::list: erase_after, single") {
  sl::list l{12};
  REQUIRE(l.erase_after(l.begin()) == l.end());
  REQUIRE(toVec(l) == std::vector{12});
}

TEST_CASE("sl::list: erase_after, frees the node") {
  CA<int> a;
  sl::list l({1, 2, 3}, a);
  l.erase_after(l.begin());
  REQUIRE(a.state->live == 2);
}

///////////////////////////////////////////////////////////////////////////////
// erase_range_after
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: erase_range_after, middle") {
  sl::list l{23, 67, 11, 78, 5, 8};
  auto b = ++l.begin();
  auto e = ++ ++ ++ ++ ++l.begin();
  REQUIRE(*b == 67);
  REQUIRE(*e == 8);
  auto it = l.erase_range_after(b, e);
  REQUIRE(toVec(l) == std::vector{23, 67, 8});
  REQUIRE(it == e);
}

TEST_CASE("sl::list: erase_range_after, single element range") {
  sl::list l{23, 67, 11};
  auto e = ++ ++l.begin();
  auto it = l.erase_range_after(l.begin(), e);
  REQUIRE(toVec(l) == std::vector{23, 11});
  REQUIRE(it == e);
}

TEST_CASE("sl::list: erase_range_after, empty range, middle") {
  sl::list l{23, 67, 11, 78, 5, 8};
  auto b = ++l.begin();
  auto e = ++ ++l.begin();
  auto it = l.erase_range_after(b, e);
  REQUIRE(toVec(l) == std::vector{23, 67, 11, 78, 5, 8});
  REQUIRE(it == e);
}

TEST_CASE("sl::list: erase_range_after, empty range, end") {
  sl::list l{23, 67};
  auto last = ++l.begin();
  auto it = l.erase_range_after(last, l.end());
  REQUIRE(toVec(l) == std::vector{23, 67});
  REQUIRE(it == l.end());
}

TEST_CASE("sl::list: erase_range_after, to end") {
  sl::list l{23, 67, 11, 78};
  auto it = l.erase_range_after(++l.begin(), l.end());
  REQUIRE(toVec(l) == std::vector{23, 67});
  REQUIRE(it == l.end());
}

TEST_CASE("sl::list: erase_range_after, begin to end") {
  sl::list l{23, 67, 11, 78};
  auto it = l.erase_range_after(l.begin(), l.end());
  REQUIRE(toVec(l) == std::vector{23});
  REQUIRE(it == l.end());
}

TEST_CASE("sl::list: erase_range_after, single list, begin to end") {
  sl::list l{23};
  auto it = l.erase_range_after(l.begin(), l.end());
  REQUIRE(toVec(l) == std::vector{23});
  REQUIRE(it == l.end());
}

TEST_CASE("sl::list: erase_range_after, frees the nodes") {
  CA<int> a;
  sl::list l({1, 2, 3, 4}, a);
  l.erase_range_after(l.begin(), l.end());
  REQUIRE(a.state->live == 1);
}

///////////////////////////////////////////////////////////////////////////////
// splice_after
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: splice_after, middle") {
  sl::list l{1, 2, 3, 4};
  sl::list src{7, 8, 9, 6};
  auto it = ++ ++l.begin();
  auto e = ++ ++ ++src.begin();
  REQUIRE(*it == 3);
  REQUIRE(*e == 6);
  l.splice_after(it, src, src.begin(), e);
  REQUIRE(toVec(l) == std::vector{1, 2, 3, 8, 9, 4});
  REQUIRE(toVec(src) == std::vector{7, 6});
}

TEST_CASE("sl::list: splice_after, to src end") {
  sl::list l{1, 2, 3, 4};
  sl::list src{7, 8, 9};
  l.splice_after(++ ++l.begin(), src, src.begin(), src.end());
  REQUIRE(toVec(l) == std::vector{1, 2, 3, 8, 9, 4});
  REQUIRE(toVec(src) == std::vector{7});
}

TEST_CASE("sl::list: splice_after, after last") {
  sl::list<int> l;
  auto last = l.push_range_front(std::array{1, 2});
  sl::list src{7, 8, 9};
  l.splice_after(last, src, src.begin(), src.end());
  REQUIRE(toVec(l) == std::vector{1, 2, 8, 9});
  REQUIRE(toVec(src) == std::vector{7});
}

TEST_CASE("sl::list: splice_after, begin") {
  sl::list l{1, 2};
  sl::list src{7, 8, 9};
  l.splice_after(l.begin(), src, src.begin(), src.end());
  REQUIRE(toVec(l) == std::vector{1, 8, 9, 2});
  REQUIRE(toVec(src) == std::vector{7});
}

TEST_CASE("sl::list: splice_after, single element range") {
  sl::list l{1, 2};
  sl::list src{7, 8, 9};
  l.splice_after(l.begin(), src, src.begin(), ++ ++src.begin());
  REQUIRE(toVec(l) == std::vector{1, 8, 2});
  REQUIRE(toVec(src) == std::vector{7, 9});
}

TEST_CASE("sl::list: splice_after, empty range, middle") {
  sl::list l{1, 2};
  sl::list src{7, 8, 9};
  l.splice_after(l.begin(), src, src.begin(), ++src.begin());
  REQUIRE(toVec(l) == std::vector{1, 2});
  REQUIRE(toVec(src) == std::vector{7, 8, 9});
}

TEST_CASE("sl::list: splice_after, empty range, end") {
  sl::list l{1, 2};
  sl::list<int> src;
  auto last = src.push_range_front(std::array{7, 8});
  l.splice_after(l.begin(), src, last, src.end());
  REQUIRE(toVec(l) == std::vector{1, 2});
  REQUIRE(toVec(src) == std::vector{7, 8});
}

TEST_CASE("sl::list: splice_after, single target") {
  sl::list l{1};
  sl::list src{7, 8, 9};
  l.splice_after(l.begin(), src, src.begin(), src.end());
  REQUIRE(toVec(l) == std::vector{1, 8, 9});
  REQUIRE(toVec(src) == std::vector{7});
}

TEST_CASE("sl::list: splice_after, nodes are kept") {
  sl::list l{1, 2};
  sl::list src{7, 8, 9};
  auto first = ++src.begin();
  auto second = ++ ++src.begin();
  l.splice_after(l.begin(), src, src.begin(), src.end());
  REQUIRE(++l.begin() == first);
  REQUIRE(++ ++l.begin() == second);
  REQUIRE(*first == 8);
  REQUIRE(*second == 9);
  REQUIRE(*++second == 2);
}

TEST_CASE("sl::list: splice_after, no allocation nor deallocation") {
  CA<int> a;
  {
    sl::list l({1, 2}, a), src({7, 8, 9}, a);
    REQUIRE(a.state->total == 5);
    l.splice_after(l.begin(), src, src.begin(), src.end());
    REQUIRE(a.state->total == 5);
    REQUIRE(a.state->live == 5);
  }
  REQUIRE(a.state->live == 0);
}

// Same list (beyond the spec). constexpr: a leaked node would fail to compile.
constexpr bool splice_after_same_list_at_b() {
  sl::list l{1, 2, 3, 4};
  l.splice_after(l.begin(), l, l.begin(), l.end()); // it == b: no-op
  return l == sl::list{1, 2, 3, 4};
}

constexpr bool splice_after_same_list_at_e() {
  sl::list l{1, 2, 3, 4};
  auto e = std::next(l.begin(), 3); // on 4
  l.splice_after(e, l, l.begin(), e); // moves {2, 3} after 4
  return l == sl::list{1, 4, 2, 3};
}

constexpr bool splice_after_same_list_after_e() {
  sl::list l{1, 2, 3, 4, 5};
  auto e = std::next(l.begin(), 2); // on 3
  l.splice_after(std::next(e), l, l.begin(), e); // moves {2} after 4
  return l == sl::list{1, 3, 4, 2, 5};
}

TEST_CASE("sl::list: splice_after, same list") {
  STATIC_REQUIRE(splice_after_same_list_at_b());
  STATIC_REQUIRE(splice_after_same_list_at_e());
  STATIC_REQUIRE(splice_after_same_list_after_e());
}

///////////////////////////////////////////////////////////////////////////////
// clear
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: clear") {
  sl::list l{12, 43, 57};
  l.clear();
  REQUIRE(l.empty());
  REQUIRE(l.begin() == l.end());
}

TEST_CASE("sl::list: clear, empty") {
  sl::list<int> l;
  l.clear();
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: clear, then reuse") {
  sl::list l{12, 43, 57};
  l.clear();
  l.push_front(1);
  REQUIRE(toVec(l) == std::vector{1});
}

TEST_CASE("sl::list: clear, frees the nodes") {
  CA<int> a;
  sl::list l({1, 2, 3}, a);
  l.clear();
  REQUIRE(a.state->live == 0);
}

TEST_CASE("sl::list: destructor frees the nodes") {
  CA<int> a;
  {
    sl::list l({1, 2, 3}, a);
  }
  REQUIRE(a.state->live == 0);
}

///////////////////////////////////////////////////////////////////////////////
// reverse
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: reverse") {
  sl::list l{12, 43, 57, 8};
  l.reverse();
  REQUIRE(toVec(l) == std::vector{8, 57, 43, 12});
}

TEST_CASE("sl::list: reverse, empty") {
  sl::list<int> l;
  l.reverse();
  REQUIRE(l.empty());
}

TEST_CASE("sl::list: reverse, single") {
  sl::list l{12};
  l.reverse();
  REQUIRE(toVec(l) == std::vector{12});
}

TEST_CASE("sl::list: reverse, two") {
  sl::list l{12, 43};
  l.reverse();
  REQUIRE(toVec(l) == std::vector{43, 12});
}

TEST_CASE("sl::list: reverse, twice") {
  sl::list l{12, 43, 57};
  l.reverse();
  l.reverse();
  REQUIRE(toVec(l) == std::vector{12, 43, 57});
}

TEST_CASE("sl::list: reverse, nodes are kept") {
  sl::list l{12, 43, 57};
  auto first = l.begin();
  auto second = ++l.begin();
  auto third = ++ ++l.begin();
  l.reverse();
  REQUIRE(l.begin() == third);
  REQUIRE(++l.begin() == second);
  REQUIRE(++ ++l.begin() == first);
  REQUIRE(++first == l.end());
}

///////////////////////////////////////////////////////////////////////////////
// Comparisons: ==, !=
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: ==, availability depends on element type") {
  static_assert(! std::equality_comparable<sl::list<NoOps>>);
  static_assert(std::equality_comparable<sl::list<EqOnly>>);
}

TEST_CASE("sl::list: ==, equal") {
  sl::list l1{2, 54, 89};
  sl::list l2{2, 54, 89};
  REQUIRE(l1 == l2);
  REQUIRE_FALSE(l1 != l2);
}

TEST_CASE("sl::list: ==, both empty") {
  sl::list<int> l1, l2;
  REQUIRE(l1 == l2);
}

TEST_CASE("sl::list: ==, empty and not empty") {
  sl::list<int> l1, l2{1};
  REQUIRE(l1 != l2);
  REQUIRE(l2 != l1);
}

TEST_CASE("sl::list: ==, self") {
  sl::list l{2, 54, 89};
  REQUIRE(l == l);
}

TEST_CASE("sl::list: ==, not equal, same length") {
  sl::list l1{2, 54, 89};
  sl::list l2{2, 54, 90};
  REQUIRE(l1 != l2);
}

TEST_CASE("sl::list: ==, not equal, first differs") {
  sl::list l1{1, 54, 89};
  sl::list l2{2, 54, 89};
  REQUIRE(l1 != l2);
}

TEST_CASE("sl::list: ==, not equal, first shorter") {
  sl::list l1{2, 54};
  sl::list l2{2, 54, 89};
  REQUIRE(l1 != l2);
}

TEST_CASE("sl::list: ==, not equal, second shorter") {
  sl::list l1{2, 54, 89};
  sl::list l2{2, 54};
  REQUIRE(l1 != l2);
}

TEST_CASE("sl::list: ==, different element types") {
  sl::list l1{2, 54};
  sl::list l2{2L, 54L};
  sl::list l3{2.0, 54.5};
  REQUIRE(l1 == l2);
  REQUIRE(l2 == l1);
  REQUIRE(l1 != l3);
}

TEST_CASE("sl::list: ==, different allocator types") {
  sl::list l1{2, 54};
  sl::list<int, CA<int>> l2{2, 54};
  REQUIRE(l1 == l2);
  REQUIRE(l2 == l1);
}

TEST_CASE("sl::list: ==, equivalence, not identity") {
  sl::list l1{Keyed{1, 10}, Keyed{2, 20}};
  sl::list l2{Keyed{1, 11}, Keyed{2, 21}};
  REQUIRE(l1 == l2);
}

TEST_CASE("sl::list: ==, only element == required") {
  sl::list l1{EqOnly{1, 10}};
  sl::list l2{EqOnly{1, 11}};
  sl::list l3{EqOnly{2, 10}};
  REQUIRE(l1 == l2);
  REQUIRE(l1 != l3);
}

TEST_CASE("sl::list: ==, NaN") {
  sl::list l{qnan};
  REQUIRE(l != l);
}

///////////////////////////////////////////////////////////////////////////////
// Comparisons: <
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: <, availability depends on element type") {
  static_assert(! HasLess<sl::list<NoOps>>);
  static_assert(! HasLess<sl::list<EqOnly>>);
  static_assert(HasLess<sl::list<LessOnly>>);
  static_assert(! HasThreeWay<sl::list<LessOnly>>);
}

TEST_CASE("sl::list: <, same length, last less") {
  sl::list l1{2, 54, 80};
  sl::list l2{2, 54, 89};
  REQUIRE(l1 < l2);
  REQUIRE_FALSE(l2 < l1);
}

TEST_CASE("sl::list: <, first less, rest greater") {
  sl::list l1{1, 99};
  sl::list l2{2, 0};
  REQUIRE(l1 < l2);
}

TEST_CASE("sl::list: <, equal") {
  sl::list l1{2, 54, 89};
  sl::list l2{2, 54, 89};
  REQUIRE_FALSE(l1 < l2);
  REQUIRE_FALSE(l2 < l1);
}

TEST_CASE("sl::list: <, self") {
  sl::list l{2, 54};
  REQUIRE_FALSE(l < l);
}

TEST_CASE("sl::list: <, first shorter (prefix)") {
  sl::list l1{2, 54};
  sl::list l2{2, 54, 89};
  REQUIRE(l1 < l2);
  REQUIRE_FALSE(l2 < l1);
}

TEST_CASE("sl::list: <, empty") {
  sl::list<int> l1, l2{0};
  REQUIRE(l1 < l2);
  REQUIRE_FALSE(l2 < l1);
  REQUIRE_FALSE(l1 < l1);
}

TEST_CASE("sl::list: <, only element < required") {
  sl::list l1{LessOnly{1, 0}};
  sl::list l2{LessOnly{1, 0}, LessOnly{2, 0}};
  REQUIRE(l1 < l2);
}

TEST_CASE("sl::list: <, equivalence, not identity") {
  sl::list l1{LessOnly{1, 10}};
  sl::list l2{LessOnly{1, 20}};
  REQUIRE_FALSE(l1 < l2);
  REQUIRE_FALSE(l2 < l1);
}

TEST_CASE("sl::list: <, different element types") {
  sl::list l1{1, 2};
  sl::list l2{1.0, 2.5};
  REQUIRE(l1 < l2);
  REQUIRE_FALSE(l2 < l1);
}

TEST_CASE("sl::list: <, NaN") {
  sl::list l1{qnan}, l2{1.0};
  REQUIRE_FALSE(l1 < l2);
  REQUIRE_FALSE(l2 < l1);
}

///////////////////////////////////////////////////////////////////////////////
// Comparisons: <=> and derived operators
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: <=>, category follows element type") {
  static_assert(std::same_as<decltype(sl::list<int>{} <=> sl::list<int>{}), std::strong_ordering>);
  static_assert(std::same_as<decltype(sl::list<Keyed>{} <=> sl::list<Keyed>{}), std::weak_ordering>);
  static_assert(std::same_as<decltype(sl::list<double>{} <=> sl::list<double>{}), std::partial_ordering>);
}

TEST_CASE("sl::list: <=>, equal") {
  sl::list l1{1, 2}, l2{1, 2};
  REQUIRE((l1 <=> l2) == std::strong_ordering::equal);
}

TEST_CASE("sl::list: <=>, both empty") {
  sl::list<int> l1, l2;
  REQUIRE((l1 <=> l2) == std::strong_ordering::equal);
}

TEST_CASE("sl::list: <=>, empty and not empty") {
  sl::list<int> l1, l2{0};
  REQUIRE((l1 <=> l2) == std::strong_ordering::less);
  REQUIRE((l2 <=> l1) == std::strong_ordering::greater);
}

TEST_CASE("sl::list: <=>, self") {
  sl::list l{1, 2};
  REQUIRE((l <=> l) == std::strong_ordering::equal);
}

TEST_CASE("sl::list: <=>, less and greater") {
  sl::list l1{1, 2, 3}, l2{1, 3};
  REQUIRE((l1 <=> l2) == std::strong_ordering::less);
  REQUIRE((l2 <=> l1) == std::strong_ordering::greater);
}

TEST_CASE("sl::list: <=>, prefix") {
  sl::list l1{1, 2}, l2{1, 2, 0};
  REQUIRE((l1 <=> l2) == std::strong_ordering::less);
  REQUIRE((l2 <=> l1) == std::strong_ordering::greater);
}

TEST_CASE("sl::list: <=>, derived operators") {
  sl::list l1{1, 2}, l2{1, 3};
  REQUIRE(l2 > l1);
  REQUIRE(l1 <= l2);
  REQUIRE(l1 <= l1);
  REQUIRE(l2 >= l1);
  REQUIRE(l2 >= l2);
  REQUIRE_FALSE(l1 > l2);
  REQUIRE_FALSE(l1 >= l2);
}

TEST_CASE("sl::list: <=>, equivalence, not identity") {
  sl::list l1{Keyed{1, 10}, Keyed{2, 99}};
  sl::list l2{Keyed{1, 11}, Keyed{2, 0}};
  REQUIRE((l1 <=> l2) == std::weak_ordering::equivalent);
  REQUIRE(l1 <= l2);
  REQUIRE(l1 >= l2);
}

TEST_CASE("sl::list: <=>, equivalence, then less") {
  sl::list l1{Keyed{1, 10}, Keyed{2, 99}};
  sl::list l2{Keyed{1, 11}, Keyed{3, 0}};
  REQUIRE((l1 <=> l2) == std::weak_ordering::less);
}

TEST_CASE("sl::list: <=>, NaN is unordered") {
  sl::list l1{1.0, qnan}, l2{1.0, 2.0};
  REQUIRE((l1 <=> l2) == std::partial_ordering::unordered);
  REQUIRE((l1 <=> l1) == std::partial_ordering::unordered);
}

TEST_CASE("sl::list: <=>, NaN after a difference") {
  sl::list l1{1.0, qnan}, l2{2.0, qnan};
  REQUIRE((l1 <=> l2) == std::partial_ordering::less);
}

TEST_CASE("sl::list: <=>, different element types") {
  sl::list l1{1, 2};
  sl::list l2{1.0, 1.5};
  REQUIRE((l1 <=> l2) == std::partial_ordering::greater);
  REQUIRE((l2 <=> l1) == std::partial_ordering::less);
}

TEST_CASE("sl::list: <=>, different allocator types") {
  sl::list l1{1, 2};
  sl::list<int, CA<int>> l2{1, 3};
  REQUIRE((l1 <=> l2) == std::strong_ordering::less);
}

///////////////////////////////////////////////////////////////////////////////
// Copy, move and converting constructors
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: copy construct, empty") {
  sl::list<int> l1;
  sl::list l2(l1);
  REQUIRE(l1.empty());
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: copy construct, not empty") {
  sl::list l1{23, 67, 11};
  sl::list l2(l1);
  REQUIRE(toVec(l1) == std::vector{23, 67, 11});
  REQUIRE(toVec(l2) == std::vector{23, 67, 11});
}

TEST_CASE("sl::list: copy construct, independent copy") {
  sl::list l1{23, 67, 11};
  sl::list l2(l1);
  REQUIRE(l1.begin() != l2.begin());
  *l2.begin() = 0;
  l2.push_front(5);
  REQUIRE(toVec(l1) == std::vector{23, 67, 11});
  REQUIRE(toVec(l2) == std::vector{5, 0, 67, 11});
}

TEST_CASE("sl::list: copy construct, copies equivalent values as they are") {
  sl::list l1{Keyed{1, 10}};
  sl::list l2(l1);
  REQUIRE((*l2.begin()).payload == 10);
}

TEST_CASE("sl::list: copy construct, allocator from select_on_container_copy_construction") {
  CA<int> a;
  sl::list l1({1, 2}, a);
  sl::list l2(l1); // same allocator
  REQUIRE(l2.get_allocator() == a);
  REQUIRE(a.state->live == 4);

  CAFresh<int> fa;
  sl::list l3({1, 2}, fa);
  sl::list l4(l3); // new allocator
  REQUIRE(l4.get_allocator() != fa);
  REQUIRE(fa.state->live == 2);
  REQUIRE(l4.get_allocator().state->live == 2);
}

TEST_CASE("sl::list: copy construct, with allocator") {
  CA<int> a1, a2;
  sl::list l1({1, 2}, a1);
  sl::list l2(l1, a2);
  REQUIRE(l2.get_allocator() == a2);
  REQUIRE(toVec(l2) == std::vector{1, 2});
  REQUIRE(a1.state->live == 2);
  REQUIRE(a2.state->live == 2);
}

TEST_CASE("sl::list: copy construct, braced single list copies (no nesting)") {
  sl::list l1{1, 2};
  sl::list l2{l1};
  static_assert(std::same_as<decltype(l2), sl::list<int>>);
  REQUIRE(toVec(l2) == std::vector{1, 2});
}

TEST_CASE("sl::list: deduction guides, copy and move") {
  using L = sl::list<int, CA<int>>;
  static_assert(std::same_as<decltype(sl::list(std::declval<L&>())), L>);
  static_assert(std::same_as<decltype(sl::list(std::declval<L const&>())), L>);
  static_assert(std::same_as<decltype(sl::list(std::declval<L>())), L>);
  static_assert(std::same_as<decltype(sl::list{std::declval<L&>()}), L>);
  static_assert(std::same_as<decltype(sl::list(std::declval<L&>(), CA<int>{})), L>);
  // Two or more lists: a list of lists.
  static_assert(std::same_as<decltype(sl::list{std::declval<L&>(), std::declval<L&>()}), sl::list<L>>);
}

TEST_CASE("sl::list: move construct, empty") {
  sl::list<int> l1;
  sl::list l2(std::move(l1));
  REQUIRE(l1.empty()); // NOLINT(bugprone-use-after-move)
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: move construct, not empty") {
  sl::list l1{23, 67, 11};
  auto b = l1.begin();
  sl::list l2(std::move(l1));
  REQUIRE(l1.empty()); // NOLINT(bugprone-use-after-move)
  REQUIRE(toVec(l2) == std::vector{23, 67, 11});
  REQUIRE(l2.begin() == b); // nodes are stolen
}

TEST_CASE("sl::list: move construct, allocator is moved, no allocation") {
  CA<int> a;
  sl::list l1({1, 2}, a);
  sl::list l2(std::move(l1));
  REQUIRE(l2.get_allocator() == a);
  REQUIRE(a.state->total == 2);
}

TEST_CASE("sl::list: move construct, source is reusable") {
  CA<int> a;
  sl::list l1({1, 2}, a);
  sl::list l2(std::move(l1));
  l1.push_front(3); // NOLINT(bugprone-use-after-move)
  REQUIRE(toVec(l1) == std::vector{3});
  l1.clear();
  l2.clear();
  REQUIRE(a.state->live == 0);
}

TEST_CASE("sl::list: converting construct, element type") {
  sl::list l1{1, 2, 3};
  sl::list<long> l2(l1);
  REQUIRE(toVec(l2) == std::vector<long>{1, 2, 3});
  static_assert(! std::is_convertible_v<sl::list<int>, sl::list<long>>); // explicit
}

TEST_CASE("sl::list: converting construct, empty") {
  sl::list<int> l1;
  sl::list<long> l2(l1);
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: converting construct, allocator type") {
  CA<int> a;
  sl::list l1({1, 2}, a);
  sl::list<int> l2(l1);
  REQUIRE(toVec(l2) == std::vector{1, 2});
  REQUIRE(a.state->live == 2);
}

///////////////////////////////////////////////////////////////////////////////
// Copy assignment
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: copy assignment, to empty") {
  sl::list l1{23, 67, 11};
  sl::list<int> l2;
  l2 = l1;
  REQUIRE(toVec(l1) == std::vector{23, 67, 11});
  REQUIRE(toVec(l2) == std::vector{23, 67, 11});
}

TEST_CASE("sl::list: copy assignment, to shorter") {
  sl::list l1{23, 67, 11};
  sl::list l2{99, 88};
  l2 = l1;
  REQUIRE(toVec(l1) == std::vector{23, 67, 11});
  REQUIRE(toVec(l2) == std::vector{23, 67, 11});
}

TEST_CASE("sl::list: copy assignment, to longer") {
  sl::list l1{23, 67, 11};
  sl::list l2{99, 88, 77, 66, 55};
  l2 = l1;
  REQUIRE(toVec(l1) == std::vector{23, 67, 11});
  REQUIRE(toVec(l2) == std::vector{23, 67, 11});
}

TEST_CASE("sl::list: copy assignment, same length") {
  sl::list l1{23, 67};
  sl::list l2{99, 88};
  l2 = l1;
  REQUIRE(toVec(l2) == std::vector{23, 67});
}

TEST_CASE("sl::list: copy assignment, from empty") {
  sl::list<int> l1;
  sl::list l2{23, 55, 78};
  l2 = l1;
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: copy assignment, both empty") {
  sl::list<int> l1, l2;
  l2 = l1;
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: copy assignment, self") {
  sl::list l{23, 55, 78};
  auto& r = (l = l);
  REQUIRE(&r == &l);
  REQUIRE(toVec(l) == std::vector{23, 55, 78});
}

TEST_CASE("sl::list: copy assignment, returns *this") {
  sl::list<int> l1{1}, l2;
  auto& r = (l2 = l1);
  REQUIRE(&r == &l2);
}

TEST_CASE("sl::list: copy assignment, copies equivalent values as they are") {
  sl::list l1{Keyed{1, 10}};
  sl::list l2{Keyed{1, 20}};
  l2 = l1;
  REQUIRE((*l2.begin()).payload == 10);
}

TEST_CASE("sl::list: copy assignment, reuses nodes (to longer)") {
  CA<int> a;
  sl::list l1({1, 2}, a);
  sl::list l2({7, 8, 9}, a);
  auto b2 = l2.begin();
  auto total = a.state->total;
  l2 = l1;
  REQUIRE(toVec(l2) == std::vector{1, 2});
  REQUIRE(l2.begin() == b2);
  REQUIRE(a.state->total == total); // no allocation
  REQUIRE(a.state->live == 4);
}

TEST_CASE("sl::list: copy assignment, reuses nodes (to shorter)") {
  CA<int> a;
  sl::list l1({1, 2, 3}, a);
  sl::list l2({8, 9}, a);
  auto b2 = l2.begin();
  auto total = a.state->total;
  l2 = l1;
  REQUIRE(toVec(l2) == std::vector{1, 2, 3});
  REQUIRE(l2.begin() == b2);
  REQUIRE(a.state->total == total + 1); // only the missing node
}

///////////////////////////////////////////////////////////////////////////////
// Converting assignment
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: converting assignment, to shorter") {
  sl::list l1{1, 2, 3};
  sl::list l2{9L};
  l2 = l1;
  REQUIRE(toVec(l2) == std::vector<long>{1, 2, 3});
}

TEST_CASE("sl::list: converting assignment, to longer") {
  sl::list l1{1, 2};
  sl::list l2{9L, 8L, 7L, 6L};
  l2 = l1;
  REQUIRE(toVec(l2) == std::vector<long>{1, 2});
}

TEST_CASE("sl::list: converting assignment, to empty") {
  sl::list l1{1, 2};
  sl::list<long> l2;
  l2 = l1;
  REQUIRE(toVec(l2) == std::vector<long>{1, 2});
}

TEST_CASE("sl::list: converting assignment, from empty") {
  sl::list<int> l1;
  sl::list l2{9L, 8L};
  l2 = l1;
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: converting assignment, returns *this") {
  sl::list l1{1};
  sl::list<long> l2;
  auto& r = (l2 = l1);
  REQUIRE(&r == &l2);
}

TEST_CASE("sl::list: converting assignment, allocator type, keeps allocator and nodes") {
  CA<int> a;
  sl::list l1{1, 2};
  sl::list l2({7, 8, 9}, a);
  auto b2 = l2.begin();
  l2 = l1;
  REQUIRE(toVec(l2) == std::vector{1, 2});
  REQUIRE(l2.get_allocator() == a);
  REQUIRE(l2.begin() == b2);
  REQUIRE(a.state->live == 2);
}

///////////////////////////////////////////////////////////////////////////////
// Move assignment
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: move assignment, to empty") {
  sl::list l1{1, 2};
  auto b = l1.begin();
  sl::list<int> l2;
  l2 = std::move(l1);
  REQUIRE(l1.empty()); // NOLINT(bugprone-use-after-move)
  REQUIRE(toVec(l2) == std::vector{1, 2});
  REQUIRE(l2.begin() == b);
}

TEST_CASE("sl::list: move assignment, to not empty") {
  sl::list l1{1, 2};
  sl::list l2{7, 8, 9};
  l2 = std::move(l1);
  REQUIRE(l1.empty()); // NOLINT(bugprone-use-after-move)
  REQUIRE(toVec(l2) == std::vector{1, 2});
}

TEST_CASE("sl::list: move assignment, from empty") {
  sl::list<int> l1;
  sl::list l2{7, 8, 9};
  l2 = std::move(l1);
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: move assignment, self") {
  sl::list l{23, 55, 78};
  auto& r = (l = std::move(l));
  REQUIRE(&r == &l);
  REQUIRE(toVec(l) == std::vector{23, 55, 78});
}

TEST_CASE("sl::list: move assignment, source is reusable") {
  sl::list l1{1, 2};
  sl::list<int> l2;
  l2 = std::move(l1);
  l1.push_front(3); // NOLINT(bugprone-use-after-move)
  REQUIRE(toVec(l1) == std::vector{3});
}

///////////////////////////////////////////////////////////////////////////////
// swap
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: swap, member") {
  sl::list l1{23, 55, 78};
  sl::list l2{41, 11, 63, 87};
  auto b1 = l1.begin();
  l1.swap(l2);
  REQUIRE(toVec(l1) == std::vector{41, 11, 63, 87});
  REQUIRE(toVec(l2) == std::vector{23, 55, 78});
  REQUIRE(l2.begin() == b1); // nodes are kept
}

TEST_CASE("sl::list: swap, friend") {
  sl::list l1{23, 55, 78};
  sl::list l2{41};
  swap(l1, l2);
  REQUIRE(toVec(l1) == std::vector{41});
  REQUIRE(toVec(l2) == std::vector{23, 55, 78});
}

TEST_CASE("sl::list: swap, ranges::swap") {
  static_assert(std::swappable<sl::list<int>>);
  sl::list l1{23, 55, 78};
  sl::list l2{41, 11, 63, 87};
  std::ranges::swap(l1, l2);
  REQUIRE(toVec(l1) == std::vector{41, 11, 63, 87});
  REQUIRE(toVec(l2) == std::vector{23, 55, 78});
}

TEST_CASE("sl::list: swap, with empty") {
  sl::list l1{23, 55};
  sl::list<int> l2;
  l1.swap(l2);
  REQUIRE(l1.empty());
  REQUIRE(toVec(l2) == std::vector{23, 55});
}

TEST_CASE("sl::list: swap, both empty") {
  sl::list<int> l1, l2;
  l1.swap(l2);
  REQUIRE(l1.empty());
  REQUIRE(l2.empty());
}

TEST_CASE("sl::list: swap, self") {
  sl::list l{23, 55};
  l.swap(l);
  REQUIRE(toVec(l) == std::vector{23, 55});
}

///////////////////////////////////////////////////////////////////////////////
// Element types
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: element type, string") {
  sl::list l{"b"s, "c"s};
  l.push_front("a");
  l.insert_after(l.begin(), std::string(100, 'x')); // no small string optimization
  l.erase_after(++l.begin());
  REQUIRE(toVec(l) == std::vector<std::string>{"a", std::string(100, 'x'), "c"});
  REQUIRE(l.pop_front() == "a");
}

TEST_CASE("sl::list: element type, move-only") {
  sl::list<MoveOnly> l;
  l.push_front(MoveOnly{2});
  l.push_front(MoveOnly{1});
  l.insert_after(l.begin(), MoveOnly{9}); // {1, 9, 2}
  REQUIRE(*(*l.begin()).p == 1);
  REQUIRE(*(*(++l.begin())).p == 9);
  auto v = l.pop_front();
  REQUIRE(v.has_value());
  REQUIRE(*v->p == 1);
}

TEST_CASE("sl::list: element type, move-only, range of rvalues") {
  std::vector<MoveOnly> vec;
  vec.emplace_back(1);
  vec.emplace_back(2);
  sl::list<MoveOnly> l;
  l.push_range_front(vec | std::views::as_rvalue);
  REQUIRE(*(*l.begin()).p == 1);
  REQUIRE(*(*(++l.begin())).p == 2);
  REQUIRE(vec[0].p == nullptr); // moved from
}

TEST_CASE("sl::list: element type, move-only, move construct and assign") {
  sl::list<MoveOnly> l1;
  l1.push_front(MoveOnly{1});
  sl::list l2(std::move(l1));
  sl::list<MoveOnly> l3;
  l3 = std::move(l2);
  REQUIRE(*(*l3.begin()).p == 1);
  REQUIRE(l1.empty()); // NOLINT(bugprone-use-after-move)
  REQUIRE(l2.empty()); // NOLINT(bugprone-use-after-move)
}

TEST_CASE("sl::list: element type, no default constructor") {
  sl::list l{NoDefault{1}};
  l.push_front(NoDefault{0});
  l.insert_after(l.begin(), NoDefault{5});
  sl::list l2(l);
  REQUIRE(toVec(l2) == std::vector{NoDefault{0}, NoDefault{5}, NoDefault{1}});
  REQUIRE(l2.pop_front() == NoDefault{0});
}

TEST_CASE("sl::list: element type, list of lists") {
  sl::list<sl::list<int>> ll;
  ll.push_front(sl::list{3, 4});
  ll.push_front(sl::list<int>{});
  ll.push_front(sl::list{1, 2});
  REQUIRE(toVec(*ll.begin()) == std::vector{1, 2});
  REQUIRE((*(++ll.begin())).empty());
  REQUIRE(toVec(*++ ++ll.begin()) == std::vector{3, 4});
}

TEST_CASE("sl::list: element type, list of lists, copy and compare") {
  sl::list<sl::list<int>> ll1;
  ll1.push_front(sl::list{3, 4});
  ll1.push_front(sl::list{1, 2});
  sl::list<sl::list<int>> ll2(ll1);
  REQUIRE(ll1 == ll2);
  (*ll2.begin()).push_front(0);
  REQUIRE(ll1 != ll2);
  REQUIRE(ll2 < ll1);
  REQUIRE((ll2 <=> ll1) == std::strong_ordering::less);
  REQUIRE(toVec(*ll1.begin()) == std::vector{1, 2}); // deep copy
}

TEST_CASE("sl::list: element type, list of lists, assignment") {
  sl::list<sl::list<int>> ll1, ll2;
  ll1.push_front(sl::list{1, 2});
  ll2.push_front(sl::list{7, 8, 9});
  ll2.push_front(sl::list{5});
  ll2 = ll1;
  REQUIRE(ll1 == ll2);
  REQUIRE(toVec(*ll2.begin()) == std::vector{1, 2});
  REQUIRE(++ll2.begin() == ll2.end());
}

TEST_CASE("sl::list: element type, list of lists, reverse and pop") {
  sl::list<sl::list<int>> ll;
  ll.push_front(sl::list{2});
  ll.push_front(sl::list{1});
  ll.reverse();
  auto first = ll.pop_front();
  REQUIRE(first.has_value());
  REQUIRE(toVec(*first) == std::vector{2});
  REQUIRE(toVec(*ll.begin()) == std::vector{1});
}

///////////////////////////////////////////////////////////////////////////////
// Allocators: same allocator (homogeneous)
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: allocator, all operations use it, no leak") {
  CA<int> a;
  {
    sl::list<int, CA<int>> l(a);
    l.push_front(1);
    l.push_range_front(std::array{2, 3});
    l.insert_after(l.begin(), 4);
    l.insert_range_after(l.begin(), std::array{5, 6});
    REQUIRE(a.state->live == 6);
    l.erase_after(l.begin());
    l.erase_range_after(l.begin(), ++ ++l.begin());
    l.pop_front();
    REQUIRE(a.state->live == 3);
    l.reverse();
    REQUIRE(a.state->live == 3);
  }
  REQUIRE(a.state->live == 0);
}

TEST_CASE("sl::list: allocator, same allocator, copy assignment") {
  CA<int> a;
  {
    sl::list l1({1, 2, 3}, a), l2({4}, a);
    l2 = l1;
    l1 = l2;
    REQUIRE(l1.get_allocator() == a);
    REQUIRE(l2.get_allocator() == a);
    REQUIRE(a.state->live == 6);
  }
  REQUIRE(a.state->live == 0);
}

TEST_CASE("sl::list: allocator, same allocator, swap without propagation") {
  CA<int> a;
  {
    sl::list l1({1, 2, 3}, a), l2({4}, a);
    l1.swap(l2);
    REQUIRE(toVec(l1) == std::vector{4});
    REQUIRE(toVec(l2) == std::vector{1, 2, 3});
  }
  REQUIRE(a.state->live == 0);
}

TEST_CASE("sl::list: allocator, std::allocator move assignment (always equal)") {
  static_assert(std::allocator_traits<std::allocator<sl::node<int>>>::is_always_equal::value);
  sl::list l1{1, 2}, l2{3};
  l2 = std::move(l1);
  REQUIRE(toVec(l2) == std::vector{1, 2});
}

///////////////////////////////////////////////////////////////////////////////
// Allocators: different allocators (heterogeneous)
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: allocator, copy assignment, not propagated") {
  CA<int> a1, a2;
  {
    sl::list l1({1, 2, 3}, a1);
    sl::list l2({8, 9}, a2);
    auto b2 = l2.begin();
    l2 = l1;
    REQUIRE(toVec(l2) == std::vector{1, 2, 3});
    REQUIRE(l2.get_allocator() == a2);
    REQUIRE(l2.begin() == b2); // nodes are reused
    REQUIRE(a1.state->live == 3);
    REQUIRE(a2.state->live == 3);
  }
  REQUIRE(a1.state->live == 0);
  REQUIRE(a2.state->live == 0);
}

TEST_CASE("sl::list: allocator, copy assignment, propagated, unequal") {
  CAPocca<int> a1, a2;
  {
    sl::list l1({1, 2}, a1);
    sl::list l2({7, 8, 9}, a2);
    l2 = l1;
    REQUIRE(toVec(l2) == std::vector{1, 2});
    REQUIRE(l2.get_allocator() == a1);
    REQUIRE(a2.state->live == 0); // old nodes freed by their allocator
    REQUIRE(a1.state->live == 4);
  }
  REQUIRE(a1.state->live == 0);
  REQUIRE(a2.state->live == 0);
}

TEST_CASE("sl::list: allocator, copy assignment, propagated, equal") {
  CAPocca<int> a;
  {
    sl::list l1({1, 2}, a);
    sl::list l2({7, 8, 9}, a);
    auto b2 = l2.begin();
    l2 = l1;
    REQUIRE(toVec(l2) == std::vector{1, 2});
    REQUIRE(l2.begin() == b2); // nodes are reused
  }
  REQUIRE(a.state->live == 0);
}

TEST_CASE("sl::list: allocator, copy assignment, propagated, to empty") {
  CAPocca<int> a1, a2;
  {
    sl::list l1({1, 2}, a1);
    sl::list<int, CAPocca<int>> l2(a2);
    l2 = l1;
    REQUIRE(l2.get_allocator() == a1);
    REQUIRE(a1.state->live == 4);
    REQUIRE(a2.state->total == 0);
  }
  REQUIRE(a1.state->live == 0);
}

TEST_CASE("sl::list: allocator, move assignment, propagated") {
  CAPocma<int> a1, a2;
  {
    sl::list l1({1, 2}, a1);
    sl::list l2({7, 8, 9}, a2);
    l2 = std::move(l1);
    REQUIRE(toVec(l2) == std::vector{1, 2});
    REQUIRE(l2.get_allocator() == a1);
    REQUIRE(a2.state->live == 0); // old nodes freed by their allocator
    REQUIRE(a1.state->live == 2);
  }
  REQUIRE(a1.state->live == 0);
}

TEST_CASE("sl::list: allocator, swap, propagated") {
  CAPocs<int> a1, a2;
  {
    sl::list l1({1, 2}, a1);
    sl::list l2({7, 8, 9}, a2);
    swap(l1, l2);
    REQUIRE(l1.get_allocator() == a2);
    REQUIRE(l2.get_allocator() == a1);
    REQUIRE(toVec(l1) == std::vector{7, 8, 9});
  }
  REQUIRE(a1.state->live == 0);
  REQUIRE(a2.state->live == 0);
}

TEST_CASE("sl::list: allocator, different allocator types, conversions") {
  CA<int> a;
  {
    sl::list l1({1, 2}, a);
    sl::list<long> l2(l1);
    sl::list l3({7}, a);
    l3 = l2;
    REQUIRE(toVec(l3) == std::vector{1, 2});
    REQUIRE(l1 == l2);
    REQUIRE((l2 <=> l3) == std::strong_ordering::equal);
  }
  REQUIRE(a.state->live == 0);
}

TEST_CASE("sl::list: allocator, pmr, construct with resource") {
  CountingResource r;
  {
    sl::list l({1, 2, 3}, PmrAlloc<int>(&r));
    REQUIRE(r.live == 3 * static_cast<long>(sizeof(sl::node<int>)));
    REQUIRE(l.get_allocator().resource() == &r);
  }
  REQUIRE(r.live == 0);
}

TEST_CASE("sl::list: allocator, pmr, copy construct uses default resource") {
  CountingResource r;
  {
    sl::list l1({1, 2}, PmrAlloc<int>(&r));
    sl::list l2(l1);
    REQUIRE(l2.get_allocator().resource() == std::pmr::get_default_resource());
    REQUIRE(r.live == 2 * static_cast<long>(sizeof(sl::node<int>)));
  }
  REQUIRE(r.live == 0);
}

TEST_CASE("sl::list: allocator, pmr, copy construct with allocator") {
  CountingResource r1, r2;
  {
    sl::list l1({1, 2}, PmrAlloc<int>(&r1));
    sl::list l2(l1, PmrAlloc<int>(&r2));
    REQUIRE(l2.get_allocator().resource() == &r2);
    REQUIRE(r2.live == r1.live);
  }
  REQUIRE(r1.live == 0);
  REQUIRE(r2.live == 0);
}

TEST_CASE("sl::list: allocator, pmr, copy assignment between resources") {
  CountingResource r1, r2;
  {
    sl::list l1({1, 2, 3}, PmrAlloc<int>(&r1));
    sl::list l2({9}, PmrAlloc<int>(&r2));
    l2 = l1;
    REQUIRE(toVec(l2) == std::vector{1, 2, 3});
    REQUIRE(l2.get_allocator().resource() == &r2);
    REQUIRE(r2.live == r1.live);
  }
  REQUIRE(r1.live == 0);
  REQUIRE(r2.live == 0);
}

TEST_CASE("sl::list: allocator, pmr, move construct") {
  CountingResource r;
  {
    sl::list l1({1, 2}, PmrAlloc<int>(&r));
    sl::list l2(std::move(l1));
    REQUIRE(l2.get_allocator().resource() == &r);
    REQUIRE(toVec(l2) == std::vector{1, 2});
  }
  REQUIRE(r.live == 0);
}

TEST_CASE("sl::list: allocator, pmr, swap with same resource") {
  CountingResource r;
  {
    sl::list l1({1, 2}, PmrAlloc<int>(&r));
    sl::list l2({3}, PmrAlloc<int>(&r));
    l1.swap(l2);
    REQUIRE(toVec(l1) == std::vector{3});
    REQUIRE(toVec(l2) == std::vector{1, 2});
  }
  REQUIRE(r.live == 0);
}

TEST_CASE("sl::list: allocator, pmr, splice_after with same resource") {
  CountingResource r;
  {
    sl::list l({1, 2}, PmrAlloc<int>(&r));
    sl::list src({7, 8, 9}, PmrAlloc<int>(&r));
    l.splice_after(l.begin(), src, src.begin(), src.end());
    REQUIRE(toVec(l) == std::vector{1, 8, 9, 2});
    REQUIRE(toVec(src) == std::vector{7});
    REQUIRE(r.live == 5 * static_cast<long>(sizeof(sl::node<int>)));
  }
  REQUIRE(r.live == 0);
}

///////////////////////////////////////////////////////////////////////////////
// Exception safety
///////////////////////////////////////////////////////////////////////////////

TEST_CASE("sl::list: exception, push_front, allocation fails") {
  CA<int> a;
  sl::list l({1, 2}, a);
  a.state->fail_in = 0;
  REQUIRE_THROWS_AS(l.push_front(0), std::bad_alloc);
  a.state->fail_in = -1;
  REQUIRE(toVec(l) == std::vector{1, 2});
  REQUIRE(a.state->live == 2);
}

TEST_CASE("sl::list: exception, insert_after, allocation fails") {
  CA<int> a;
  sl::list l({1, 2}, a);
  a.state->fail_in = 0;
  REQUIRE_THROWS_AS(l.insert_after(l.begin(), 0), std::bad_alloc);
  a.state->fail_in = -1;
  REQUIRE(toVec(l) == std::vector{1, 2});
  REQUIRE(a.state->live == 2);
}

TEST_CASE("sl::list: exception, push_range_front, allocation fails") {
  CA<int> a;
  sl::list l({1, 2}, a);
  a.state->fail_in = 2;
  REQUIRE_THROWS_AS(l.push_range_front(std::array{7, 8, 9}), std::bad_alloc);
  a.state->fail_in = -1;
  REQUIRE(toVec(l) == std::vector{1, 2});
  REQUIRE(a.state->live == 2);
}

TEST_CASE("sl::list: exception, push_range_front, value copy fails") {
  ThrowerGuard g;
  CA<Thrower> a;
  sl::list<Thrower, CA<Thrower>> l({1, 2}, a);
  std::vector<Thrower> src{7, 8, 9};
  Thrower::copies_left = 2;
  REQUIRE_THROWS_AS(l.push_range_front(src), std::runtime_error);
  Thrower::copies_left = -1;
  REQUIRE(toVec(l) == std::vector<Thrower>{1, 2});
  REQUIRE(a.state->live == 2);
}

TEST_CASE("sl::list: exception, insert_range_after, allocation fails") {
  CA<int> a;
  sl::list l({1, 2}, a);
  a.state->fail_in = 1;
  REQUIRE_THROWS_AS(l.insert_range_after(l.begin(), std::array{7, 8, 9}), std::bad_alloc);
  a.state->fail_in = -1;
  REQUIRE(toVec(l) == std::vector{1, 2});
  REQUIRE(a.state->live == 2);
}

TEST_CASE("sl::list: exception, insert_range_after, value copy fails") {
  ThrowerGuard g;
  CA<Thrower> a;
  sl::list<Thrower, CA<Thrower>> l({1, 2}, a);
  std::vector<Thrower> src{7, 8, 9};
  Thrower::copies_left = 1;
  REQUIRE_THROWS_AS(l.insert_range_after(l.begin(), src), std::runtime_error);
  Thrower::copies_left = -1;
  REQUIRE(toVec(l) == std::vector<Thrower>{1, 2});
  REQUIRE(a.state->live == 2);
}

TEST_CASE("sl::list: exception, pop_front, value copy fails") {
  static_assert(! std::is_nothrow_move_constructible_v<Thrower>);
  ThrowerGuard g;
  CA<Thrower> a;
  sl::list<Thrower, CA<Thrower>> l({1, 2}, a);
  Thrower::copies_left = 0;
  REQUIRE_THROWS_AS(l.pop_front(), std::runtime_error);
  Thrower::copies_left = -1;
  REQUIRE(toVec(l) == std::vector<Thrower>{1, 2});
  REQUIRE(a.state->live == 2);
}

TEST_CASE("sl::list: exception, copy construct, value copy fails") {
  ThrowerGuard g;
  CA<Thrower> a;
  sl::list<Thrower, CA<Thrower>> l1({1, 2, 3}, a);
  Thrower::copies_left = 2;
  using L = sl::list<Thrower, CA<Thrower>>;
  REQUIRE_THROWS_AS(L(l1), std::runtime_error);
  Thrower::copies_left = -1;
  REQUIRE(a.state->live == 3);
}

TEST_CASE("sl::list: exception, copy assignment, list stays valid (basic guarantee)") {
  ThrowerGuard g;
  CA<Thrower> a;
  sl::list<Thrower, CA<Thrower>> l1({1, 2, 3, 4}, a);
  for (int n = 0; n < 4; ++n) {
    sl::list<Thrower, CA<Thrower>> l2({8, 9}, a);
    Thrower::copies_left = n;
    REQUIRE_THROWS_AS(l2 = l1, std::runtime_error);
    Thrower::copies_left = -1;
    auto v = toVec(l2);
    REQUIRE(a.state->live == 4 + static_cast<long>(v.size()));
    l2 = l1; // still usable
    REQUIRE(l2 == l1);
  }
  REQUIRE(a.state->live == 4);
}

///////////////////////////////////////////////////////////////////////////////
// constexpr (constant evaluation also rejects leaks and UB)
///////////////////////////////////////////////////////////////////////////////

namespace {

constexpr bool cx_construct_and_push() {
  sl::list l{2, 3};
  l.push_front(1);
  l.push_range_front(std::array{-1, 0});
  return std::ranges::equal(l, std::array{-1, 0, 1, 2, 3});
}

constexpr bool cx_insert_and_erase() {
  sl::list l{1, 5};
  l.insert_after(l.begin(), 2);
  l.insert_range_after(++l.begin(), std::array{3, 4});
  bool ok = std::ranges::equal(l, std::array{1, 2, 3, 4, 5});
  l.erase_after(l.begin());
  l.erase_range_after(++l.begin(), l.end());
  return ok && std::ranges::equal(l, std::array{1, 3}) && l.pop_front() == 1;
}

constexpr bool cx_reverse_and_clear() {
  sl::list l{1, 2, 3};
  l.reverse();
  bool ok = std::ranges::equal(l, std::array{3, 2, 1});
  l.clear();
  return ok && l.empty();
}

constexpr bool cx_copy_move_assign_swap() {
  sl::list l1{1, 2, 3};
  sl::list l2(l1);
  sl::list l3{9};
  l3 = l2;
  sl::list l4(std::move(l2));
  l2 = std::move(l4);
  l2.swap(l3);
  return l1 == l2 && l1 == l3 && l4.empty(); // NOLINT(bugprone-use-after-move)
}

constexpr bool cx_splice() {
  sl::list l{1, 2}, src{7, 8, 9};
  l.splice_after(l.begin(), src, src.begin(), src.end());
  l.splice_after(l.begin(), src, src.begin(), src.end()); // empty range
  return std::ranges::equal(l, std::array{1, 8, 9, 2}) && std::ranges::equal(src, std::array{7});
}

constexpr bool cx_comparisons() {
  sl::list l1{1, 2}, l2{1, 3};
  return l1 != l2 && l1 < l2 && (l1 <=> l2) == std::strong_ordering::less;
}

} // namespace

TEST_CASE("sl::list: constexpr, default construct and empty") {
  STATIC_REQUIRE(sl::list<int>{}.empty());
}

TEST_CASE("sl::list: constexpr, construct and push") {
  STATIC_REQUIRE(cx_construct_and_push());
}

TEST_CASE("sl::list: constexpr, insert and erase") {
  STATIC_REQUIRE(cx_insert_and_erase());
}

TEST_CASE("sl::list: constexpr, reverse and clear") {
  STATIC_REQUIRE(cx_reverse_and_clear());
}

TEST_CASE("sl::list: constexpr, splice") {
  STATIC_REQUIRE(cx_splice());
}

TEST_CASE("sl::list: constexpr, copy, move, assign and swap") {
  STATIC_REQUIRE(cx_copy_move_assign_swap());
}

TEST_CASE("sl::list: constexpr, comparisons") {
  STATIC_REQUIRE(cx_comparisons());
}
