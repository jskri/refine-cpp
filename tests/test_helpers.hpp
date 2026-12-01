#pragma once
#include "refine/sllist.hpp"
#include <concepts>
#include <cstddef>
#include <memory>
#include <new>
#include <type_traits>
#include <utility>

// Test helpers shared by the sllist test suites (unit, property, oracle, fuzz).

namespace test_helpers {

namespace sl = rf::sl;

// Allocation bookkeeping shared by all copies of a CountingAlloc.
struct AllocState {
  long live = 0;     // currently allocated nodes
  long total = 0;    // allocations ever made
  long fail_in = -1; // number of allocations before throwing (-1: never)
};

// Stateful allocator: two instances compare equal iff they share their state.
// Propagation traits and select_on_container_copy_construction are configurable.
template<typename T, bool POCCA = false, bool POCMA = false, bool POCS = false,
         bool FreshOnCopy = false>
struct CountingAlloc {
  using value_type = T;
  using propagate_on_container_copy_assignment = std::bool_constant<POCCA>;
  using propagate_on_container_move_assignment = std::bool_constant<POCMA>;
  using propagate_on_container_swap = std::bool_constant<POCS>;
  using is_always_equal = std::false_type;
  template<typename U> struct rebind {
    using other = CountingAlloc<U, POCCA, POCMA, POCS, FreshOnCopy>;
  };

  std::shared_ptr<AllocState> state = std::make_shared<AllocState>();

  CountingAlloc() = default;
  explicit CountingAlloc(std::shared_ptr<AllocState> s) : state(std::move(s)) {}
  // Allocator requirements: a moved-from allocator is unchanged, hence no
  // move operations (copy is used instead).
  CountingAlloc(CountingAlloc const&) = default;
  CountingAlloc& operator=(CountingAlloc const&) = default;
  ~CountingAlloc() = default;

  T* allocate(std::size_t n) {
    if (state->fail_in == 0) throw std::bad_alloc();
    if (state->fail_in > 0) --state->fail_in;
    ++state->total;
    state->live += static_cast<long>(n);
    return std::allocator<T>{}.allocate(n);
  }
  void deallocate(T* p, std::size_t n) {
    state->live -= static_cast<long>(n);
    std::allocator<T>{}.deallocate(p, n);
  }
  CountingAlloc select_on_container_copy_construction() const {
    if constexpr (FreshOnCopy) return CountingAlloc{};
    else return *this;
  }
  friend bool operator==(CountingAlloc const& a, CountingAlloc const& b) {
    return a.state == b.state;
  }
};

template<typename T> using CA = CountingAlloc<sl::node<T>>;
template<typename T> using CAFresh = CountingAlloc<sl::node<T>, false, false, false, true>;
template<typename T> using CAPocca = CountingAlloc<sl::node<T>, true, false, false>;
template<typename T> using CAPocma = CountingAlloc<sl::node<T>, false, true, false>;
template<typename T> using CAPocs = CountingAlloc<sl::node<T>, false, false, true>;

// Visitor for std::visit made of several lambdas (https://cppreference.com/cpp/utility/variant/visit).
template<typename... Fs>
struct overloads : Fs... {using Fs::operator()...;};

// For a lambda handling several alternatives: [](one_of<A, B> auto const& x) {...}.
// It is more constrained than, so preferred over, a catch-all [](auto const&) {...}.
template<typename T, typename... Us>
concept one_of = (std::same_as<T, Us> || ...);

} // namespace test_helpers
