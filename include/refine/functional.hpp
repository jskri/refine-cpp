#pragma once
#include <concepts>
#include <iterator>
#include <functional>
#include <utility>

namespace rf {

/// Compares the targets of two iterators (possibly of different types), or a value with
/// the target of an iterator.
/// note: the first overload is excluded when i converts to the value type of j, so that a
/// value that is itself an iterator (e.g. sorting a vector<int*>) is compared as a value.
struct iter_less {
  template<std::input_iterator I, std::input_iterator J>
    requires (! std::convertible_to<I const&, std::iter_value_t<J>>)
  constexpr bool operator()(I i, J j) const {
    return std::less<>{}(*i, *j);
  }

  template<std::input_iterator I>
  constexpr bool operator()(std::iter_value_t<I> const& v, I j) const {
    return std::less<>{}(v, *j);
  }
};

namespace detail {

/// T& with the constness and value category of Self (the type std::forward_like gives).
template<typename Self, typename T>
using forward_like_t = decltype(std::forward_like<Self>(std::declval<T&>()));

/// See make_iter_less.
/// Transparent wrapper: it forwards the constness and value category of both itself
/// (to less) and v, and can be called exactly when less can.
/// note: the first overload is excluded when i is a value of I (e.g. sorting a
/// vector<int*>), so that it is compared as a value by the second one.
template<std::input_iterator I, typename Less>
struct iter_less_from {
  Less less;

  template<typename Self, std::input_iterator I1, std::input_iterator I2>
    requires (! std::same_as<I1, std::iter_value_t<I>>) &&
             std::invocable<forward_like_t<Self, Less>, std::iter_reference_t<I1>, std::iter_reference_t<I2>>
  constexpr bool operator()(this Self&& self, I1 i, I2 j) {
    return std::invoke(std::forward_like<Self>(self.less), *i, *j);
  }

  // indirect_strict_weak_order only guarantees calls with iter_value_t<I>&, so less may
  // take non-const references: v is forwarded as is.
  template<typename Self, typename V>
    requires std::same_as<std::remove_cvref_t<V>, std::iter_value_t<I>> &&
             std::invocable<forward_like_t<Self, Less>, V, std::iter_reference_t<I>>
  constexpr bool operator()(this Self&& self, V&& v, I j) {
    return std::invoke(std::forward_like<Self>(self.less), std::forward<V>(v), *j);
  }
};

} // namespace detail

/// Turns a comparator of values into a comparator of iterators (targets of two iterators,
/// possibly of different types, or a value of I and the target of an iterator of I).
template<std::input_iterator I, std::indirect_strict_weak_order<I> Less>
auto make_iter_less(Less less) {
  return detail::iter_less_from<I, Less>{std::move(less)};
}

struct iter_swap {
  template<std::input_iterator I>
    requires std::indirectly_swappable<I>
  constexpr void operator()(I i, I j) const {
    std::ranges::iter_swap(i, j);
  }
};

/// Moves the target of j into the target of i (the iterators may have different types).
struct iter_move {
  template<std::input_iterator I, std::input_iterator J>
    requires std::indirectly_movable<J, I>
  constexpr void operator()(I i, J j) const {
    *i = std::ranges::iter_move(j);
  }
};

struct iter_save {
  template<std::input_iterator I>
  constexpr std::iter_value_t<I> operator()(I j) const {
    return std::ranges::iter_move(j);
  }
};

struct valiter_load {
  template<std::input_iterator I>
  constexpr void operator()(I i, std::iter_value_t<I>& v) const {
    *i = std::move(v);
  }
};

} // namespace rf
