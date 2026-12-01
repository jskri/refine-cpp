#pragma once
#include <concepts>
#include <iterator>
#include <ranges>

namespace rf {

template<std::ranges::range R>
using rng_iter_t = std::ranges::iterator_t<R>;

/// std::invocable for an lvalue of F, which is how the algorithms call their
/// function objects (std::invocable<F, ...> would check an rvalue).
template<typename F, typename... Args>
concept lvalue_invocable = std::invocable<F&, Args...>;

// Link/unlink two nodes of a singly linked list.
template<typename L, typename I>
concept forward_linker =
  std::forward_iterator<I> &&
  requires(I i, I j, L link) {
    {
      link(i, j) // establish ++i == j
    } -> std::same_as<I>;
  };

template<typename T, typename U = T>
concept less_than_comparable =
  requires(const std::remove_reference_t<T>& t, const std::remove_reference_t<U>& u) {
    { t < u } -> std::convertible_to<bool>;
  };

} // namespace rf
