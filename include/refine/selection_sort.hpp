#pragma once
#include <algorithm>
#include <concepts>
#include <functional>
#include <iterator>
#include <ranges>
#include "concept.hpp"
#include "functional.hpp"

namespace rf {

/// Selection sort iteratively finds the minimum element in the suffix (i.e. the
/// subrange from the current element to the end) and swaps it with the current
/// element. Thus, the main invariant is that the prefix holds the smallest
/// elements in their final positions: it is sorted, and each of its elements is
/// less than or equal to each element of the suffix. This refines `sort` in
/// models/sorts/Selection.v: std::ranges::min_element returns the first minimum
/// of the suffix, which is `find_min_index`, and the swaps are those of the
/// model (including the self-swaps).
///
/// Selection sort is a good choice when moves or writes dominate the cost (e.g.
/// std::array<char, 4096> elements), or where you only have forward iterators
/// and cannot relink nodes or copy to a random-access buffer.
///
/// property: in place
/// property: linear number of swaps
/// property: not stable (a swap can move an element past an equivalent one)
///   Example: [3, 3', 2] is sorted to [2, 3', 3]
/// property: the numbers of comparisons and swaps do not depend on the input,
///   but which elements are swapped does, and so does the running time (minimum
///   updates, branch mispredictions): it is not data-oblivious.
/// property: only needs forward iterators
/// #comparison = (N-1)+(N-2)+... = N(N-1)/2 ~ N²/2
/// #swap = N (the last one, and any one where the minimum is already in place,
///   is a self-swap)
/// note: elements are exchanged with std::ranges::iter_swap, which uses a swap
///   found by ADL if there is one.
/// precondition: bounded_range(b, e)
template<std::forward_iterator I,
         std::sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I>
void selection_sort(I b, S e, Less less = {}) {
  for (; b != e; ++b) {
    std::ranges::iter_swap(std::ranges::min_element(b, e, less), b);
  }
}

/// Range version.
template<std::ranges::forward_range R,
         std::indirect_strict_weak_order<std::ranges::iterator_t<R>> Less = std::less<>>
  requires std::permutable<std::ranges::iterator_t<R>>
void selection_sort(R&& r, Less less = {}) {
  rf::selection_sort(std::ranges::begin(r), std::ranges::end(r), std::move(less));
}

/// This version gives iterators to the comparator and the swapper, which can be
/// useful to generate traces. It makes the same number of comparisons and
/// swaps as selection_sort, and the same swaps. This refines `sort` in
/// models/sorts/Selection.v: same comparisons in the same order
/// (`iter_less(i, min)` is the negation of `a min ≼? a i` in `find_min_index`)
/// and same swaps.
///
/// precondition: bounded_range(b, e)
/// precondition: iter_less(p, q) == r(*p, *q) for a strict weak order r
/// precondition: iter_swap(p, q) exchanges *p and *q; iter_swap(p, p) is a no-op
template<std::forward_iterator I,
         std::sentinel_for<I> S,
         rf::lvalue_invocable<I, I> IterLess = rf::iter_less,
         rf::lvalue_invocable<I, I> IterSwap = rf::iter_swap>
  requires std::permutable<I>
void selection_sort_indirect(I b, S e, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  for (; b != e; ++b) {
    I min = b;
    for (I i = std::next(b); i != e; ++i) {
      if (iter_less(i, min)) min = i;
    }
    iter_swap(min, b);
  }
}

/// Range version.
template<std::ranges::forward_range R,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterLess = rf::iter_less,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterSwap = rf::iter_swap>
  requires std::permutable<rng_iter_t<R>>
void selection_sort_indirect(R&& r, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  rf::selection_sort_indirect(std::ranges::begin(r), std::ranges::end(r),
    std::move(iter_less), std::move(iter_swap));
}

} // namespace rf
