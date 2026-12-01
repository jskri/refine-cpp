#pragma once
#include <concepts>
#include <functional>
#include <iterator>
#include <ranges>
#include "concept.hpp"
#include "functional.hpp"

namespace rf {

/////////////////////////////////////////////////////
// insertion_sort_swap, insertion_sort_swap_indirect
/////////////////////////////////////////////////////

/// This version gives iterators to the comparator and the swapper, which can be
/// useful to generate traces. See insertion_sort_swap for the main
/// documentation. As insertion_sort_swap, this refines `sort` in
/// models/sorts/Insertion.v.
///
/// precondition: bounded_range(b, e)
/// precondition: iter_less(p, q) == r(*p, *q) for a strict weak order r
/// precondition: iter_swap(p, q) exchanges *p and *q; iter_swap(p, p) is a no-op
template<std::bidirectional_iterator I,
         std::sentinel_for<I> S,
         rf::lvalue_invocable<I, I> IterLess = rf::iter_less,
         rf::lvalue_invocable<I, I> IterSwap = rf::iter_swap>
  requires std::permutable<I>
void insertion_sort_swap_indirect(I b, S e, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  if (b == e) return;
  for (I i = std::next(b); i != e; ++i) {
    for (I j = i; j != b;) {
      I j1 = std::prev(j);
      if (! iter_less(j, j1)) break;
      iter_swap(j, j1);
      j = j1;
    }
  }
}

/// Range version.
template<std::ranges::bidirectional_range R,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterLess = rf::iter_less,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterSwap = rf::iter_swap>
  requires std::permutable<rng_iter_t<R>>
void insertion_sort_swap_indirect(R&& r, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  rf::insertion_sort_swap_indirect(std::ranges::begin(r), std::ranges::end(r),
    std::move(iter_less), std::move(iter_swap));
}

/// Insertion sort scans the range in order (left-to-right), and inserts each
/// element in its correct position in the prefix (the subrange at the left of
/// the element). Thus the main invariant is that the prefix is always sorted.
/// This version swaps elements (see `insertion_sort_move` for a version that
/// reduces data movement). It refines `sort` in models/sorts/Insertion.v: the
/// inner loop is `insert_before`, with the same comparisons and swaps in the
/// same order.
///
/// Insertion sort is a good choice when the input is small (< 30 elements), or
/// when it is nearly sorted (the complexity is O(N + #inversions)). It is also
/// interesting to keep a growing sequence sorted when elements arrive one at a
/// time. However, it is to be avoided when the swaps/moves are expensive
/// (quadratic order of growth).
///
/// property: in place
/// property: stable
/// property: linear complexity for already sorted elements
/// property: quadratic number of swaps (worst and average cases)
/// property: needs bidirectional iterators
/// #comparison (worst case) = 1+2+...+N-1 ~ N²/2
/// #comparison (average case) ~ N²/4
/// #comparison (best case) = N-1
/// #swap (worst case) = 1+2+...+N-1 ~ N²/2
/// #swap (average case) ~ N²/4
/// #swap (best case) = 0
/// note: elements are exchanged with std::ranges::iter_swap, which uses a swap
///   found by ADL if there is one.
/// precondition: bounded_range(b, e)
template<std::bidirectional_iterator I,
         std::sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I>
void insertion_sort_swap(I b, S e, Less less = {}) {
  rf::insertion_sort_swap_indirect(b, e, rf::make_iter_less<I>(std::move(less)));
}

/// Range version.
template<std::ranges::bidirectional_range R,
         std::indirect_strict_weak_order<rng_iter_t<R>> Less = std::less<>>
  requires std::permutable<rng_iter_t<R>>
void insertion_sort_swap(R&& r, Less less = {}) {
  rf::insertion_sort_swap(std::ranges::begin(r), std::ranges::end(r), std::move(less));
}

/////////////////////////////////////////////////////
// insertion_sort_move, insertion_sort_move_indirect
/////////////////////////////////////////////////////

/// Indirect version of insertion_sort_move: the comparator, the mover, and the
/// functions moving an element to and from the temporary are given iterators,
/// which can be useful to generate traces. See insertion_sort_move for the main
/// documentation. It makes the same comparisons and moves as
/// insertion_sort_move, in the same order. As insertion_sort_move, this refines
/// `sort` in models/sorts/Insertion.v.
///
/// precondition: bounded_range(b, e)
/// precondition: iter_less(p, q) == r(*p, *q) and iter_less(v, q) == r(v, *q)
///   for a strict weak order r
/// precondition: iter_move(p, q) moves *q into *p (it is never called with p == q)
/// precondition: iter_save(p) moves *p out and returns it; valiter_load(p, v) moves v
///   into *p
template<std::bidirectional_iterator I,
         std::sentinel_for<I> S,
         rf::lvalue_invocable<I, I> IterLess = rf::iter_less,
         rf::lvalue_invocable<I, I> IterMove = rf::iter_move,
         rf::lvalue_invocable<I> IterSave = rf::iter_save,
         rf::lvalue_invocable<I, std::iter_value_t<I>&> ValIterLoad = rf::valiter_load>
  requires std::indirectly_movable_storable<I, I> &&
           std::invocable<IterLess&, std::iter_value_t<I>&, I> &&
           std::convertible_to<std::invoke_result_t<IterSave&, I>, std::iter_value_t<I>>
void insertion_sort_move_indirect(I b, S e, IterLess iter_less = {}, IterMove iter_move = {},
    IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  if (b == e) return;
  for (I i = std::next(b); i != e; ++i) {
    I j = std::prev(i);
    if (! iter_less(i, j)) continue;
    std::iter_value_t<I> v = iter_save(i);
    I hole = i;
    do {
      iter_move(hole, j);
      hole = j;
    } while (hole != b && iter_less(v, --j));
    valiter_load(hole, v);
  }
}

/// Range version.
template<std::ranges::bidirectional_range R,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterLess = rf::iter_less,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterMove = rf::iter_move,
         rf::lvalue_invocable<rng_iter_t<R>> IterSave = rf::iter_save,
         rf::lvalue_invocable<rng_iter_t<R>, std::ranges::range_value_t<R>&> ValIterLoad = rf::valiter_load>
  requires std::indirectly_movable_storable<rng_iter_t<R>, rng_iter_t<R>>
void insertion_sort_move_indirect(R&& r, IterLess iter_less = {}, IterMove iter_move = {},
    IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  rf::insertion_sort_move_indirect(std::ranges::begin(r), std::ranges::end(r),
    std::move(iter_less), std::move(iter_move), std::move(iter_save), std::move(valiter_load));
}

/// This version moves greater elements to the right instead of swapping them,
/// to reduce data movement: the element to insert is moved to a temporary, the
/// greater elements of the prefix are shifted one position to the right, and
/// the element is moved into the hole left. An element already in place is not
/// moved. This refines `sort` in models/sorts/Insertion.v: same comparisons in
/// the same order, only the moves differ (the swaps of an `insert_before` are
/// replaced by a rotation through the temporary).
///
/// Let I be the number of inversions, and K the number of elements having a
/// greater element at their left (each such element is moved out and back in
/// once, and each inversion causes one shift):
/// #comparison (all cases) = (same as insertion_sort_swap)
/// #move = I + 2K (the move out constructs the temporary, the other moves are
///   assignments)
/// #move (worst case) = (N-1) + (2+3+...+N) = (N-1)(N+4)/2 ~ N²/2
/// #move (average case) ~ N²/4
/// #move (best case) = 0
/// note: a swap typically being 3 moves, insertion_sort_swap does ~3N²/4 moves
///   in the average case
/// note: elements are moved with std::ranges::iter_move.
/// note: if less or a move throws, the element being inserted may only be in
///   the temporary: unlike with insertion_sort_swap, [b, e) is then not a
///   permutation of the input anymore.
/// precondition: bounded_range(b, e)
template<std::bidirectional_iterator I,
         std::sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::indirectly_movable_storable<I, I>
void insertion_sort_move(I b, S e, Less less = {}) {
  rf::insertion_sort_move_indirect(b, e, rf::make_iter_less<I>(std::move(less)));
}

/// Range version.
template<std::ranges::bidirectional_range R,
         std::indirect_strict_weak_order<rng_iter_t<R>> Less = std::less<>>
  requires std::indirectly_movable_storable<rng_iter_t<R>, rng_iter_t<R>>
void insertion_sort_move(R&& r, Less less = {}) {
  rf::insertion_sort_move(std::ranges::begin(r), std::ranges::end(r), std::move(less));
}

} // namespace rf
