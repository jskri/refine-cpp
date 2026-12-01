#pragma once
#include <concepts>
#include <functional>
#include <iterator>
#include <ranges>
#include <utility>
#include "concept.hpp"
#include "functional.hpp"

namespace rf {

/// h is the initial stride used by shell sort on a range of size `len`
/// (smallest of the Knuth gaps 1, 4, 13, 40, ... that is at least len/3). This
/// refines `compute_h 1 len (len/3)` in models/sorts/Shell.v (len/3 iterations
/// are enough fuel, since h grows by at least 1 per iteration).
template<std::integral N>
N compute_h(N len) {
  N h = 1;
  while (h < len/3) {
    h = 3*h + 1;
  }
  return h;
}

/////////////////////////////////////////////
// shell_sort_swap, shell_sort_swap_indirect
/////////////////////////////////////////////

/// This version gives iterators to the comparator and the swapper, which can be
/// useful to generate traces. See shell_sort_swap for the main documentation.
/// This refines `sort` in models/sorts/Shell.v: the outer loop is `sort_impl`,
/// the middle loop is `h_sort` and the inner loop is `insert_before`, with the
/// same comparisons and swaps in the same order.
///
/// precondition: bounded_range(b, e)
/// precondition: iter_less(p, q) == r(*p, *q) for a strict weak order r
/// precondition: iter_swap(p, q) exchanges *p and *q; iter_swap(p, p) is a no-op
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         rf::lvalue_invocable<I, I> IterLess = rf::iter_less,
         rf::lvalue_invocable<I, I> IterSwap = rf::iter_swap>
  requires std::permutable<I>
void shell_sort_swap_indirect(I b, S e, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  if (b == e) return;
  for (auto h = rf::compute_h(e-b); h >= 1; h /= 3) {
    for (I i = b+h; i != e; ++i) {
      for (I j = i; j-b >= h && iter_less(j, j-h); j -= h) {
        iter_swap(j, j-h);
      }
    }
  }
}

/// Range version.
template<std::ranges::random_access_range R,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterLess = rf::iter_less,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterSwap = rf::iter_swap>
  requires std::sized_sentinel_for<std::ranges::sentinel_t<R>, rng_iter_t<R>> && std::permutable<rng_iter_t<R>>
void shell_sort_swap_indirect(R&& r, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  rf::shell_sort_swap_indirect(std::ranges::begin(r), std::ranges::end(r),
    std::move(iter_less), std::move(iter_swap));
}

/// Shell sort is an extension of insertion sort, where the stride used in the
/// insertion phase progressively diminishes to 1.
/// As shell_sort_swap_indirect, this refines `sort` in models/sorts/Shell.v.
///
/// Shell sort is a good choice for medium-sized inputs of arbitrary order when
/// stability is not required and no extra memory is wanted: it is in place
/// (O(1) extra space), not recursive, and short. For large inputs an
/// O(N log N) sort is faster; for nearly sorted inputs insertion sort is
/// better (N-1 comparisons on sorted input, vs ~N log_3 N here). The passes
/// with large strides have poor cache locality.
///
/// property: not stable
/// property: in place
/// property: needs random access iterators
///
/// Let t be the number of gaps (t = log_3(2h+1) ~ log_3 N). There is no proven
/// formula for the average case: the values given are measured on random
/// permutations, for N in [10^3, 10^7].
/// #comparison (worst case) = Θ(N^(3/2)) for these gaps
/// #comparison (average case) ≈ 2 N^1.25
/// #comparison (best case) = (N-h) + (N-h/3) + (N-h/9) + ... + (N-1)
///   = t(N + 1/2) - 3h/2 ~ N log_3 N
/// #swap (worst case) = Θ(N^(3/2))
/// #swap (average case) ≈ 1.6 N^1.25 to 1.7 N^1.25
/// #swap (best case) = 0
/// note: #swap <= #comparison <= #swap + Σ(N - h_k): each comparison either
///   causes a swap or ends an insertion, and the pass of gap h_k makes N - h_k
///   insertions.
///
/// precondition: bounded_range(b, e)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I>
void shell_sort_swap(I b, S e, Less less = {}) {
  rf::shell_sort_swap_indirect(b, e, rf::make_iter_less<I>(std::move(less)));
}

/// Range version.
template<std::ranges::random_access_range R,
         std::indirect_strict_weak_order<rng_iter_t<R>> Less = std::less<>>
  requires std::sized_sentinel_for<std::ranges::sentinel_t<R>, rng_iter_t<R>> && std::permutable<rng_iter_t<R>>
void shell_sort_swap(R&& r, Less less = {}) {
  rf::shell_sort_swap(std::ranges::begin(r), std::ranges::end(r), std::move(less));
}

/////////////////////////////////////////////
// shell_sort_move, shell_sort_move_indirect
/////////////////////////////////////////////

/// This version gives iterators to the comparator and the movers, which can be
/// useful to generate traces. As in insertion_sort_move_indirect, an element
/// already in place is not moved.
///
/// This refines `sort` in models/sorts/Shell.v: same comparisons in the same
/// order, only the moves differ (the swaps of an `insert_before` are replaced
/// by a rotation, by steps of h, through the temporary).
///
/// precondition: bounded_range(b, e)
/// precondition: iter_less(p, q) == r(*p, *q) and iter_less(v, q) == r(v, *q) for a strict weak order r
/// precondition: iter_move(p, q) moves *q into *p (it is never called with p == q)
/// precondition: iter_save(p) moves *p out and returns it
/// precondition: valiter_load(p, v) moves v into *p
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         rf::lvalue_invocable<I, I> IterLess = rf::iter_less,
         rf::lvalue_invocable<I, I> IterMove = rf::iter_move,
         rf::lvalue_invocable<I> IterSave = rf::iter_save,
         rf::lvalue_invocable<I, std::iter_value_t<I>&> ValIterLoad = rf::valiter_load>
  requires std::indirectly_movable_storable<I, I> &&
           std::invocable<IterLess&, std::iter_value_t<I>&, I> &&
           std::convertible_to<std::invoke_result_t<IterSave&, I>, std::iter_value_t<I>>
void shell_sort_move_indirect(I b, S e, IterLess iter_less = {}, IterMove iter_move = {},
    IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  if (b == e) return;
  for (auto h = rf::compute_h(e-b); h >= 1; h /= 3) {
    for (I i = b+h; i != e; ++i) {
      I k = i-h;
      if (! iter_less(i, k)) continue;
      std::iter_value_t<I> v = iter_save(i);
      I hole = i;
      do {
        iter_move(hole, k);
        hole = k;
      } while (hole-b >= h && iter_less(v, k -= h));
      valiter_load(hole, v);
    }
  }
}

/// Range version.
template<std::ranges::random_access_range R,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterLess = rf::iter_less,
         rf::lvalue_invocable<rng_iter_t<R>, rng_iter_t<R>> IterMove = rf::iter_move,
         rf::lvalue_invocable<rng_iter_t<R>> IterSave = rf::iter_save,
         rf::lvalue_invocable<rng_iter_t<R>, std::ranges::range_value_t<R>&> ValIterLoad = rf::valiter_load>
  requires std::sized_sentinel_for<std::ranges::sentinel_t<R>, rng_iter_t<R>> && std::indirectly_movable_storable<rng_iter_t<R>, rng_iter_t<R>>
void shell_sort_move_indirect(R&& r, IterLess iter_less = {}, IterMove iter_move = {},
    IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  rf::shell_sort_move_indirect(std::ranges::begin(r), std::ranges::end(r),
    std::move(iter_less), std::move(iter_move), std::move(iter_save), std::move(valiter_load));
}

/// This version moves greater elements to the right by steps of h instead of
/// swapping them, to reduce data movement (see insertion_sort_move). As
/// shell_sort_move_indirect, this refines `sort` in models/sorts/Shell.v.
///
/// Let S be the number of swaps of shell_sort_swap on the same input, and K the number of
/// insertions that move their element (each such element is moved out and back in once,
/// and each swap of shell_sort_swap becomes one shift by h):
/// #comparison (all cases) = (same as shell_sort_swap)
/// #move = S + 2K, with K <= Σ(N - h_k) ~ N log_3 N
/// #move (worst case) = Θ(N^(3/2))
/// #move (average case) ≈ 2.3 N^1.25 to 2.8 N^1.25 (measured on random permutations,
///   for N in [2^10, 2^18]; K is then 60% to 70% of Σ(N - h_k))
/// #move (best case) = 0
/// note: a swap typically being 3 moves, shell_sort_swap does ~5 N^1.25 moves in the
///   average case
/// precondition: bounded_range(b, e)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::indirectly_movable_storable<I, I>
void shell_sort_move(I b, S e, Less less = {}) {
  rf::shell_sort_move_indirect(b, e, rf::make_iter_less<I>(std::move(less)));
}

/// Range version.
template<std::ranges::random_access_range R,
         std::indirect_strict_weak_order<rng_iter_t<R>> Less = std::less<>>
  requires std::sized_sentinel_for<std::ranges::sentinel_t<R>, rng_iter_t<R>> && std::indirectly_movable_storable<rng_iter_t<R>, rng_iter_t<R>>
void shell_sort_move(R&& r, Less less = {}) {
  rf::shell_sort_move(std::ranges::begin(r), std::ranges::end(r), std::move(less));
}

} // namespace rf
