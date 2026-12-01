#pragma once
#include <algorithm>
#include <atomic>
#include <cassert>
#include <concepts>
#include <cstddef>
#include <functional>
#include <iterator>
#include <optional>
#include <ranges>
#include <stack>
#include <stdexcept>
#include <thread>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>
#include "functional.hpp"
#include "utility.hpp"

namespace rf {

/// Iterator requirements of the merge sorts using a buffer: elements of I are sorted in
/// place, moved to the buffer J and back.
template<typename I, typename J>
concept merge_sortable_iterators =
  std::random_access_iterator<I> && std::permutable<I> && std::indirectly_movable_storable<I, I> &&
  std::random_access_iterator<J> && std::indirectly_movable<I, J> && std::indirectly_movable<J, I>;

/// Requirements of the merge sorts using a buffer: elements of I are sorted in place,
/// moved to the buffer J and back, and compared with each other and with elements of
/// the buffer.
template<typename I, typename J, typename Less>
concept merge_sortable =
  merge_sortable_iterators<I, J> &&
  std::indirect_strict_weak_order<Less, I> && std::indirect_strict_weak_order<Less, I, J>;

/// Requirements of the operations given to the indirect merges and merge sorts. Each one
/// is given iterators, which can be useful to generate traces:
/// - iter_less(p, q) compares *p and *q (p, q of I or J), iter_less(v, q) compares v and *q
/// - iter_move(p, q) moves *q into *p (p, q of I or J; it is never called with p == q)
/// - iter_swap(p, q) exchanges *p and *q (it is never called with p == q)
/// - iter_save(p) moves *p out and returns it; valiter_load(p, v) moves v into *p
template<typename I, typename J, typename IterLess, typename IterMove, typename IterSwap,
         typename IterSave, typename ValIterLoad>
concept merge_indirect_ops =
  std::invocable<IterLess&, I, I> && std::invocable<IterLess&, I, J> &&
  std::invocable<IterLess&, std::iter_value_t<I>&, I> &&
  std::invocable<IterMove&, I, I> && std::invocable<IterMove&, I, J> && std::invocable<IterMove&, J, I> &&
  std::invocable<IterSwap&, I, I> &&
  std::invocable<IterSave&, I> &&
  std::convertible_to<std::invoke_result_t<IterSave&, I>, std::iter_value_t<I>> &&
  std::invocable<ValIterLoad&, I, std::iter_value_t<I>&>;

/// Below this size, merge_hybrid and merge_adaptive merge by insertion.
inline constexpr std::ptrdiff_t small_merge_size = 32;

/// Default block size of merge_sort_parallel.
inline constexpr std::ptrdiff_t parallel_block_size = 1 << 14;

namespace detail {

/// The operations of the indirect merges, by reference.
template<typename IterLess, typename IterMove, typename IterSwap, typename IterSave, typename ValIterLoad>
struct merge_ops {
  IterLess& less;
  IterMove& move;
  IterSwap& swap;
  IterSave& save;
  ValIterLoad& load;
};

template<typename IterLess, typename IterMove, typename IterSwap, typename IterSave, typename ValIterLoad>
merge_ops(IterLess&, IterMove&, IterSwap&, IterSave&, ValIterLoad&)
  -> merge_ops<IterLess, IterMove, IterSwap, IterSave, ValIterLoad>;

/// Default operations of the value versions, with a comparator of values.
template<typename I, typename Less>
struct value_merge_ops {
  rf::detail::iter_less_from<I, Less> less;
  rf::iter_move move;
  rf::iter_swap swap;
  rf::iter_save save;
  rf::valiter_load load;

  explicit value_merge_ops(Less l) : less(rf::make_iter_less<I>(std::move(l))) {}
  auto ops() { return detail::merge_ops{less, move, swap, save, load}; }
};

} // namespace detail

/////////////////////////////////////////////
// Merges
//
// All merges are stable: for equivalent elements, the one of the left run [b, m) comes
// first. Common precondition: bounded_range(b, m), bounded_range(m, e),
// is_sorted(b, m, less), is_sorted(m, e, less). Buffer elements must be objects that
// can be assigned to (e.g. default-constructed), and the buffer must not overlap [b, e).
//
// Each merge has an indirect version, given the operations of merge_indirect_ops (or
// the subset it uses), which makes the same comparisons and moves in the same order.
// The value version calls it with a comparator of iterators built from less.
/////////////////////////////////////////////

/// Indirect version of merge_with_buffer.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         std::invocable<I, I> IterLess = rf::iter_less,
         std::invocable<I, I> IterMove = rf::iter_move>
  requires std::invocable<IterMove&, J, I> && std::invocable<IterMove&, I, J>
void merge_with_buffer_indirect(I b, I m, I e, J bbuf, IterLess iter_less = {}, IterMove iter_move = {}) {
  I i1 = b;
  I i2 = m;
  J o = bbuf;
  while (i1 != m && i2 != e) {
    if (iter_less(i2, i1)) {
      iter_move(o, i2);
      ++i2;
    } else {
      iter_move(o, i1);
      ++i1;
    }
    ++o;
  }
  if (i2 == e && m != e) { // std::move_backward(i1, m, e)
    for (I s = m, d = e; s != i1;) {
      iter_move(--d, --s);
    }
  }
  for (J s = bbuf; s != o; ++s, ++b) { // std::move(bbuf, o, b)
    iter_move(b, s);
  }
}

/// Merges [b, m) and [m, e) into the buffer, then moves the result back.
/// This refines `merge` in models/sorts/Merge.v: same comparisons in the same order
/// (an element of the right run is taken only if it is strictly less). Once a run is
/// exhausted, the steps of the model that don't compare are bulk moves: the rest of the
/// right run is already in place, the rest of the left run goes to the end.
///
/// Let a = m-b, c = e-m, N = a+c. The merge stops comparing when a run is exhausted; the
/// tail left in the other run costs nothing if it is in the right run (already in place),
/// and one move per element if it is in the left run (moved to the end).
/// #comparison = N - (length of the tail), so min(a, c) <= #comparison <= N-1
/// #comparison (average case) = N - a/(c+1) - c/(a+1) (Knuth, TAOCP vol. 3, 5.2.4)
/// #move = 2N - 2 (right tail) - (left tail), so 2a <= #move <= 2N-1
///   (2a when every element of [b, m) is <= every element of [m, e); 2N-1 when the
///   greatest element is in [b, m) and the second greatest in [m, e))
/// precondition: [bbuf, bbuf + (e-b)) is a valid range
template<std::random_access_iterator I,
         std::random_access_iterator J,
         std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I> && std::indirectly_movable<I, J> && std::indirectly_movable<J, I>
void merge_with_buffer(I b, I m, I e, J bbuf, Less less = {}) {
  rf::merge_with_buffer_indirect(b, m, e, bbuf, rf::make_iter_less<I>(std::move(less)));
}

/// Indirect version of merge_left_buffer.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         std::invocable<I, J> IterLess = rf::iter_less,
         std::invocable<I, I> IterMove = rf::iter_move>
  requires std::invocable<IterMove&, J, I> && std::invocable<IterMove&, I, J>
void merge_left_buffer_indirect(I b, I m, I e, J bbuf, IterLess iter_less = {}, IterMove iter_move = {}) {
  J ebuf = bbuf;
  for (I s = b; s != m; ++s, ++ebuf) { // std::move(b, m, bbuf)
    iter_move(ebuf, s);
  }
  J i1 = bbuf;
  I i2 = m;
  I o = b;
  while (i1 != ebuf && i2 != e) {
    if (iter_less(i2, i1)) {
      iter_move(o, i2);
      ++i2;
    } else {
      iter_move(o, i1);
      ++i1;
    }
    ++o;
  }
  for (; i1 != ebuf; ++i1, ++o) { // std::move(i1, ebuf, o)
    iter_move(o, i1);
  }
}

/// Moves the left run [b, m) to the buffer, then merges the buffer and [m, e) into
/// [b, e). The output never overtakes the right run, so only m-b buffer elements are
/// needed, and the rest of the right run is already in place when the buffer is
/// exhausted.
/// As merge_with_buffer, this refines `merge` in models/sorts/Merge.v: same comparisons
/// in the same order, only the moves differ.
///
/// #comparison = (same as merge_with_buffer)
/// #move = (m-b) + N - (right tail): the left run is moved to the buffer, then every
///   element is moved to its place, except the tail of the right run
///   2(m-b) <= #move <= 2(m-b) + (e-m) (the latter when the greatest element is in [b, m))
/// precondition: [bbuf, bbuf + (m-b)) is a valid range
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_left_buffer(I b, I m, I e, J bbuf, Less less = {}) {
  rf::merge_left_buffer_indirect(b, m, e, bbuf, rf::make_iter_less<I>(std::move(less)));
}

/// In-place merge by rotations, without buffer. While the first element of the right
/// run is less than the first element of the left run, the block of the right run that
/// is less than it is rotated before the left run; otherwise the elements of the left
/// run that are not greater stay in place.
///
/// #comparison = O(N log N) (binary searches)
/// #move = O(N²) in the worst case (one rotation of the left run per block)
template<std::random_access_iterator I, std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I>
void merge_inplace_naive(I b, I m, I e, Less less = {}) {
  while (b != m && m != e) {
    if (less(*m, *b)) {
      I const j = std::lower_bound(std::next(m), e, *b, less); // [m, j) < *b
      b = std::rotate(b, m, j);
      m = j;
    } else {
      b = std::upper_bound(std::next(b), m, *b, less); // [b, new b) <= *b
    }
  }
}

namespace detail {

/// std::lower_bound(b, e, *pivot, less), with the same comparisons: iter_less(i, pivot).
template<typename I, typename IterLess>
I lower_bound_indirect(I b, I e, I pivot, IterLess& iter_less) {
  auto len = e - b;
  while (len > 0) {
    auto const half = len/2;
    I const mid = b + half;
    if (iter_less(mid, pivot)) {
      b = mid + 1;
      len = len - half - 1;
    } else {
      len = half;
    }
  }
  return b;
}

/// std::upper_bound(b, e, *pivot, less), with the same comparisons: iter_less(pivot, i).
template<typename I, typename IterLess>
I upper_bound_indirect(I b, I e, I pivot, IterLess& iter_less) {
  auto len = e - b;
  while (len > 0) {
    auto const half = len/2;
    I const mid = b + half;
    if (iter_less(pivot, mid)) {
      len = half;
    } else {
      b = mid + 1;
      len = len - half - 1;
    }
  }
  return b;
}

/// Rotation by swaps: [m, e) is moved before [b, m). Returns the new position
/// of *b.
template<typename I, typename IterSwap>
I rotate_indirect(I b, I m, I e, IterSwap& iter_swap) {
  if (b == m) return e;
  if (m == e) return b;
  I const res = b + (e - m);
  I first2 = m;
  do {
    iter_swap(b, first2);
    ++b;
    ++first2;
    if (b == m) m = first2;
  } while (first2 != e);
  first2 = m;
  while (first2 != e) {
    iter_swap(b, first2);
    ++b;
    ++first2;
    if (b == m) {
      m = first2;
    } else if (first2 == e) {
      first2 = m;
    }
  }
  return res;
}

template<typename I, typename IterLess, typename IterSwap>
void merge_inplace_impl(I b, I m, I e, IterLess& iter_less, IterSwap& iter_swap) {
  if (b == m || m == e) return;
  if (e-b == 2) {
    if (iter_less(m, b)) iter_swap(b, m);
    return;
  }
  auto const len1 = m-b;
  auto const len2 = e-m;
  // Split the longest run in its middle, and the other run at the same value, so that
  // [b, i) [m, j) and [i, m) [j, e) can be merged separately once [i, m) and [m, j) are
  // swapped.
  auto const [i, j] = (len1 >= len2)
    ? std::pair{b + len1/2, detail::lower_bound_indirect(m, e, b + len1/2, iter_less)}
    : std::pair{detail::upper_bound_indirect(b, m, m + len2/2, iter_less), m + len2/2};
  I const k = detail::rotate_indirect(i, m, j, iter_swap);
  detail::merge_inplace_impl(b, i, k, iter_less, iter_swap);
  detail::merge_inplace_impl(k, j, e, iter_less, iter_swap);
}

} // namespace detail

/// Indirect version of merge_inplace.
template<std::random_access_iterator I,
         std::invocable<I, I> IterLess = rf::iter_less,
         std::invocable<I, I> IterSwap = rf::iter_swap>
void merge_inplace_indirect(I b, I m, I e, IterLess iter_less = {}, IterSwap iter_swap = {}) {
  detail::merge_inplace_impl(b, m, e, iter_less, iter_swap);
}

/// In-place merge without buffer, by divide and conquer: one run is split in
/// its middle, the other one at the same value with a binary search, the two
/// middle blocks are swapped by a rotation, and the two halves are merged
/// recursively. Rotations are made of swaps (see detail::rotate_indirect), so
/// that the indirect version sees every exchange.
///
/// #comparison = O(N log N)
/// #swap = O(N log N)
/// recursion depth = O(log N)
template<std::random_access_iterator I, std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::permutable<I>
void merge_inplace(I b, I m, I e, Less less = {}) {
  rf::merge_inplace_indirect(b, m, e, rf::make_iter_less<I>(std::move(less)));
}

/// Range version. m must be an iterator of r.
template<std::ranges::random_access_range R,
         std::indirect_strict_weak_order<std::ranges::iterator_t<R>> Less = std::less<>>
  requires std::ranges::sized_range<R> && std::permutable<std::ranges::iterator_t<R>>
void merge_inplace(R&& r, std::ranges::iterator_t<R> m, Less less = {}) {
  auto const b = std::ranges::begin(r);
  rf::merge_inplace(b, m, std::ranges::next(b, std::ranges::end(r)), std::move(less));
}

/// Indirect version of merge_insertion.
template<std::random_access_iterator I,
         std::invocable<I, I> IterLess = rf::iter_less,
         std::invocable<I, I> IterMove = rf::iter_move,
         typename IterSave = rf::iter_save,
         std::invocable<I, std::iter_value_t<I>&> ValIterLoad = rf::valiter_load>
  requires std::indirectly_movable_storable<I, I> &&
           std::invocable<IterLess&, std::iter_value_t<I>&, I> &&
           std::convertible_to<std::invoke_result_t<IterSave&, I>, std::iter_value_t<I>>
void merge_insertion_indirect(I b, I m, I e, IterLess iter_less = {}, IterMove iter_move = {},
    IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  if (b == m) {
    // [b, b+1) is the sorted prefix: inserting *b would make no comparison
    if (m == e) return;
    ++m;
  }
  for (I i = m; i != e; ++i) {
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

/// Merge by insertion: each element of [m, e) is inserted in the sorted prefix, as in
/// insertion_sort_move (an element already in place is not moved). Only [b, m) needs
/// to be sorted (if b == m, [m, e) is sorted by insertion), but it is efficient only when
/// both runs are sorted and short.
///
/// #comparison <= (e-m) + #inversions
/// #move = #inversions + 2K (K: number of elements of [m, e) that are moved)
/// With both runs sorted, a = m-b, c = e-m (each element of [m, e) costs one comparison
/// plus one per greater element of [b, m) that it passes, minus one for the element that
/// reaches b, if any):
/// #comparison (best case) = c
/// #comparison (average case) = ac/2 + c - c/(a+c)
/// #comparison (worst case) = ac + c - 1 (every element of [m, e) is less than [b, m))
/// #move (best case) = 0
/// #move (average case) = ac/2 + 2c - 2c/(a+1)
/// #move (worst case) = ac + 2c
/// precondition: is_sorted(b, m, less)
template<std::random_access_iterator I, std::indirect_strict_weak_order<I> Less = std::less<>>
  requires std::indirectly_movable_storable<I, I>
void merge_insertion(I b, I m, I e, Less less = {}) {
  rf::merge_insertion_indirect(b, m, e, rf::make_iter_less<I>(std::move(less)));
}

/// Range version. m must be an iterator of r.
template<std::ranges::random_access_range R,
         std::indirect_strict_weak_order<std::ranges::iterator_t<R>> Less = std::less<>>
  requires std::ranges::sized_range<R> && std::indirectly_movable_storable<std::ranges::iterator_t<R>, std::ranges::iterator_t<R>>
void merge_insertion(R&& r, std::ranges::iterator_t<R> m, Less less = {}) {
  auto const b = std::ranges::begin(r);
  rf::merge_insertion(b, m, std::ranges::next(b, std::ranges::end(r)), std::move(less));
}

namespace detail {

template<typename I, typename J, typename Ops>
void merge_buffered_impl(I b, I m, I e, J bbuf, J ebuf, Ops ops) {
  if (ebuf-bbuf >= e-b) {
    rf::merge_with_buffer_indirect(b, m, e, bbuf, std::ref(ops.less), std::ref(ops.move));
  } else {
    rf::merge_inplace_indirect(b, m, e, std::ref(ops.less), std::ref(ops.swap));
  }
}

template<typename I, typename J, typename Ops>
void merge_left_buffered_impl(I b, I m, I e, J bbuf, J ebuf, Ops ops) {
  if (ebuf-bbuf >= m-b) {
    rf::merge_left_buffer_indirect(b, m, e, bbuf, std::ref(ops.less), std::ref(ops.move));
  } else {
    rf::merge_inplace_indirect(b, m, e, std::ref(ops.less), std::ref(ops.swap));
  }
}

template<typename I, typename J, typename Ops>
void merge_hybrid_impl(I b, I m, I e, J bbuf, J ebuf, Ops ops) {
  if (e-b < small_merge_size) {
    rf::merge_insertion_indirect(b, m, e, std::ref(ops.less), std::ref(ops.move), std::ref(ops.save), std::ref(ops.load));
  } else {
    detail::merge_left_buffered_impl(b, m, e, bbuf, ebuf, ops);
  }
}

template<typename I, typename J, typename Ops>
void merge_adaptive_impl(I b, I m, I e, J bbuf, J ebuf, Ops ops) {
  if (b == m || m == e || ! ops.less(m, std::prev(m))) return;
  detail::merge_hybrid_impl(b, m, e, bbuf, ebuf, ops);
}

} // namespace detail


/// Indirect version of merge_buffered.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_buffered_indirect(I b, I m, I e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::merge_buffered_impl(b, m, e, bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load});
}

/// merge_with_buffer if the buffer can hold [b, e), merge_inplace otherwise.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_buffered(I b, I m, I e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::merge_buffered_impl(b, m, e, bbuf, ebuf, ops.ops());
}

/// Indirect version of merge_left_buffered.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_left_buffered_indirect(I b, I m, I e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::merge_left_buffered_impl(b, m, e, bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load});
}

/// merge_left_buffer if the buffer can hold [b, m), merge_inplace otherwise.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_left_buffered(I b, I m, I e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::merge_left_buffered_impl(b, m, e, bbuf, ebuf, ops.ops());
}

/// Indirect version of merge_hybrid.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_hybrid_indirect(I b, I m, I e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::merge_hybrid_impl(b, m, e, bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load});
}

/// merge_insertion below small_merge_size elements, merge_left_buffered otherwise.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_hybrid(I b, I m, I e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::merge_hybrid_impl(b, m, e, bbuf, ebuf, ops.ops());
}

/// Indirect version of merge_adaptive.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_adaptive_indirect(I b, I m, I e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::merge_adaptive_impl(b, m, e, bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load});
}

/// merge_hybrid, except that nothing is done (one comparison) if the runs are already
/// in order, which makes merge_sort_adaptive linear on sorted input.
template<std::random_access_iterator I,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_adaptive(I b, I m, I e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::merge_adaptive_impl(b, m, e, bbuf, ebuf, ops.ops());
}

/////////////////////////////////////////////
// Top-down merge sorts
//
// They split [b, e) at b + (e-b)/2, sort both halves recursively and merge them, as
// `sort` in models/sorts/Merge.v. They are stable. They differ by their merge, and
// thus by the buffer they need to avoid in-place merges (which are slower).
//
// Each one has an indirect version, given the operations of merge_indirect_ops, which
// makes the same comparisons, moves and swaps in the same order.
//
// Complexity notation: N = e-b, lg = log2. The exact counts are for N = 2^k, with a
// buffer large enough to avoid in-place merges (they then make no swap). The average
// cases are over random permutations; they sum the average merge cost (see
// merge_with_buffer) over the levels of the recursion, which gives the constant
//   α = Σ_{j=0}^{k-1} 1/(2^j+1) ≈ 1.2645 (its limit, which it approaches within 2/N).
// The values are checked against the counts of sort_bench --count-ops and
// tests/test_merge_sort.cpp.
/////////////////////////////////////////////

namespace detail {

template<typename I, typename J, typename Ops, typename Merge>
void top_down_merge_sort(I b, I e, J bbuf, J ebuf, Ops ops, Merge merge) {
  auto const len = e - b;
  if (len < 2) return;
  I const mid = b + len/2;
  detail::top_down_merge_sort(b, mid, bbuf, ebuf, ops, merge);
  detail::top_down_merge_sort(mid, e, bbuf, ebuf, ops, merge);
  merge(b, mid, e, bbuf, ebuf, ops);
}

struct merge_buffered_fn {
  void operator()(auto... args) const { detail::merge_buffered_impl(args...); }
};
struct merge_left_buffered_fn {
  void operator()(auto... args) const { detail::merge_left_buffered_impl(args...); }
};
struct merge_hybrid_fn {
  void operator()(auto... args) const { detail::merge_hybrid_impl(args...); }
};
struct merge_adaptive_fn {
  void operator()(auto... args) const { detail::merge_adaptive_impl(args...); }
};

template<typename J, typename B>
J buffer_end(J bbuf, B&& buf) {
  return std::ranges::next(bbuf, std::ranges::end(buf));
}

} // namespace detail

/// Indirect version of merge_sort.
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_sort_indirect(I b, S e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load},
    detail::merge_buffered_fn{});
}

/// Refines `sort` in models/sorts/Merge.v when the buffer holds e-b elements: the merges
/// are then all merge_with_buffer. With a smaller buffer, the merges too big for it are
/// done in place.
///
/// With a buffer of N elements (see the notation above the top-down merge sorts):
/// #comparison (best case) = (N/2) lg N (e.g. sorted input: each merge compares the left
///   run with the first element of the right run)
/// #comparison (average case) = N lg N - αN
/// #comparison (worst case) = N lg N - N + 1 (each merge of n elements makes n-1
///   comparisons); for any N: N⌈lg N⌉ - 2^⌈lg N⌉ + 1
/// #move (best case) = N lg N (sorted input: the right runs stay in place)
/// #move (average case) = 2N lg N - 1.5αN
/// #move (worst case) = 2N lg N - N + 1 (each merge of n elements makes 2n-1 moves)
/// #swap = 0 (swaps only happen in in-place merges, with a smaller buffer)
/// extra space: the buffer, and a recursion depth of ⌈lg N⌉
/// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops(), detail::merge_buffered_fn{});
}

/// Range version.
template<std::ranges::random_access_range R,
         std::ranges::random_access_range Buf,
         typename Less = std::less<>>
  requires std::ranges::sized_range<R> && std::ranges::sized_range<Buf> &&
           merge_sortable<std::ranges::iterator_t<R>, std::ranges::iterator_t<Buf>, Less>
void merge_sort(R&& r, Buf&& buf, Less less = {}) {
  auto const bbuf = std::ranges::begin(buf);
  rf::merge_sort(std::ranges::begin(r), std::ranges::end(r), bbuf, detail::buffer_end(bbuf, buf), std::move(less));
}

/// Indirect version of merge_sort_left_buffer.
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_sort_left_buffer_indirect(I b, S e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load},
    detail::merge_left_buffered_fn{});
}

/// Merges with merge_left_buffered: a buffer of (e-b)/2 elements avoids in-place merges.
/// Refines `sort` in models/sorts/Merge.v when the buffer holds (e-b)/2 elements: every
/// left half then fits in it, so the merges are all merge_left_buffer. With a smaller
/// buffer, the merges too big for it are done in place.
///
/// With a buffer of N/2 elements (see the notation above the top-down merge sorts):
/// #comparison (all cases) = (same as merge_sort)
/// #move (best case) = N lg N (sorted input)
/// #move (average case) = 1.5 N lg N - αN/2
/// #move (worst case) = 1.5 N lg N (the greatest element of each merge is in its left run)
/// #swap = 0
/// note: it saves ~N/2 moves per level over merge_sort on average, and halves the buffer.
/// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_left_buffer(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops(), detail::merge_left_buffered_fn{});
}

/// Range version.
template<std::ranges::random_access_range R,
         std::ranges::random_access_range Buf,
         typename Less = std::less<>>
  requires std::ranges::sized_range<R> && std::ranges::sized_range<Buf> &&
           merge_sortable<std::ranges::iterator_t<R>, std::ranges::iterator_t<Buf>, Less>
void merge_sort_left_buffer(R&& r, Buf&& buf, Less less = {}) {
  auto const bbuf = std::ranges::begin(buf);
  rf::merge_sort_left_buffer(std::ranges::begin(r), std::ranges::end(r), bbuf, detail::buffer_end(bbuf, buf), std::move(less));
}

/// Indirect version of merge_sort_hybrid.
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_sort_hybrid_indirect(I b, S e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load},
    detail::merge_hybrid_fn{});
}

/// Merges with merge_hybrid: insertion for small merges, a buffer of (e-b)/2 elements
/// avoids in-place merges.
///
/// With a buffer of N/2 elements and N >= 32 (see the notation above the top-down merge
/// sorts). The merges of the 4 lowest levels (n = 2, 4, 8, 16 < small_merge_size) are
/// merge_insertion, the others merge_left_buffer:
/// #comparison (best case) = (N/2) lg N (sorted input)
/// #comparison (average case) = N lg N + (41/32 + 103/90 - α)N ≈ N lg N + 1.16N
/// #comparison (worst case) = N lg N + 4.5N + 1 (the 16-element blocks are reversed,
///   and the merges above them make n-1 comparisons)
/// #move (best case) = N(lg N - 4) (sorted input: the insertions move nothing)
/// #move (average case) = 1.5 N lg N + (53/45 - α/2)N ≈ 1.5 N lg N + 0.55N
/// #move (worst case) = 1.5 N lg N + 5.5N (e.g. reversed input)
/// #swap = 0
/// note: on average it makes ~2.4N more comparisons and ~1.2N more moves than
///   merge_sort_left_buffer: the small merges by insertion can only pay off by being
///   cheaper per operation (no buffer, short loops), not by making fewer operations.
/// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_hybrid(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops(), detail::merge_hybrid_fn{});
}

/// Range version.
template<std::ranges::random_access_range R,
         std::ranges::random_access_range Buf,
         typename Less = std::less<>>
  requires std::ranges::sized_range<R> && std::ranges::sized_range<Buf> &&
           merge_sortable<std::ranges::iterator_t<R>, std::ranges::iterator_t<Buf>, Less>
void merge_sort_hybrid(R&& r, Buf&& buf, Less less = {}) {
  auto const bbuf = std::ranges::begin(buf);
  rf::merge_sort_hybrid(std::ranges::begin(r), std::ranges::end(r), bbuf, detail::buffer_end(bbuf, buf), std::move(less));
}

/// Indirect version of merge_sort_adaptive.
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_sort_adaptive_indirect(I b, S e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load},
    detail::merge_adaptive_fn{});
}

/// Merges with merge_adaptive: as merge_sort_hybrid, and runs already in order are not
/// merged (N-1 comparisons on sorted input).
///
/// With a buffer of N/2 elements and N >= 32 (see the notation above the top-down merge
/// sorts). Each of the N-1 merges first compares the first element of its right run with
/// the last element of its left run:
/// #comparison (best case) = N-1 (sorted input)
/// #comparison (average case) = (that of merge_sort_hybrid) + Σ_merges (1 - (n/2)/C(n, n/2))
///   ≈ N lg N + 1.82N (n: size of the merge; a merge whose runs are in order, with
///   probability 1/C(n, n/2), costs 1 comparison instead of n/2)
/// #comparison (worst case) = N lg N + 5.5N (that of merge_sort_hybrid, plus N-1)
/// #move (best case) = 0
/// #move (average case) ≈ (that of merge_sort_hybrid): the merges skipped below 32
///   elements move nothing in merge_sort_hybrid either, and above, runs in order are rare
/// #move (worst case) = 1.5 N lg N + 5.5N (as merge_sort_hybrid)
/// #swap = 0
/// note: when the runs are not in order, the first comparison of the merge repeats the
///   check (merge_insertion first compares the same two elements), hence the N-1
///   comparisons over merge_sort_hybrid in the worst case.
/// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_adaptive(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::top_down_merge_sort(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops(), detail::merge_adaptive_fn{});
}

/// Range version.
template<std::ranges::random_access_range R,
         std::ranges::random_access_range Buf,
         typename Less = std::less<>>
  requires std::ranges::sized_range<R> && std::ranges::sized_range<Buf> &&
           merge_sortable<std::ranges::iterator_t<R>, std::ranges::iterator_t<Buf>, Less>
void merge_sort_adaptive(R&& r, Buf&& buf, Less less = {}) {
  auto const bbuf = std::ranges::begin(buf);
  rf::merge_sort_adaptive(std::ranges::begin(r), std::ranges::end(r), bbuf, detail::buffer_end(bbuf, buf), std::move(less));
}

/////////////////////////////////////////////
// merge_sort_stack
/////////////////////////////////////////////

namespace detail {

template<std::random_access_iterator I>
struct subrange_depth {
  I begin;
  I end;
  std::size_t depth;
};

/// Binary counter of sorted runs. slots[k] holds a run of weight 2^k, where a leaf at
/// the maximal depth D of the recursion tree weighs 1 (and a leaf at depth D-1 weighs
/// 2: top-down halving puts every leaf at depth D-1 or D). Runs are added from left to
/// right; adding a run of weight 2^k merges it with the occupied slots k, k+1, ...,
/// which hold the adjacent runs at its left.
template<typename I, typename J, typename Ops>
struct run_counter {
  J bbuf;
  J ebuf;
  Ops ops;
  std::vector<std::optional<std::pair<I, I>>> slots;

  void add(std::pair<I, I> run, std::size_t power) {
    if (power >= slots.size()) {
      slots.resize(power+1);
    }
    auto s = slots.begin() + static_cast<std::ptrdiff_t>(power);
    for (; s != slots.end() && s->has_value(); ++s) {
      auto const [b1, e1] = s->value();
      assert(e1 == run.first); // adjacency
      detail::merge_buffered_impl(b1, e1, run.second, bbuf, ebuf, ops);
      s->reset();
      run.first = b1;
    }
    if (s != slots.end()) {
      *s = run;
    } else {
      slots.emplace_back(run);
    }
  }

  /// Multiplies the weights of the runs by 2^n (the maximal depth increased by n).
  void lshift(std::size_t n) {
    auto const old_size = static_cast<std::ptrdiff_t>(slots.size());
    slots.resize(slots.size() + n);
    std::rotate(slots.begin(), slots.begin() + old_size, slots.end());
  }

  /// True iff exactly one run is left, in the last slot.
  [[nodiscard]] bool has_single_run() const {
    auto const i = std::ranges::find_if(slots, [](auto const& slot) {return slot.has_value();});
    return i != slots.end() && std::next(i) == slots.end();
  }
};

template<typename I, typename J, typename Ops>
void merge_sort_stack_impl(I b, I e, J bbuf, J ebuf, Ops ops) {
  std::stack<detail::subrange_depth<I>> to_sort;
  detail::run_counter<I, J, Ops> sorted{bbuf, ebuf, ops, {}};
  std::optional<std::size_t> max_depth;
  to_sort.push({b, e, 0});
  while (! to_sort.empty()) {
    auto const [rb, re, depth] = to_sort.top();
    to_sort.pop();
    auto const len = re - rb;
    if (len < 2) {
      if (! max_depth.has_value()) {
        max_depth = depth;
      } else if (depth > *max_depth) {
        sorted.lshift(depth - *max_depth);
        max_depth = depth;
      }
      sorted.add({rb, re}, *max_depth - depth);
    } else {
      I const mid = rb + len/2;
      to_sort.push({mid, re, depth+1});
      to_sort.push({rb, mid, depth+1});
    }
  }
  assert(sorted.has_single_run());
}

} // namespace detail

/// Indirect version of merge_sort_stack.
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename IterLess = rf::iter_less,
         typename IterMove = rf::iter_move,
         typename IterSwap = rf::iter_swap,
         typename IterSave = rf::iter_save,
         typename ValIterLoad = rf::valiter_load>
  requires merge_sortable_iterators<I, J> &&
           merge_indirect_ops<I, J, IterLess, IterMove, IterSwap, IterSave, ValIterLoad>
void merge_sort_stack_indirect(I b, S e, J bbuf, J ebuf, IterLess iter_less = {}, IterMove iter_move = {},
    IterSwap iter_swap = {}, IterSave iter_save = {}, ValIterLoad valiter_load = {}) {
  detail::merge_sort_stack_impl(b, std::ranges::next(b, e), bbuf, ebuf, detail::merge_ops{iter_less, iter_move, iter_swap, iter_save, valiter_load});
}

/// Same merges, in the same order, as merge_sort, but the recursion is replaced by an
/// explicit stack of subranges to sort and a binary counter of sorted runs. It is still
/// top-down (it is not a bottom-up merge sort).
/// As merge_sort, this refines `sort` in models/sorts/Merge.v when the buffer holds e-b
/// elements.
///
/// #comparison, #move, #swap: same as merge_sort (same merges)
/// extra space: the buffer, a stack of O(lg N) subranges and O(lg N) run slots
/// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_stack(I b, S e, J bbuf, J ebuf, Less less = {}) {
  detail::value_merge_ops<I, Less> ops(std::move(less));
  detail::merge_sort_stack_impl(b, std::ranges::next(b, e), bbuf, ebuf, ops.ops());
}

/// Range version.
template<std::ranges::random_access_range R,
         std::ranges::random_access_range Buf,
         typename Less = std::less<>>
  requires std::ranges::sized_range<R> && std::ranges::sized_range<Buf> &&
           merge_sortable<std::ranges::iterator_t<R>, std::ranges::iterator_t<Buf>, Less>
void merge_sort_stack(R&& r, Buf&& buf, Less less = {}) {
  auto const bbuf = std::ranges::begin(buf);
  rf::merge_sort_stack(std::ranges::begin(r), std::ranges::end(r), bbuf, detail::buffer_end(bbuf, buf), std::move(less));
}

/////////////////////////////////////////////
// merge_sort_parallel, merge_sort_parallel_unbalanced
//
// Both build a tree of tasks: the leaves (sort_task) sort blocks of [b, e) with
// merge_sort_adaptive, and the other nodes (merge_task) merge the ranges of their two
// children with merge_adaptive. They differ by the shape of the tree, and they run it with
// the same lock-free scheduler (detail::run_task_tree).
/////////////////////////////////////////////

namespace detail {

template<std::random_access_iterator I>
struct sort_task {
  I b, e;
  bool merged;
};

template<std::random_access_iterator I, std::random_access_iterator J>
class mergesort_task;

template<std::random_access_iterator I,
         std::random_access_iterator J>
struct merge_task {
  J bbuf, ebuf;
  using mergesort_task = detail::mergesort_task<I, J>;
  mergesort_task* left;
  mergesort_task* right;
  bool merged;
  std::atomic<int> pending; // children not done yet
};

/// Node of the task tree of merge_sort_parallel: a leaf (sort_task) sorts [b, e), a
/// merge_task merges the ranges of its two children. `merged` (the node has a parent) is
/// only used while the tree of merge_sort_parallel_unbalanced is built.
template<std::random_access_iterator I, std::random_access_iterator J>
class mergesort_task {
  using sort_task = detail::sort_task<I>;
  using merge_task = detail::merge_task<I, J>;
  std::variant<sort_task, merge_task> task;
  mergesort_task* parent_task = nullptr; // nullptr for the root
public:
  mergesort_task() = default;
  mergesort_task(sort_task t) : task(std::move(t)) {
  }
  mergesort_task& operator=(sort_task t) {
    task = std::move(t);
    return *this;
  }
  // merge_task is not movable (atomic member): it is constructed in place
  void emplace_merge(J bbuf, J ebuf, mergesort_task* left, mergesort_task* right) {
    task.template emplace<merge_task>(bbuf, ebuf, left, right, false, 2);
  }
  template<std::invocable<sort_task const&> F1, std::invocable<merge_task const&> F2>
  decltype(auto) match(F1 f1, F2 f2) const {
    return rf::match(task, f1, f2);
  }
  template<std::invocable<sort_task&> F1, std::invocable<merge_task&> F2>
  decltype(auto) match(F1 f1, F2 f2) {
    return rf::match(task, f1, f2);
  }
  /// Beginning of the range of the task: the beginning of its leftmost leaf.
  I begin() const {
    return match(
      [](sort_task const& t)  {
        return t.b;
      },
      [](merge_task const& t) {
        std::optional<I> res;
        mergesort_task* p = t.left;
        while (! res.has_value()) {
          assert(p != nullptr);
          p->match(
            [&res](sort_task const& u) { res = u.b; },
            [&p](merge_task const& u)  { p = u.left; }
          );
        }
        return res.value();
      }
    );
  }
  /// End of the range of the task: the end of its rightmost leaf.
  I end() const {
    return match(
      [](sort_task const& t)  {
        return t.e;
      },
      [](merge_task const& t) {
        std::optional<I> res;
        mergesort_task* p = t.right;
        while (! res.has_value()) {
          assert(p != nullptr);
          p->match(
            [&res](sort_task const& u) { res = u.e; },
            [&p](merge_task const& u)  { p = u.right; }
          );
        }
        return res.value();
      }
    );
  }
  bool merged() const {
    return std::visit([](auto const& t) {return t.merged;}, task);
  }
  void set_merged() {
    std::visit([](auto& t) {t.merged = true;}, task);
  }
  mergesort_task* parent() const {
    return parent_task;
  }
  void set_parent(mergesort_task* p) {
    parent_task = p;
  }
  // Called when a child is done. Returns true for the last child: its thread then runs this merge.
  // acq_rel makes the sibling's writes visible to that thread.
  bool child_done() {
    merge_task* t = std::get_if<merge_task>(&task);
    if (t == nullptr) throw std::runtime_error("child_done: sort task!");
    return t->pending.fetch_sub(1, std::memory_order_acq_rel) == 1;
  }
};

/// The buffer slice of a task whose range is [range_b, range_b + range_len): the range
/// scaled by 1/2 (relative to b), clamped to the buffer. Tasks with disjoint ranges (i.e.
/// that may run concurrently) get disjoint slices, and a slice has (range_len)/2 elements if
/// the buffer has (e-b)/2.
template<typename I, typename J>
std::pair<J, J> parallel_buffer_slice(I b, J bbuf, J ebuf, I range_b, std::iter_difference_t<I> range_len) {
  using DJ = std::iter_difference_t<J>;
  DJ const size = ebuf - bbuf;
  DJ const buf_begin = std::min(static_cast<DJ>((range_b - b)/2), size);
  DJ const buf_end = std::min(static_cast<DJ>(buf_begin + range_len/2), size);
  return {bbuf + buf_begin, bbuf + buf_end};
}

/// Runs the task tree of a parallel merge sort of [b, e): tasks[0, leaf_count) are the
/// leaves, the other tasks are merges, and each task but the root has its parent set.
/// Lock-free scheduling: threads claim leaves with an atomic counter. The thread that
/// completes the last child of a merge runs that merge itself, then goes on upwards.
/// At most one thread per leaf is used, the calling thread included.
/// Each created thread works with its own copy of less, made on the calling thread; the
/// calling thread works with less itself. No comparison object is shared between threads.
template<typename I, typename J, typename Less>
void run_task_tree(std::vector<mergesort_task<I, J>>& tasks, std::size_t leaf_count,
                   I b, J bbuf, J ebuf, Less& less) {
  using mergesort_task = detail::mergesort_task<I, J>;
  std::atomic<std::size_t> next_leaf = 0;
  // thread_less: the comparison object of the thread running the task.
  auto run_task = [&](mergesort_task const& task, Less& thread_less) {
    task.match(
      [&](detail::sort_task<I> const& t) {
        auto const [leaf_bbuf, leaf_ebuf] = detail::parallel_buffer_slice(b, bbuf, ebuf, t.b, t.e-t.b);
        rf::merge_sort_adaptive(t.b, t.e, leaf_bbuf, leaf_ebuf, std::ref(thread_less));
      },
      [&](detail::merge_task<I, J> const& t) {
        rf::merge_adaptive(t.left->begin(), t.left->end(), t.right->end(), t.bbuf, t.ebuf, std::ref(thread_less));
      }
    );
  };
  auto work = [&](Less& thread_less) {
    while (true) {
      std::size_t const idx = next_leaf.fetch_add(1, std::memory_order_relaxed);
      if (idx >= leaf_count) return;
      run_task(tasks[idx], thread_less);
      for (mergesort_task* p = tasks[idx].parent(); p != nullptr && p->child_done(); p = p->parent()) {
        run_task(*p, thread_less);
      }
    }
  };
  std::size_t const thread_count = std::min<std::size_t>(std::thread::hardware_concurrency(), leaf_count);
  // Joins the threads on destruction, like std::jthread (not used: libc++ 18 only provides
  // it with -fexperimental-library).
  struct joiner {
    std::vector<std::thread> threads;
    joiner() = default;
    joiner(joiner const&) = delete;
    joiner& operator=(joiner const&) = delete;
    ~joiner() {
      for (std::thread& th : threads) th.join();
    }
  };
  // Declared last: on an exception, the threads are joined before what they use is destroyed.
  joiner j;
  j.threads.reserve(thread_count > 0 ? thread_count-1 : 0);
  for (std::size_t k = 1; k < thread_count; ++k) {
    // less is copied here, on the calling thread, so an exception from the copy propagates.
    j.threads.emplace_back([&work, thread_less = less]() mutable { work(thread_less); });
  }
  work(less); // the calling thread works too; the threads are joined on return
}

} // namespace detail

/// Parallel merge sort. [b, e) is split in halves as in merge_sort_adaptive (at b + (e-b)/2),
/// recursively, down to blocks of at most block_size elements. The blocks are sorted
/// concurrently with merge_sort_adaptive, and each pair of sorted halves is merged with
/// merge_adaptive as soon as both are sorted, by the thread that sorted the last one.
/// Every left half fits in the buffer slice of its merge, so with a buffer of (e-b)/2
/// elements or more there is no in-place merge: this makes the same merges, comparisons and
/// moves as merge_sort_adaptive (with a buffer of (e-b)/2 elements), only their order across
/// blocks differs.
///
/// #comparison, #move, #swap: same as merge_sort_adaptive, with a buffer of N/2 elements
///   (the work, summed over the threads)
/// span: each merge is sequential, so the critical path is the sort of one block plus the
///   merges from that block to the root, of sizes 2B, 4B, ..., N (B: block size): about
///   2N comparisons and 3N moves. The speedup over merge_sort_adaptive is thus at most
///   about (lg N)/2, whatever the number of threads.
///
/// note: up to std::thread::hardware_concurrency() - 1 threads are created on each call
///   (fewer if there are fewer blocks); the calling thread works too.
/// note: less is not shared: each created thread uses its own copy of less, made on the
///   calling thread, and the calling thread uses less. So the state of a stateful less
///   (e.g. a counter) is spread over these copies.
/// note: an exception thrown by less or by a move on a created thread calls std::terminate.
///   On the calling thread (or a std::system_error from the creation of a thread, or an
///   exception from a copy of less), it propagates once the threads are joined, and
///   [b, e) is left partly sorted (and it may not be a permutation of the input if a move
///   threw).
/// precondition: bounded_range(b, e), bounded_range(bbuf, ebuf)
/// precondition: block_size > 0
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_parallel(I b, S e, J bbuf, J ebuf, Less less = {},
                         std::iter_difference_t<I> block_size = parallel_block_size) {
  assert(block_size > 0);
  using D = std::iter_difference_t<I>;
  I const last = std::ranges::next(b, e);
  D const len = last - b;
  if (len <= block_size || std::thread::hardware_concurrency() <= 1) {
    rf::merge_sort_adaptive(b, last, bbuf, ebuf, std::move(less));
    return;
  }

  using mergesort_task = detail::mergesort_task<I, J>;
  auto const count_leaves = [block_size](this auto const& self, D n) -> std::size_t {
    return n <= block_size ? 1 : self(n/2) + self(n - n/2);
  };
  std::size_t const sort_task_count = count_leaves(len);
  std::vector<mergesort_task> tasks(2*sort_task_count - 1);

  // Leaves at [0, sort_task_count), merges after them (in post-order).
  std::size_t next_leaf = 0;
  std::size_t next_merge = sort_task_count;
  auto const build = [&](this auto const& self, I rb, I re) -> mergesort_task* {
    D const range_len = re - rb;
    if (range_len <= block_size) {
      mergesort_task* const t = &tasks[next_leaf++];
      *t = detail::sort_task<I>{rb, re, false};
      return t;
    }
    I const mid = rb + range_len/2;
    mergesort_task* const left = self(rb, mid);
    mergesort_task* const right = self(mid, re);
    mergesort_task* const t = &tasks[next_merge++];
    auto const [begin_buf, end_buf] = detail::parallel_buffer_slice(b, bbuf, ebuf, rb, range_len);
    t->emplace_merge(begin_buf, end_buf, left, right);
    left->set_merged();
    left->set_parent(t);
    right->set_merged();
    right->set_parent(t);
    return t;
  };
  build(b, last);
  assert(next_leaf == sort_task_count && next_merge == tasks.size());

  detail::run_task_tree(tasks, sort_task_count, b, bbuf, ebuf, less);
}

/// Range version.
template<std::ranges::random_access_range R,
         std::ranges::random_access_range Buf,
         typename Less = std::less<>>
  requires std::ranges::sized_range<R> && std::ranges::sized_range<Buf> &&
           merge_sortable<std::ranges::iterator_t<R>, std::ranges::iterator_t<Buf>, Less>
void merge_sort_parallel(R&& r, Buf&& buf, Less less = {},
                         std::ranges::range_difference_t<R> block_size = parallel_block_size) {
  auto const bbuf = std::ranges::begin(buf);
  rf::merge_sort_parallel(std::ranges::begin(r), std::ranges::end(r), bbuf, detail::buffer_end(bbuf, buf),
    std::move(less), block_size);
}

/// Parallel merge sort with a greedy task tree, kept for comparison with
/// merge_sort_parallel. [b, e) is cut into blocks of block_size elements (the last one may
/// be shorter), sorted concurrently with merge_sort_adaptive. Adjacent sorted ranges are then
/// paired greedily, pass after pass, in a tree of merges done with merge_adaptive.
/// Unless the number of blocks is a power of 2 and they are all full, the tree is
/// unbalanced: some merges (often the root one) have a left range longer than their buffer
/// slice (half of their range), and are done in place, whatever the size of the buffer.
///
/// If N is a power of 2 times B (B: block size), the tree is that of merge_sort_parallel,
/// and so are the counts. Otherwise:
/// #comparison, #move = O(N log N)
/// #swap = O(N log N): the in-place merges are on the right spine of the tree. Each one
///   merges a left range of 2^j blocks with all the blocks at its right, and the next one
///   on the spine is inside these, so their ranges at least halve: their total length is
///   at most 2N, and each costs O(n log n) swaps and comparisons (see merge_inplace).
/// The notes and preconditions of merge_sort_parallel apply.
template<std::random_access_iterator I,
         std::sized_sentinel_for<I> S,
         std::random_access_iterator J,
         typename Less = std::less<>>
  requires merge_sortable<I, J, Less>
void merge_sort_parallel_unbalanced(I b, S e, J bbuf, J ebuf, Less less = {},
                                    std::iter_difference_t<I> block_size = parallel_block_size) {
  assert(block_size > 0);
  using D = std::iter_difference_t<I>;
  I const last = std::ranges::next(b, e);
  D const len = last - b;
  if (len <= block_size || std::thread::hardware_concurrency() <= 1) {
    rf::merge_sort_adaptive(b, last, bbuf, ebuf, std::move(less));
    return;
  }
  auto const sort_task_count = static_cast<std::size_t>(len/block_size + (len%block_size == 0 ? 0 : 1));
  std::size_t const task_count = 2*sort_task_count - 1;
  using mergesort_task = detail::mergesort_task<I, J>;
  std::vector<mergesort_task> tasks(task_count);
  auto const task_at = [&tasks](std::size_t k) { return tasks.begin() + static_cast<std::ptrdiff_t>(k); };

  // sort tasks
  std::size_t i = 0;
  for (; i < sort_task_count; ++i) {
    auto const k = static_cast<D>(i);
    tasks[i] = detail::sort_task<I>{b + k*block_size, b + std::min((k+1)*block_size, len), false};
  }

  // merge tasks
  // Returns the index of the first task of (ibegin, iend) that is adjacent to tasks[ibegin]
  // and not merged (iend if there is none), whether it is at its right, and the length of
  // their union.
  auto find_mergeable = [&](std::size_t ibegin, std::size_t iend) -> std::tuple<std::size_t, bool, D> {
    bool left_right = true;
    D range_len = 0;
    auto it = std::find_if(task_at(ibegin+1), task_at(iend), [&](mergesort_task const& t) {
      if (t.merged()) return false;
      if (tasks[ibegin].end() == t.begin()) {
        left_right = true;
        range_len = t.end() - tasks[ibegin].begin();
        return true;
      } else if (t.end() == tasks[ibegin].begin()) {
        left_right = false;
        range_len = tasks[ibegin].end() - t.begin();
        return true;
      }
      return false;
    });
    return {static_cast<std::size_t>(it - tasks.begin()), left_right, range_len};
  };

  auto find_not_merge_idx = [&](std::size_t idx_begin, std::size_t idx_end) {
    return static_cast<std::size_t>(std::find_if_not(task_at(idx_begin), task_at(idx_end),
      [](mergesort_task const& t) {return t.merged();}) - tasks.begin());
  };

  std::size_t idx_begin = 0;
  std::size_t idx_end = i;
  while (i < task_count) {
    for (std::size_t k = idx_begin; k < idx_end; k = find_not_merge_idx(k+1, idx_end)) {
      auto const [idx, left_right, range_len] = find_mergeable(k, idx_end);
      if (idx == idx_end) continue;
      I const range_begin = left_right ? tasks[k].begin() : tasks[idx].begin();
      auto const [begin_buf, end_buf] = detail::parallel_buffer_slice(b, bbuf, ebuf, range_begin, range_len);
      assert(i < tasks.size());
      if (left_right) {
        tasks[i].emplace_merge(begin_buf, end_buf, &tasks[k], &tasks[idx]);
      } else {
        tasks[i].emplace_merge(begin_buf, end_buf, &tasks[idx], &tasks[k]);
      }
      tasks[k].set_merged();
      tasks[k].set_parent(&tasks[i]);
      tasks[idx].set_merged();
      tasks[idx].set_parent(&tasks[i]);
      ++i;
    }
    idx_begin = find_not_merge_idx(idx_begin, idx_end);
    idx_end = i;
  }

  detail::run_task_tree(tasks, sort_task_count, b, bbuf, ebuf, less);
}

/// Range version.
template<std::ranges::random_access_range R,
         std::ranges::random_access_range Buf,
         typename Less = std::less<>>
  requires std::ranges::sized_range<R> && std::ranges::sized_range<Buf> &&
           merge_sortable<std::ranges::iterator_t<R>, std::ranges::iterator_t<Buf>, Less>
void merge_sort_parallel_unbalanced(R&& r, Buf&& buf, Less less = {},
                                    std::ranges::range_difference_t<R> block_size = parallel_block_size) {
  auto const bbuf = std::ranges::begin(buf);
  rf::merge_sort_parallel_unbalanced(std::ranges::begin(r), std::ranges::end(r), bbuf, detail::buffer_end(bbuf, buf),
    std::move(less), block_size);
}

} // namespace rf