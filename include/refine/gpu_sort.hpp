#pragma once
#include <chrono>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <memory>
#include <ranges>
#include <span>
#include <string>

// GPU sorts (OpenCL). Unlike the rest of refine, this is not header-only: link refine::gpu.

namespace rf::gpu {

/// Element types with a kernel build (instantiated in src/gpu_sort.cpp).
template<typename T>
concept value = std::same_as<T, std::int32_t> || std::same_as<T, std::uint32_t> || std::same_as<T, std::int64_t>
  || std::same_as<T, std::uint64_t> || std::same_as<T, float>;

/// What a merge_sort call did and where the time went. Empty (default) for inputs of 0 or 1 element.
struct merge_sort_stats {
  using ms = std::chrono::duration<double, std::milli>;
  std::string device;   // name of the OpenCL device used
  int levels = 0;       // merge-level kernel launches after the tile sort
  ms setup{};           // device, context, queue, program (built or loaded from the cache), kernels
  ms upload{};          // host to device copy
  ms sort{};            // tile sort + merge levels
  ms download{};        // device to host copy
  ms total{};
};

/// Sorts a in ascending order on the first OpenCL GPU (any OpenCL device if there is no GPU):
/// bitonic sort of 2048-value tiles in local memory, then one merge-path kernel launch per merge level.
/// Each element type is a separate OpenCL program, built on first use and cached on disk
/// ($XDG_CACHE_HOME/refine or ~/.cache/refine). float must not hold NaN.
/// Throws std::runtime_error on OpenCL errors (including no platform or no device).
///
/// Complexity, as total work over all work-items (N = a.size(), T = 2048 the tile size,
/// N' = T⌈N/T⌉ the size padded to whole tiles, L = ⌈lg(N/T)⌉ the number of merge levels,
/// w = T, 2T, ..., 2^(L-1) T the run width of each level):
/// #comparison (all cases, tile sort) = (lg T)(lg T + 1)/4 · N' = 33 N' (bitonic sort:
///   66 stages of T/2 compare-exchanges per tile, whatever the input)
/// #comparison (merge level of width w) <= N + ⌈N/8⌉⌈lg(w+1)⌉ (each work-item binary-searches
///   its merge-path split, then makes at most 8 comparisons for its 8 outputs)
/// #comparison (total) = 33N + O(N log² N) (the binary searches add up to ~(N/16) lg² N;
///   e.g. ~60N for N = 2^20)
/// #swap (tile sort) <= 33 N' (compare-exchanges that exchange; it depends on the input)
/// #move: 2N in the tile sort (global to local memory and back) + N per merge level
///   (from one buffer to the other) + 2N host-device transfers = (L+4)N, all cases
/// depth: 66 barrier-separated stages of 4 compare-exchanges per work-item, then L
///   kernel launches of at most ⌈lg(w+1)⌉ + 8 comparisons per work-item: O(log² N)
template<value T>
merge_sort_stats merge_sort(std::span<T> a);

/// [b, e) must be contiguous: vector/array iterators, pointers...
template<std::contiguous_iterator I, std::sized_sentinel_for<I> S>
  requires value<std::iter_value_t<I>> && std::indirectly_writable<I, std::iter_value_t<I>>
merge_sort_stats merge_sort(I b, S e) {
  return gpu::merge_sort(std::span<std::iter_value_t<I>>(std::to_address(b), static_cast<std::size_t>(e - b)));
}

template<std::ranges::contiguous_range R>
  requires std::ranges::sized_range<R> && value<std::ranges::range_value_t<R>>
           && std::indirectly_writable<std::ranges::iterator_t<R>, std::ranges::range_value_t<R>>
merge_sort_stats merge_sort(R&& r) {
  return gpu::merge_sort(std::span<std::ranges::range_value_t<R>>(std::ranges::data(r), std::ranges::size(r)));
}

} // namespace rf::gpu
