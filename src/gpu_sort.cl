// OpenCL C 1.2 kernels for rf::gpu::merge_sort (see gpu_sort.cpp).
// TILE, WG, ITEMS, VALUE_T (the element type) and VALUE_MAX (a value no element sorts after) are
// passed as -D build options by the host: one program per element type.

// One work-group (WG work-items) sorts one tile of TILE values in local memory (bitonic sort).
// The last tile is padded with VALUE_MAX, which sorts last and is not written back.
__kernel __attribute__((reqd_work_group_size(WG, 1, 1)))
void tile_sort(__global VALUE_T* data, uint n) {
  // Copy tile to local data, padding with VALUE_MAX.
  // Each work-item copies data at base+lid+0, base+lid+WG, base+lid+2*WG...
  __local VALUE_T s[TILE];
  uint const lid = get_local_id(0);
  uint const base = get_group_id(0) * TILE;
  for (uint k = lid; k < TILE; k += WG) {
    uint const g = base + k;
    s[k] = g < n ? data[g] : VALUE_MAX;
  }
  barrier(CLK_LOCAL_MEM_FENCE);

  for (uint size = 2; size <= TILE; size <<= 1) {
    for (uint stride = size / 2; stride > 0; stride >>= 1) {
      // TILE/2 comparators per step: comparator t compares i and i+stride
      for (uint t = lid; t < TILE / 2; t += WG) {
        uint const i = 2 * t - (t & (stride - 1));
        uint const j = i + stride;
        bool const ascending = (i & size) == 0;
        VALUE_T const x = s[i];
        VALUE_T const y = s[j];
        if ((x > y) == ascending) {
          s[i] = y;
          s[j] = x;
        }
      }
      barrier(CLK_LOCAL_MEM_FENCE);
    }
  }

  // Copy back to global data, ignoring the VALUE_MAX padding.
  for (uint k = lid; k < TILE; k += WG) {
    uint const g = base + k;
    if (g < n) data[g] = s[k];
  }
}

// One merge level: src holds sorted runs of width w; dst gets sorted runs of width 2w.
// Work-item gid writes the ITEMS outputs starting at gid*ITEMS. ITEMS divides 2w, so they all
// belong to the same pair of runs A = [lo, mid) and B = [mid, hi).
// Merge path: binary-search the split (i, j), i+j = diag, of A and B for its first output, then
// merge sequentially. Ties are taken from A first (stable).
__kernel __attribute__((reqd_work_group_size(WG, 1, 1)))
void merge_level(__global VALUE_T const* src, __global VALUE_T* dst, uint n, uint w) {
  uint const start = get_global_id(0) * ITEMS;
  if (start >= n) return;
  uint const lo = start - start % (2 * w);
  uint const mid = min(lo + w, n);
  uint const hi = min(lo + 2 * w, n);
  __global VALUE_T const* a = src + lo;
  __global VALUE_T const* b = src + mid;
  uint const len_a = mid - lo;
  uint const len_b = hi - mid;
  uint const diag = start - lo;
  uint i_lo = diag > len_b ? diag - len_b : 0;
  uint i_hi = min(diag, len_a);
  while (i_lo < i_hi) {
    uint const m = (i_lo + i_hi) / 2;
    if (a[m] <= b[diag - 1 - m]) i_lo = m + 1;
    else i_hi = m;
  }
  uint i = i_lo;
  uint j = diag - i_lo;
  uint const stop = min(start + ITEMS, hi);
  for (uint k = start; k < stop; ++k) {
    if (j >= len_b || (i < len_a && a[i] <= b[j])) dst[k] = a[i++];
    else dst[k] = b[j++];
  }
}

