# Refine, C++23 data structures and algorithms

Refine is an ongoing C++23 library of generic data structures and algorithms with formal models and proofs: the singly-linked list is specified in TLA+ and the sequential sorts in Rocq. It also comes with complexity analyses, benchmarks, study tools and visualizations. One algorithm, a merge sort, is GPU-accelerated with OpenCL. The design is inspired by *Elements of Programming* (Stepanov & McJones, 2009), with its emphasis on algorithms and coordinate structures (a generalization of iterators). The library is header-only except for the GPU sort, so CMake provides two targets: `refine::refine` (header-only) and `refine::gpu` (compiled, links OpenCL).

Currently the library contains a singly-linked list and various sort algorithms (selection sort, insertion sorts, shell sorts, merge sorts).


## Examples

- Reversing a sub-range of a singly-linked list in place:

```cpp
#include <refine/sllist.hpp>

rf::sl::list l{0, 1, 2, 3, 4};
rf::sl::linker link;
auto i = std::next(l.begin(), 1); // i points to 1
auto j = std::next(i, 3); // j points to 4
auto new_head = rf::reverse(i, j, link); // new_head points to 3
link(l.begin(), new_head); // l = {0, 3, 2, 1, 4}
```

- Sorting integers with shell sort:

```cpp
#include <refine/shell_sort.hpp>

std::vector<int> numbers;
// fill numbers...
rf::shell_sort_move(numbers);
```

- Sorting the first 5 strings of a list in descending lexical order with insertion sort (the list must hold at least 5 strings):

```cpp
#include <refine/insertion_sort.hpp>

std::list<std::string> strings;
// fill strings...
rf::insertion_sort_move(std::counted_iterator{strings.begin(), 5}, std::default_sentinel, std::greater<>{});
```

- Sorting a user-defined type with a custom comparator, in parallel on all hardware threads:

```cpp
#include <refine/merge_sort.hpp>

std::array<my_type, N> elements;
// fill elements...
std::vector<my_type> buffer(elements.size() / 2); // N/2 elements: no in-place merge
std::ptrdiff_t const parallel_block_size = 4096;
rf::merge_sort_parallel(elements, buffer, [](my_type const& a, my_type const& b) {return a.key < b.key;}, parallel_block_size);
```

- Sorting floats on the GPU (link `refine::gpu`):

```cpp
#include <refine/gpu_sort.hpp>

std::vector<float> floats;
// fill floats (no NaN)...
rf::gpu::merge_sort(floats);
```

- Counting the operations of a selection sort:

```cpp
#include <refine/selection_sort.hpp>

std::vector<int> numbers;
// fill numbers...
int less_count = 0, swap_count = 0;
auto counted_less = [&](auto it0, auto it1) { ++less_count; return *it0 < *it1; };
auto counted_swap = [&](auto it0, auto it1) { ++swap_count; std::ranges::iter_swap(it0, it1); };
rf::selection_sort_indirect(numbers, counted_less, counted_swap);
// use less_count, swap_count...
```


## Specifications

Specifications are given through models written in [TLA+](https://github.com/tlaplus) and [Rocq](https://rocq-prover.org/). Invariants and correctness properties are stated and machine-checked. Downstream, C++ implementations are informally proved (LLM-generated) to refine the specifications.

- `models/sllist/`: TLA+ specification of the singly-linked list (`main.tla`), TLAPS proofs (`proofs.tla`) and TLC model checking (`mc.tla`). The C++ code is linked to the spec through `spec:` comments in `sllist.hpp`, and the tests replay TLC traces. See `models/sllist/README.md`.

- `models/sorts/`: Rocq specifications of selection, insertion, shell and merge sort, with proofs of correctness (sorted permutation). See `models/sorts/README.md`.

- `proofs/`: informal refinement arguments that the C++ sorts implement the Rocq models.

The parallel and GPU sorts are not modeled yet.


## Contents

In the following, the `rf::` namespace and `refine/` include prefix are omitted.

Most sorts come in four versions: iterator/sentinel and range, each with an extra *indirect* version. The indirect version gets its operations (comparison, swap, move...) as functions of iterators, which allows counting operations or generating traces. The exceptions are `merge_sort_parallel`, `merge_sort_parallel_unbalanced` and `gpu::merge_sort`, which have no indirect version.

### Data structures

- `sllist.hpp`: A singly-linked list that exposes its node type to enable simple and efficient allocators. The provided operations are faithful to the data structure, so for instance there is no "before-begin" position. External mutating algorithms, e.g. in-place `reverse`, are provided through helper machines such as `sl::linker`, which relinks two nodes. Specified in `models/sllist/main.tla`.

### Sorts

- `selection_sort.hpp`: In place, non-stable sort requiring only forward iterators, with a linear number of swaps. Good when writes dominate the cost.

  + `selection_sort`, `selection_sort_indirect`

- `insertion_sort.hpp`: In place, stable sorts requiring bidirectional iterators, with a quadratic number of swaps in the average and worst cases. Good when the input is small or nearly sorted (linear complexity), or to keep a growing sequence sorted. Swap and move versions are provided; the move version reduces data movement.

  + `insertion_sort_swap`, `insertion_sort_swap_indirect`
  + `insertion_sort_move`, `insertion_sort_move_indirect`

- `shell_sort.hpp`: In place, non-stable sorts requiring random access iterators (Knuth gaps 1, 4, 13, 40...). Good for medium-sized inputs of arbitrary order. Like insertion sort, it comes with swap and move versions.

  + `shell_sort_swap`, `shell_sort_swap_indirect`
  + `shell_sort_move`, `shell_sort_move_indirect`

- `merge_sort.hpp`: Stable sorts requiring random access iterators and a caller-provided buffer (a range, or a `[bbuf, ebuf)` iterator pair). If the buffer is too small for a merge, that merge is done in place (slower, but still correct). The variants differ in their merge:

  + `merge_sort`, `merge_sort_indirect`: classic top-down merge sort; use a buffer of N elements.
  + `merge_sort_left_buffer`, `merge_sort_left_buffer_indirect`: only the left run is moved to the buffer; use a buffer of N/2 elements.
  + `merge_sort_hybrid`, `merge_sort_hybrid_indirect`: as left buffer, but merges by insertion below `small_merge_size` (32) elements.
  + `merge_sort_adaptive`, `merge_sort_adaptive_indirect`: as hybrid, but runs already in order are not merged (N-1 comparisons on sorted input).
  + `merge_sort_stack`, `merge_sort_stack_indirect`: same merges, in the same order, as `merge_sort`, with an explicit stack instead of recursion.
  + `merge_sort_parallel`: blocks of `block_size` elements (default 2¹⁴) are sorted concurrently with `merge_sort_adaptive` on up to `std::thread::hardware_concurrency()` threads, then merged along a balanced tree. With a buffer of N/2 elements, there is no in-place merge.
  + `merge_sort_parallel_unbalanced`: as parallel, with a greedy (generally unbalanced) merge tree; kept for comparison.

- `gpu_sort.hpp` (target `refine::gpu`): Merge sort on the first OpenCL GPU (or any OpenCL device if there is no GPU). It sorts contiguous ranges (span, iterator pair or range) of `int32_t`, `uint32_t`, `int64_t`, `uint64_t` or `float` (no NaN) in ascending order. It runs a bitonic sort of 2048-value tiles in local memory, then one merge-path kernel launch per merge level. Each element type's OpenCL program is built on first use and cached on disk (`$XDG_CACHE_HOME/refine` or `~/.cache/refine`). It returns timing statistics (`gpu::merge_sort_stats`) and throws `std::runtime_error` on OpenCL errors.

  + `gpu::merge_sort`

### Utilities

- `algorithm.hpp`: algorithms on coordinate structures, e.g. `reverse` (with a linker) and `advance_before`.
- `functional.hpp`: default operations of the indirect sorts (`iter_less`, `iter_swap`, `iter_move`, `iter_save`, `valiter_load`) and `make_iter_less`.
- `concept.hpp`: concepts such as `forward_linker` and `lvalue_invocable`.
- `utility.hpp`: miscellaneous helpers (`overloads`).


## Sort complexity

In the following, N is the input size and lg is log₂. "-" means that the sort does not use the operation. The values come from the documentation in the headers, where they are derived; "≈" denotes values measured on random permutations with `sort_bench --count-ops`.

| Sort | #comparisons (best, average, worst) | #swaps (best, average, worst) | #moves (best, average, worst) |
|---|---|---|---|
| `selection_sort` | N²/2, N²/2, N²/2 | N, N, N | - |
| `insertion_sort_swap` | N-1, N²/4, N²/2 | 0, N²/4, N²/2 | - |
| `insertion_sort_move` | N-1, N²/4, N²/2 | - | 0, N²/4, N²/2 |
| `shell_sort_swap` | ~N log₃N, ≈2N^1.25, Θ(N^1.5) | 0, ≈1.6–1.7N^1.25, Θ(N^1.5) | - |
| `shell_sort_move` | ~N log₃N, ≈2N^1.25, Θ(N^1.5) | - | 0, ≈2.3–2.8N^1.25, Θ(N^1.5) |
| `merge_sort` | (N/2)lg N, N lg N - αN, N lg N - N + 1 | - | N lg N, 2N lg N - 1.5αN, 2N lg N - N + 1 |
| `merge_sort_left_buffer` | (N/2)lg N, N lg N - αN, N lg N - N + 1 | - | N lg N, 1.5N lg N - αN/2, 1.5N lg N |
| `merge_sort_hybrid` | (N/2)lg N, N lg N + 1.16N, N lg N + 4.5N + 1 | - | N(lg N - 4), 1.5N lg N + 0.55N, 1.5N lg N + 5.5N |
| `merge_sort_adaptive` | N-1, N lg N + 1.82N, N lg N + 5.5N | - | 0, ≈1.5N lg N + 0.55N, 1.5N lg N + 5.5N |
| `merge_sort_stack` | same as `merge_sort` | - | same as `merge_sort` |
| `merge_sort_parallel` | same as `merge_sort_adaptive` | - | same as `merge_sort_adaptive` |
| `merge_sort_parallel_unbalanced` | O(N log N) | O(N log N) | O(N log N) |
| `gpu::merge_sort` | 33N + O(N log² N) (all cases) | ≤ 33N | (L+4)N (all cases) |

Notes:

- The exact counts of the merge sorts are for N a power of 2 (and N ≥ 32 for `merge_sort_hybrid` and `merge_sort_adaptive`), with α = Σ_{j<lg N} 1/(2^j+1) ≈ 1.2645 (the constants 1.16, 0.55 and 1.82 are rounded from exact expressions in α, see `merge_sort.hpp`). They assume a buffer large enough to avoid in-place merges (N for `merge_sort`/`merge_sort_stack`, N/2 for the others): only in-place merges swap. For any N, the worst case of `merge_sort` is N⌈lg N⌉ - 2^⌈lg N⌉ + 1 comparisons.
- `merge_sort_hybrid` makes more comparisons and moves than `merge_sort_left_buffer`: merging small runs by insertion can only pay off through cheaper operations, not fewer ones.
- `merge_sort_parallel` counts the work summed over the threads. Its critical path is about 2N comparisons (the merges from one block up to the root), so its speedup is at most about (lg N)/2.
- `merge_sort_parallel_unbalanced` is the same as `merge_sort_parallel` when N is a power of 2 times the block size. Otherwise, some merges are done in place.
- `gpu::merge_sort` counts the total work over all work-items, with N padded to whole 2048-element tiles in the tile sort, and L = ⌈lg(N/2048)⌉ merge levels. The bitonic tile sort makes 33N comparisons for every input (its swaps depend on the input), and the binary searches of the merge levels add ~(N/16)lg²N comparisons (about 60N in total for N = 2²⁰). Its depth is O(log² N).
- The comparisons of `selection_sort` are exactly N(N-1)/2, and its N swaps include self-swaps.


## Consuming the library with CMake

- For everything except `rf::gpu::*`:

```cmake
find_package(refine 0.1 REQUIRED)
target_link_libraries(myexec PRIVATE refine::refine)  # header-only
```

- For `rf::gpu::*` (requires OpenCL):

```cmake
find_package(refine 0.1 REQUIRED)
target_link_libraries(myexec PRIVATE refine::gpu)  # also links librefine_gpu and OpenCL
```


## Building the library (Conan / CMake)

Building is only required for `rf::gpu::*`, the tools (benchmarks and sort lab) and the tests.

```bash
conan profile detect  # first time only: creates ~/.conan2/profiles/default (check compiler.cppstd=23 or gnu23)
conan install . --build=missing -s build_type=Release
cmake --preset conan-release
cmake --build build/Release
```

OpenCL is required by default (Conan option `with_opencl=True`). To build without the GPU sort, pass `-o "&:with_opencl=False"` to `conan install`. Without Conan, the CMake option `REFINE_WITH_OPENCL` (`AUTO` by default, `ON` or `OFF`) controls the `refine::gpu` target.

For a Debug build (e.g. for the tests), use `-s build_type=Debug`, `cmake --preset conan-debug` and `build/Debug`.

Installing (tests, benchmarks and tools are skipped here):

```bash
cmake -B build/install -S . -DBUILD_TESTING=OFF -DREFINE_BUILD_BENCHMARKS=OFF -DREFINE_BUILD_TOOLS=OFF
cmake --build build/install
cmake --install build/install  # optionally: --prefix <path>
```


## Tests

```bash
ctest --test-dir build/Release --output-on-failure  # or build/Debug
```

Besides unit tests (Catch2), `sl::list` is tested against its TLA+ specification in three ways: property tests (RapidCheck), oracle tests (an executable spec and `std::forward_list`), and replay of TLC traces. An `sl::list` fuzzer, built with sanitizers, is enabled with `-DREFINE_FUZZ=ON`. It uses libFuzzer if the compiler supports it, and a standalone random driver otherwise.

## Continuous integration

Every CI check is a step of `ci/check.sh`, run in the image of `docker/Dockerfile` (which has all the tools: Clang 18, Conan, CMake, Rocq, TLAPM, TLC, uv). `ci/docker.sh` builds the image if needed and runs the steps in it, exactly as `.github/workflows/ci.yml` does:

```bash
ci/docker.sh all                  # every step
ci/docker.sh release lab          # some steps (ci/check.sh without arguments lists them)
ci/docker.sh --offline all        # no network
```

In CI, the image is stored on GHCR as `ghcr.io/<owner>/<repo>/ci:<hash of docker/>`: the `image` job builds and pushes it only when that tag does not exist yet (first run, or `docker/` changed), and the other jobs pull it. Locally, `IMAGE=ghcr.io/<owner>/<repo>/ci:<hash> ci/docker.sh ...` pulls it instead of building `refine-ci`.

The steps: `format` (clang-format on the changed lines only), `rocq`, `tlapm`, `tlc` (`models/sllist/ci.cfg`, small bounds; `TLC_MODEL=mc` for the full model), `debug` (ASan + UBSan) and its tests, `fuzz`, `release` and its tests, `lab` (sort_lab), `bench` (a sort_bench smoke run), `plot` (into `out/`), `package` (`conan create` and `test_package/`).

Offline runs use the Conan packages and the Python packages cached by a previous online run: `~/.conan2` and `~/.cache/refine-uv` are mounted into the container (`CONAN_CACHE`, `UV_CACHE` to change them). The image must have been built online too.


## Sort benchmarks

Sorts can be benchmarked with the `sort_bench` tool, based on [Google Benchmark](https://github.com/google/benchmark). Various parameters can be controlled, notably:

- input order (`--input=`): `random` (default), `sorted`, `reversed`, `disorder:P` (sorted, then P% of the positions shuffled), `sorted-tail:P` (sorted, except the last P% which stay random), `organ-pipe` (first half ascending, second half descending), `few-unique:K` (random values in [0, K))

- seed of the input generator (`--seed=`, default 42)

- value type (`--value-type=`): `int` (default), `string`, `big-pod`

- output file format: JSON or CSV (through Google Benchmark's `--benchmark_out` and `--benchmark_out_format`)

- counting operations (`--count-ops`): an exclusive mode that counts operations (comparisons, swaps, moves) instead of measuring time. It runs on `int` values and skips the parallel and GPU sorts. `--sorts=<regex>` selects the sorts, and `--out=<file.json>` writes JSON.

Pass `--help` for a complete list.

Results can be visualized with `tools/sort_bench/plot.py` (see below).

### Examples

- Benchmarking all sorts with the default settings (console output):

```bash
./build/Release/tools/sort_bench/sort_bench
```

- Benchmarking shell sorts and merge sorts only, on random input with a specific seed (console output):

```bash
./build/Release/tools/sort_bench/sort_bench --benchmark_filter='(shell|merge)' --seed=872
```

- Benchmarking all sorts on sorted input, in milliseconds, with a JSON output file:

```bash
./build/Release/tools/sort_bench/sort_bench --benchmark_out=bm_all_sorted.json --benchmark_out_format=json --benchmark_time_unit=ms --input=sorted
```

- Counting the operations of insertion sort (move variant) on an organ-pipe input, with output to a JSON file:

```bash
./build/Release/tools/sort_bench/sort_bench --count-ops --sorts=insertion_move --input=organ-pipe --out=cnt_insertion_move_organ_pipe.json
```

### Output plots

JSON benchmark outputs can be visualized either as a static SVG or as an interactive HTML page (zoom, hover values). The plot script is written in Python, and its dependencies are handled with [uv](https://docs.astral.sh/uv/). The output extension selects the format. Commands are run from `tools/sort_bench/`.

- Plotting the execution times in an SVG file:

```bash
uv run ./plot.py bm_all_random.json bm_all_random.svg
```

- Plotting the execution times in an interactive HTML page:

```bash
uv run ./plot.py bm_all_random.json bm_all_random.html
```

- Plotting the operation counts (produced by `sort_bench --count-ops --out=...`) in an interactive HTML page, where the metric is chosen in the page:

```bash
uv run ./plot.py cnt_all_random.json cnt_all_random.html
```

- Plotting one metric of the operation counts (`cmp` by default, `swap`, `move` or `moves_eq`) in an SVG file:

```bash
uv run ./plot.py cnt_all_random.json cnt_all_random.svg --metric=swap
```


## Sort lab

Sorts can be studied with the `sort_lab` tool. It can:

- run a sort on a custom input and print the output, execution time and operation counts

- print the doubling ratios of a sort (how the execution time evolves when the input size is doubled)

- create the execution trace of a sort for later visualization (see [Visualizations](#visualizations))

- generate a file of random numbers, for further use as an input

Run it without arguments to see the usage.

### Examples

- Running shell sort (move variant) on a custom input and printing the output, execution time and operation counts:

```bash
./build/Release/tools/sort_lab/sort_lab --shell-move data/numbers_100.txt
```

- Printing the doubling ratios of merge sort:

```bash
./build/Release/tools/sort_lab/sort_lab --merge --doubling data/numbers_1000.txt
```

- Creating the JSON execution trace of merge sort (adaptive variant), without printing the sorted output (`--silent`; the time and counts are still printed):

```bash
./build/Release/tools/sort_lab/sort_lab --merge-adaptive --silent --trace merge-adaptive-trace.json data/numbers_1000.txt
```

- Generating a file of 10000 random numbers, each in [0, 1000), with a specific seed:

```bash
./build/Release/tools/sort_lab/sort_lab --gen 10000 1000 344 random_numbers_10000.txt
```


## Visualizations

Traces produced by `sort_lab --trace <file>` can be visualized with `visualizations/visualization.html`. It is a standalone page (no dependency) that replays a sort trace step by step: elements are drawn as bars, and each comparison, swap or move is a step. Merge sort traces also show the buffer. Open the page in a browser and load a trace (some examples are in `traces/`).


## Dependencies

- Library: a C++23 compiler (developed with Clang 18 and libc++) and CMake ≥ 3.23.
- GPU sort (optional): OpenCL (headers and ICD loader).
- Tests and tools (through Conan 2): Catch2 3.7.1, RapidCheck, Google Benchmark 1.10.0.
- Plots: Python ≥ 3.11 and uv (matplotlib, plotly are installed by uv).
- Models: TLA+ tools (TLC) and TLAPM for `models/sllist`; Rocq and dune for `models/sorts`.
- CI (`ci/`): Docker; everything else is in the image of `docker/Dockerfile`.


## License

MIT, see [LICENSE](LICENSE).
