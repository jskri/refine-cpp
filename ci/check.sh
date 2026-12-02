#!/usr/bin/env bash
# Runs the CI checks. Runs in the image of docker/Dockerfile: through ci/docker.sh
# locally (also offline), and the same way in .github/workflows/ci.yml.
#
# Usage: ci/check.sh <step>... | all
# Steps, in the order of `all`:
#   format   clang-format on the lines changed since $FORMAT_BASE (default: HEAD, i.e.
#            uncommitted changes); the hand-aligned existing code is not reformatted
#   rocq     Rocq proofs of the sorts (models/sorts)
#   tlapm    TLAPS proofs of sl::list (models/sllist/proofs.tla)
#   tlc      TLC model checking of sl::list: models/sllist/ci.cfg (small bounds), or
#            $TLC_MODEL.cfg (TLC_MODEL=mc: the full model, much longer)
#   debug    Debug build (ASan + UBSan, fuzzer) and tests
#   fuzz     sllist_fuzz for $FUZZ_SECONDS seconds (default 60); needs debug
#   release  Release build and tests
#   lab      sort_lab checks (.github/scripts/check_sort_lab.py); needs release
#   bench    sort_bench smoke runs (timing and --count-ops) into out/; needs release
#   plot     plots of the bench results (out/*.html, out/*.svg); needs bench
#   package  conan create + test_package (consumer of refine::refine and refine::gpu)
#
# Environment:
#   OUT          where build/ goes (default: the repository root)
#   CONAN_ARGS   extra `conan install`/`conan create` arguments (ci/docker.sh --offline: -nr)
#   FORMAT_BASE  commit to diff against for `format`
#   FUZZ_SECONDS duration of `fuzz`
#   TLC_MODEL    model of `tlc` in models/sllist (default: ci)
#   TLA2TOOLS    path of tla2tools.jar (default: /opt/tla/tla2tools.jar)
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
out=${OUT:-$root}
debug=$out/build/Debug
release=$out/build/Release
results=$root/out
jobs=$(nproc)

# The checkout may belong to another uid than the container user.
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'

step_format() {
  local base=${FORMAT_BASE:-HEAD}
  git rev-parse --verify -q "$base^{commit}" > /dev/null || base=HEAD
  echo "clang-format on the lines changed since $base"
  local diff
  diff=$(git clang-format-18 --binary clang-format-18 --diff --extensions hpp,cpp,cl,in "$base" -- \
    include src tests tools test_package || true)
  if grep -q '^diff ' <<< "$diff"; then
    echo "$diff"
    echo "Formatting differs from .clang-format: apply it with"
    echo "  git clang-format-18 $base"
    return 1
  fi
}

step_rocq() {
  rocq --version
  (cd models/sorts && dune build --display=short)
}

step_tlapm() {
  tlapm --version
  # --cleanfp: re-check every obligation (no result reused from .tlacache/).
  (cd models/sllist && tlapm --cleanfp -I /usr/local/lib/tlapm/stdlib proofs.tla)
}

step_tlc() {
  local jar=${TLA2TOOLS:-/opt/tla/tla2tools.jar} model=${TLC_MODEL:-ci}
  local states
  states=$(mktemp -d)
  # -metadir: the states/ directory stays out of the checkout.
  (cd models/sllist && java -XX:+UseParallelGC -jar "$jar" -workers auto -cleanup \
    -metadir "$states" -config "$model.cfg" "$model.tla")
  rm -rf "$states"
}

step_debug() {
  OUT=$out .github/scripts/cpp.sh Debug -DREFINE_FUZZ=ON
  LSAN_OPTIONS=suppressions=$root/.github/lsan.supp \
    ctest --test-dir "$debug" --output-on-failure -j "$jobs"
}

step_fuzz() {
  local bin=$debug/tests/sllist_fuzz seconds=${FUZZ_SECONDS:-60}
  # Crash inputs land in out/fuzz/ (a CI artifact); removed if the run passes.
  local dir=$results/fuzz
  rm -rf "$dir" && mkdir -p "$dir"
  if grep -qa LLVMFuzzerRunDriver "$bin"; then
    (cd "$dir" && "$bin" -max_total_time="$seconds" -seed=1 -print_final_stats=1)
  else
    # Standalone random driver (no libFuzzer): a run count instead of a duration.
    (cd "$dir" && "$bin" --seed 1 --runs $((seconds * 2000)))
  fi
  rm -rf "$dir"
}

step_release() {
  OUT=$out .github/scripts/cpp.sh Release
  ctest --test-dir "$release" --output-on-failure -j "$jobs"
}

step_lab() {
  python3 .github/scripts/check_sort_lab.py "$release/tools/sort_lab/sort_lab" data
}

step_bench() {
  mkdir -p "$results"
  local bench=$release/tools/sort_bench/sort_bench
  # A smoke run (shared runners are noisy): sizes up to 65536.
  "$bench" '--benchmark_filter=/[0-9]{3,5}(/real_time)?$' --benchmark_min_time=0.05s \
    --benchmark_out="$results/bm_ci.json" --benchmark_out_format=json
  "$bench" --count-ops --out="$results/cnt_ci.json"
}

step_plot() {
  (cd tools/sort_bench &&
    uv run plot.py "$results/bm_ci.json" "$results/bm_ci.html" &&
    uv run plot.py "$results/bm_ci.json" "$results/bm_ci.svg" &&
    uv run plot.py "$results/cnt_ci.json" "$results/cnt_ci.html" &&
    uv run plot.py "$results/cnt_ci.json" "$results/cnt_ci.svg")
  local f
  for f in bm_ci.html bm_ci.svg cnt_ci.html cnt_ci.svg; do
    [[ -s $results/$f ]] || { echo "missing or empty: out/$f"; return 1; }
  done
  ls -l "$results"
}

step_package() {
  # user_presets empty: don't rewrite the tracked test_package/CMakeUserPresets.json.
  # shellcheck disable=SC2086
  conan create . -pr:a .github/conan/profiles/release_clang --build=missing \
    -c tools.cmake.cmaketoolchain:user_presets= ${CONAN_ARGS:-}
}

all=(format rocq tlapm tlc debug fuzz release lab bench plot package)
steps=("$@")
[[ ${#steps[@]} -eq 0 ]] && { sed -n '2,/^set -e/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 2; }
[[ ${steps[*]} == all ]] && steps=("${all[@]}")

for s in "${steps[@]}"; do
  declare -F "step_$s" > /dev/null || { echo "unknown step: $s (steps: ${all[*]})"; exit 2; }
done

group() { if [[ -n ${GITHUB_ACTIONS:-} ]]; then echo "::group::$1"; else echo "===== $1 ====="; fi; }
endgroup() { if [[ -n ${GITHUB_ACTIONS:-} ]]; then echo "::endgroup::"; fi; }

# Steps are not called in an `if` (that would disable set -e inside them): a failure
# exits the script, and the trap names the step.
current=""
trap 'status=$?; if [[ $status -ne 0 && -n $current ]]; then endgroup; echo "FAILED: $current"; fi' EXIT
for s in "${steps[@]}"; do
  group "$s"
  current=$s start=$SECONDS
  "step_$s"
  current=""
  endgroup
  echo "ok: $s ($((SECONDS - start))s)"
done
