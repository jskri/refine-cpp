#!/usr/bin/env bash
# Runs ci/check.sh in the image of docker/Dockerfile, as in CI.
#
# Usage: ci/docker.sh [--offline] <step>... | all      (steps: see ci/check.sh)
#
# Caches are mounted from the host, so that one online run makes later runs work
# offline (--offline):
#   Conan packages  $CONAN_CACHE (default ~/.conan2)
#   uv packages     $UV_CACHE    (default ~/.cache/refine-uv)
# --offline: no network in the container (docker run --network none), Conan uses
# only its cache (-nr) and uv too (UV_OFFLINE). The image must already exist then.
#
# Environment: IMAGE (default refine-ci; a registry reference such as the
# ghcr.io/.../ci:<hash> image of CI is pulled if missing), FUZZ_SECONDS, FORMAT_BASE, TLC_MODEL (see check.sh).
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
image=${IMAGE:-refine-ci}
conan_cache=${CONAN_CACHE:-$HOME/.conan2}
# uv_cache=${UV_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/refine-uv}
uv_cache=${UV_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/uv}

offline=()
if [[ ${1:-} == --offline ]]; then
  shift
  offline=(--network none -e CONAN_ARGS=-nr -e UV_OFFLINE=1)
fi

if ! docker image inspect "$image" > /dev/null 2>&1; then
  [[ ${#offline[@]} -eq 0 ]] || { echo "image $image not found (build it online first)"; exit 1; }
  # A registry reference (e.g. the GHCR image of CI) is pulled; if that fails (no
  # access, tag not pushed yet), or for a local name, the image is built here.
  if [[ $image == */* ]] && docker pull "$image"; then
    :
  else
    [[ $image != */* ]] || echo "could not pull $image: building it"
    docker build -t "$image" "$root/docker"
  fi
fi

mkdir -p "$conan_cache" "$uv_cache"
tty=()
[[ -t 1 ]] && tty=(-t)

# SYS_PTRACE: LeakSanitizer. HOME=/tmp: the container user has no home with the
# host uid. Pass-through of the variables check.sh reads (if set).
exec docker run --rm "${tty[@]}" --cap-add=SYS_PTRACE \
  --user "$(id -u):$(id -g)" -e HOME=/tmp \
  -e CONAN_HOME=/conan -v "$conan_cache:/conan" \
  -e UV_CACHE_DIR=/uv -e UV_PYTHON_DOWNLOADS=never -v "$uv_cache:/uv" \
  -e GITHUB_ACTIONS -e FUZZ_SECONDS -e FORMAT_BASE -e TLC_MODEL \
  "${offline[@]}" \
  -v "$root:/workspace" -w /workspace \
  "$image" ci/check.sh "$@"
