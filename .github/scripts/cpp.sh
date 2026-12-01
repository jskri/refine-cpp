#!/usr/bin/env bash
# Builds the project with Conan + CMake.
# Usage: cpp.sh <Debug|Release> [extra cmake args...]
# The Conan profile is .github/conan/profiles/{debug,release}_clang.
# OUT (default: .) is where the build tree goes: $OUT/build/<Type>.
set -euo pipefail
type=$1; shift
lower=$(echo "$type" | tr '[:upper:]' '[:lower:]')
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/../.." && pwd)
out=${OUT:-$src}

conan install "$src" --build=missing -of "$out" -pr:a "$here/../conan/profiles/${lower}_clang"
gen=$(dirname "$(find "$out" -path "*${type}/generators/conan_toolchain.cmake" -print -quit)")
bdir=$(dirname "$gen")
cmake -S "$src" -B "$bdir" -DCMAKE_TOOLCHAIN_FILE="$gen/conan_toolchain.cmake" -DCMAKE_BUILD_TYPE="$type" "$@"
cmake --build "$bdir" -j "$(nproc)"
echo "build dir: $bdir"
