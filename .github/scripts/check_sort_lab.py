#!/usr/bin/env python3
"""Checks the output of sort_lab: every sort, on the small data files.

Usage: check_sort_lab.py <sort_lab binary> <data dir>

For each sort and file: the printed array is the sorted input, and the operation counts are
printed (for selection sort: n(n-1)/2 comparisons). Also checks that --trace writes a valid
trace file and that --gen writes a file of the requested size.
"""

import json
import subprocess
import sys
import tempfile
from pathlib import Path

SORTS = [
    "selection", "insertion-swap", "insertion-move", "shell-swap", "shell-move",
    "merge", "merge-left-buffer", "merge-hybrid", "merge-adaptive", "merge-stack",
]
SIZES = [0, 1, 10, 100, 1000]

failures = []


def fail(msg):
    failures.append(msg)
    print(f"FAIL: {msg}")


def run(args):
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"{' '.join(map(str, args))} exited with {r.returncode}:\n{r.stderr}")
    return r.stdout


def read_numbers(path):
    """The file format: the count, then the numbers (whitespace separated)."""
    tokens = path.read_text().split()
    count, numbers = int(tokens[0]), [int(t) for t in tokens[1:]]
    assert len(numbers) == count, f"{path}: {len(numbers)} numbers, expected {count}"
    return numbers


def parse_output(out):
    """Returns (array, {name: count}) from sort_lab's output."""
    lines = out.splitlines()
    array = json.loads(lines[0])  # std::println("{}", vector) prints [a, b, ...]
    counts = {}
    for line in lines[1:]:
        if line.startswith("#"):
            name, value = line[1:].split("=")
            counts[name.strip()] = int(value)
    return array, counts


def check_sort(sort_lab, sort, path):
    numbers = read_numbers(path)
    n = len(numbers)
    where = f"--{sort} {path.name}"
    array, counts = parse_output(run([sort_lab, f"--{sort}", path]))
    if array != sorted(numbers):
        fail(f"{where}: output is not the sorted input")
    if "comparison" not in counts:
        fail(f"{where}: no #comparison line")
    if not ({"swap", "move"} & counts.keys()):
        fail(f"{where}: no #swap or #move line")
    if sort == "selection" and counts.get("comparison") != n * (n - 1) // 2:
        fail(f"{where}: {counts.get('comparison')} comparisons, expected n(n-1)/2 = {n * (n - 1) // 2}")
    return counts


def check_trace(sort_lab, sort, path, tmp):
    trace_path = tmp / f"{sort}.json"
    run([sort_lab, f"--{sort}", "--silent", "--trace", trace_path, path])
    trace = json.loads(trace_path.read_text())
    where = f"--{sort} --trace {path.name}"
    if trace.get("elements") != read_numbers(path):
        fail(f"{where}: 'elements' is not the input")
    if not isinstance(trace.get("buffer"), int):
        fail(f"{where}: no integer 'buffer'")
    ops = trace.get("trace")
    if not isinstance(ops, list) or not ops:
        fail(f"{where}: empty or missing 'trace'")
    elif any(op.get("op") not in ("cmp", "swp", "mov") for op in ops):
        fail(f"{where}: unknown operation in 'trace'")


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    sort_lab, data = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        for sort in SORTS:
            for size in SIZES:
                counts = check_sort(sort_lab, sort, data / f"numbers_{size}.txt")
            print(f"ok --{sort} (n={SIZES[-1]}: {counts})")
            check_trace(sort_lab, sort, data / "numbers_100.txt", tmp)

        gen = tmp / "gen.txt"
        run([sort_lab, "--gen", "1000", "1000", "42", gen])
        if len(read_numbers(gen)) != 1000:
            fail("--gen 1000: wrong number of numbers")
        check_sort(sort_lab, "merge", gen)
        print("ok --gen")

    if failures:
        sys.exit(f"{len(failures)} failure(s)")
    print("all checks passed")


if __name__ == "__main__":
    main()
