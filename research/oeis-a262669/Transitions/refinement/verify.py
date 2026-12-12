#!/usr/bin/env python3
"""Verify the two strip estimates for the reduction of A262669.R2.H1.
The quick check uses the stored sieve and range tables. Full and audit
regenerate the numerical data with one and two implementations.
"""

import argparse
import csv
import hashlib
import os
import shutil
import subprocess as sp
from heapq import merge
from pathlib import Path
from tempfile import TemporaryDirectory

import estimate

need = estimate.need
HERE = Path(__file__).resolve().parent
LIMIT = 3999999
DIGEST = "219d8ae54f238838a6ca66bd7333f34cba1991ab3057d755981b7fdc00ff3d77"


def build(cc, tmp, src, *flags):
    out = tmp / (src.stem + ".bin")
    sp.run([cc, "-std=c11", "-O3", *flags, str(src), "-o", str(out)], check=True)
    return out


def compute(cc, tmp, workers, alt):
    name = "audit_levels" if alt else "levels"
    print(f"Checking {estimate.XMAX:,} levels with {name}.c", flush=True)
    seq = tmp / (name + ".csv")
    exe = build(cc, tmp, HERE / (name + ".c"))
    with seq.open("w") as f:
        sp.run([str(exe)], stdout=f, check=True)
    need(estimate.load(seq) == estimate.load(HERE / "levels.csv"), "level maxima")
    name = "audit" if alt else "cubic"
    print(f"Counting odd rows in {name}.c with cubic threshold {estimate.CUBE:,}", flush=True)
    exe = build(cc, tmp, HERE.parent / (name + ".c"), f"-DCUBE_LIMIT={estimate.CUBE}")
    paths = []
    ps = []
    try:
        for i in range(workers):
            params = (160001, LIMIT, i, workers) if alt else (i, workers, 160001, LIMIT)
            dst = tmp / f"{name}-{i}.csv"
            paths.append(dst)
            with dst.open("w") as f:
                ps.append(sp.Popen([str(exe), *map(str, params)], stdout=f))
        for p in ps:
            need(p.wait() == 0, "order enumeration")
    finally:
        for p in ps:
            if p.poll() is None:
                p.terminate()
            p.wait()
    return paths


def records(path):
    with path.open() as f:
        for row in csv.reader(f):
            yield tuple(map(int, row))


def compare(first, second):
    def combined(files):
        return merge(*(records(f) for f in files))

    audit = combined(second) if second else None
    h = hashlib.sha256()
    previous = 160000
    total = orders = pairs = inspected = 0
    worst = None
    for row in combined(first):
        if audit is not None:
            need(row == next(audit, None), ("two implementations", row[0]))
        q, s, w, m = row
        need(
            previous < q <= LIMIT and 0 < w <= q and w**3 < estimate.CUBE * q * q, ("selection", q)
        )
        need(3037 * q * q <= 10000 * s <= 3041 * q * q, ("lower endpoint", q))
        surplus = 500 * m - 99 * w
        need(surplus > 0, ("missing pairs", q))
        if worst is None or surplus < worst[0]:
            worst = surplus, q, s, w, m
        h.update(f"{q},{s},{w},{m}\n".encode("ascii"))
        total += 1
        orders += q
        pairs += m
        inspected += (525 * q // 1000 + 1) // 2 - ((305 * q + 999) // 1000) // 2
        previous = q
    if audit is not None:
        need(next(audit, None) is None, "extra audit rows")
    need(
        (total, orders, pairs, previous) == (125687, 61906139838, 3888381760, 3063060),
        "order totals",
    )
    need(inspected == 6809679264, "odd rows")
    need(worst == (319100, 161700, 7947688576, 33600, 7291), "minimum")
    need(h.hexdigest() == DIGEST, "ordered records")
    print(f"{total:,} orders. Minimum surplus {worst[0]:,} at {worst[1]:,}.")
    print("Ordered records SHA-256", DIGEST)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("quick", "full", "audit"), default="quick")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument(
        "--cc", default=os.getenv("CC") or shutil.which("cc") or shutil.which("leanc")
    )
    args = parser.parse_args()
    data = estimate.evaluate(HERE / "levels.csv")
    with (HERE / "ranges.csv").open() as f:
        rows = csv.reader(f)
        next(rows)
        need(data == [tuple(map(int, row)) for row in rows], "range table")
    worst = min(data, key=lambda x: x[-1])
    print(
        f"{len(data)} ranges, {sum(x[4] for x in data):,} charts. "
        f"Least certified surplus {worst[-1]}/10^9 on [{worst[0]:,}, {worst[1]:,}].",
        flush=True,
    )
    if args.mode == "quick":
        print(
            "Using stored line bounds. Run with --mode full or --mode audit for the enumerations."
        )
        return
    if not args.cc or not 1 <= args.workers <= 16:
        parser.error("Choose a C compiler and 1 to 16 workers.")
    if args.mode == "audit":
        from audit_ranges import check_ranges

        check_ranges()
    with TemporaryDirectory() as work:
        tmp = Path(work)
        a = compute(args.cc, tmp, args.workers, False)
        b = compute(args.cc, tmp, args.workers, True) if args.mode == "audit" else None
        compare(a, b)


if __name__ == "__main__":
    main()
