#!/usr/bin/env python3
"""Replay the numerical part of the proof for 1 ≤ q < 10^53."""

import argparse
import csv
import gzip
import hashlib
import os
import shutil
import subprocess as sp
from heapq import merge
from itertools import islice
from pathlib import Path
from tempfile import TemporaryDirectory

import charts

HERE = Path(__file__).resolve().parent
LIMIT = 19999999
COUNT = 1005611
FIRST = 160001
GROUP = 256
ROWS_HASH = "d5e161b5e47f9647b86948890da6114b759d775cf96d8ca2f524e31510372758"


def need(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def rows(path):
    with path.open() as f:
        for record in csv.reader(f):
            yield tuple(map(int, record))


def numbered(path):
    with path.open() as f:
        table = csv.reader(f)
        next(table)
        return [tuple(map(int, record)) for record in table]


def build(cc, folder, name, *flags):
    exe = folder / f"{name}.bin"
    sp.run([cc, "-O3", "-std=c11", *flags, str(HERE / f"{name}.c"), "-o", str(exe)], check=True)
    return exe


def check_prefix(cc, folder):
    print("Independently computing a(0) through a(160000)", flush=True)
    table = folder / "prefix.csv"
    with table.open("wb") as f:
        sp.run([str(build(cc, folder, "prefix", "-DDETAIL"))], stdout=f, check=True)
    digest = hashlib.sha256(table.read_bytes()).hexdigest()
    need(
        digest == "606b0ddbb48b4b01896b8f7f9a60d768c98842ecf4ccf2a750cc0fe67b21531f",
        "prefix digest",
    )
    with table.open() as f, gzip.open(HERE.parent / "orders.csv.gz", "rt") as g:
        prefix, direct = csv.reader(f), csv.reader(g)
        next(prefix)
        next(direct)
        need(next(prefix) == ["0", "0", "0"], "origin")
        eq = []
        prev = 0
        n = 0
        for n, (q, t, a) in enumerate(prefix, 1):
            if n < 20000:
                need(next(direct)[:3] == [q, t, a], ("initial sweep", q))
            need(int(q) == n and int(a) >= prev, ("increasing", q))
            if int(a) == prev:
                eq.append(n - 1)
            prev = int(a)
        need(
            next(direct, None) is None and (n, int(t), prev) == (160000, 7781474124, 2582481384),
            "prefix endpoint",
        )
        need(eq == [0, 1, 3, 4, 8, 12, 17, 23, 41, 59], "equalities")
    print(
        "Independent prefix agrees with the direct sweep through 19999. a(160000) = 2,582,481,384."
    )


def compute(cc, folder, workers, alternative):
    table = folder / ("audit-levels.csv" if alternative else "levels.csv")
    name = "audit_levels" if alternative else "levels"
    print(f"Evaluating {charts.XMAX:,} integer levels with {name}.c", flush=True)
    with table.open("w") as f:
        sp.run([str(build(cc, folder, name)), str(charts.XMAX)], check=True, stdout=f)
    if alternative:
        need(
            list(rows(table)) == [(4608000000, 590000, 1361484, 1313987886, 840, 3086, 3271838405)],
            "independent discrepancy bound",
        )
    else:
        need(numbered(table) == numbered(HERE / "levels.csv"), "first discrepancy table")
        charts.audit(table)
    name = "audit" if alternative else "cubic"
    print(f"Enumerating orders with {name}.c, using {workers} processes", flush=True)
    exe = build(cc, folder, name)
    tasks = []
    files = []
    try:
        for k in range(workers):
            args = [k, workers, FIRST, LIMIT]
            if alternative:
                args = [FIRST, LIMIT, k, workers]
            path = folder / f"{name}-{k}.csv"
            files.append(path)
            with path.open("w") as f:
                tasks.append(sp.Popen([str(exe), *map(str, args)], stdout=f))
        for p in tasks:
            need(p.wait() == 0, f"process {p.pid} failed")
    finally:
        for p in tasks:
            if p.poll() is None:
                p.terminate()
            p.wait()
    return files


def reconcile(files, others=None):
    """Compare every retained row and verify coverage and the stored groups."""

    def ordered(src):
        return merge(*(rows(p) for p in src))

    data = ordered(files)
    check = ordered(others) if others else None
    h = hashlib.sha256()
    previous = FIRST - 1
    n = 0
    worst = None
    for target in numbered(HERE / "cubic-orders.csv"):
        sample = list(islice(data, GROUP))
        need(sample, "missing order group")
        for record in sample:
            q, s, w, m = record
            if check is not None:
                other = next(check, None)
                need(record == other, ("two counts differ", record, other))
            need(previous < q <= LIMIT and 0 < w <= q and w**3 < 100000 * q * q, ("selection", q))
            need(3037 * q * q <= 10000 * s <= 3041 * q * q, ("summatory totient", q))
            need(500 * m > 99 * w, ("mass", q))
            h.update(f"{q},{s},{w},{m}\n".encode("ascii"))
            previous = q
            n += 1
        g = min((500 * m - 99 * w, q) for q, s, w, m in sample)
        worst = g if worst is None else min(worst, g)
        out = (
            sample[0][0],
            sample[-1][0],
            len(sample),
            sum(r[0] for r in sample),
            g[1],
            g[0],
            sum(r[3] for r in sample),
            sum(r[0] * r[3] for r in sample),
        )
        need(out == target, ("group", out, target))
    need(n == COUNT and next(data, None) is None, "case count")
    if check is not None:
        need(next(check, None) is None, "extra cases in audit")
    print(f"{n:,} orders. Minimum of 500B - 99w is {worst[0]:,} at {worst[1]:,}.")
    digest = h.hexdigest()
    print("Ordered records SHA-256", digest)
    need(digest == ROWS_HASH, "ordered record hash")


def quick():
    regions = charts.audit(HERE / "levels.csv")
    need(regions == numbered(HERE / "budget.csv"), "range checker")
    data = numbered(HERE / "cubic-orders.csv")
    prior = FIRST - 1
    for l, r, k, ids, worst, surplus, pairs, moment in data:
        need(prior < l <= worst <= r <= LIMIT and 1 <= k <= GROUP, "exception group")
        need(
            k * l <= ids <= k * r and surplus > 0 and l * pairs <= moment <= r * pairs,
            "group summary",
        )
        prior = r
    need(sum(t[2] for t in data) == COUNT, "exception count")
    worst = min(regions, key=lambda t: t[-1])
    print(
        f"{len(regions)} ranges through 10^53 - 1. Minimum normalized margin "
        f"is at least {worst[-1]}/10^9, starting at {worst[0]:,}."
    )
    print(f"Checked {len(data):,} stored groups covering {COUNT:,} exceptions.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--mode",
        choices=("quick", "full", "audit"),
        default="quick",
        help="full regenerates the data, audit also runs a second implementation",
    )
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument(
        "--cc", default=os.getenv("CC") or shutil.which("cc") or shutil.which("leanc")
    )
    args = parser.parse_args()
    quick()
    if args.mode == "quick":
        print("Using stored counts. Run with --mode full or --mode audit to regenerate.")
        return
    if not args.cc or not 1 <= args.workers <= 16:
        parser.error("Choose a C compiler and between 1 and 16 workers.")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        check_prefix(args.cc, folder)
        first = compute(args.cc, folder, args.workers, False)
        second = compute(args.cc, folder, args.workers, True) if args.mode == "audit" else None
        reconcile(first, second)


if __name__ == "__main__":
    main()
