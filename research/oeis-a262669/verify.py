#!/usr/bin/env python3
"""Regenerate the two C computations and compare them with the Lean input data."""
import argparse
import csv
from fractions import Fraction
import hashlib
from io import StringIO
import itertools
import json
from math import gcd, isqrt
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.request import Request, urlopen

HERE = Path(__file__).resolve().parent
LIMIT = 19999


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def run_c(name, compiler, work):
    target = work / name
    subprocess.run([compiler, "-O3", "-std=c11", str(HERE / (name+".c")),
                    "-o", str(target)], check=True)
    data = subprocess.check_output([target])
    rows = [tuple(map(int, row)) for row in list(csv.reader(StringIO(data.decode())))[1:]]
    return data, rows


def check_tables(lean):
    # Recover the two arrays embedded in the Lean source in little-endian order.
    def literal(name):
        return int(re.search(rf"def {name} : Nat := (0x[0-9a-f]+)", lean)[1], 16)

    prefixes = literal("tableM").to_bytes(LIMIT+2, "little")
    require(prefixes[0] == 128, "unexpected shift")
    diffs = [0] + [b-a for a, b in itertools.pairwise(prefixes)]
    divsum = [0] * len(diffs)
    for d, val in enumerate(diffs[1:], 1):
        for j in range(d, len(divsum), d):
            divsum[j] += val
    require(divsum == [0, 1] + [0]*(len(divsum)-2), "divisor identity")
    roots = literal("rootTable")
    for h in range(1, 785):
        require((roots & (2**25-1)) == isqrt(2**48//h), f"root guess {h}")
        roots >>= 25
    require(not roots, "unexpected extra guesses")
    return diffs


def check_large(diffs, large):
    # Compute rigorous outward bounds using only rational numbers.
    from math import factorial
    f = Fraction
    D, B = 20000, 10**12
    require(len(diffs) == D+1 and max(map(abs, diffs)) == 1, "weight range")
    positive = [max(0,m) for m in diffs]
    negative = [max(0,-m) for m in diffs]
    p, v, s, t = (sum(w[d]*(B//d**r) for d in range(1, D+1))
                  for r in (1,2) for w in (positive,negative))
    count = sum(negative)
    match = re.search(r"theorem summary : Agg 0 20000 (\d+) (\d+) (\d+) (\d+) (\d+)", large)
    require(match and tuple(map(int,match.groups())) == (p,v,s,t,count), "large-order sums")
    err = f(D,B)
    lo, hi = f(s-t,B)-err, f(s-t,B)+err
    require(f(".60792") <= lo <= hi <= f(".607928"), "reciprocal square sum")
    require(max(f(p,B), f(v,B))+err <= f("3.54") and count <= 7000, "harmonic sums")
    require(f(v-t,B)+err <= f("3.08"), "negative part correction")
    u, x = f(".30412"), f("1.19034")
    require(u*sum(x**i/factorial(i) for i in range(12)) >= 1, "log estimate")
    require(1-u-u*x >= f(".33387") and 2*u*x <= f(".73"), "area constant")
    # After division by n^2, the n-dependent errors attain their maxima at D.
    require(f(".60792")-2*f("3.54")/D >= f(".607"), "square lower bound")
    require(f(".607928")+2*f("3.08")/D+f(1,D**2) <= 2*u, "square upper bound")
    loss = f(".73")*f("2.54")+f("1.05")*f("3.54")+f(14000,D)
    require(loss/D <= f(".000315"), "area discrepancy")
    slack = (3*f(".33387")-1)*f(".607") - 3*f(".000315") - f(1,D**2)
    require(slack > 0, "final slack")
    return {"D": D, "scale": B, "integer_sums": [p,v,s,t,count],
            "normalized_slack_lower_bound": str(slack),
            "large_lean_sha256": hashlib.sha256(large.encode()).hexdigest()}


def check_growth(orders):
    # This numerical prefix is evidence for the finite step. The proof of the
    # large-order step uses none of the computed counts.
    from math import prod
    f = Fraction
    counts = [0] + [row[2] for row in orders]
    deltas = [b-a for a, b in itertools.pairwise(counts)]
    require(min(deltas) >= 0, "negative step in the finite sample")
    flat = [i for i, d in enumerate(deltas) if d == 0]
    require(flat == [0,1,3,4,8,12,17,23,41,59], "unexpected equal steps")
    z = f("1.84")
    require(z**200 < 10**53 and z**31 >= 12 and z**107 >= 20000, "root scale")
    require(z**25 >= 4000000 and z**12 >= 1500, "power estimates")
    primes = [j for j in range(2,31) if all(j%p for p in range(2,isqrt(j)+1))]
    require(prod(f(p,p-1) for p in primes) < 7 and f(31,30)**100 < 31, "totient")
    require(6/f("3.141593")**2 - f(1,20000) >= f(".6078"), "density lower")
    require(6/f("3.141592")**2 + f(1,20000) <= f(".608"), "density upper")
    main_term = f(".24")*f(20,11)*f(".607")
    require(main_term >= f(".264"), "sieve main term")
    # For s >= 1.84, each of 1, s^100 and s^138 is at most s^173.
    # Divide by s^198 before comparing the upper and lower bounds.
    slack = f(".064")/7 - f(24640+1+2+2,4000000) - f(1,1500)
    require(slack > 0, "growth slack")
    return {"finite_sample_last_order": orders[-1][0], "equal_step_start_orders": flat,
            "strict_growth_lean_from": str(10**53),
            "main_term_factor": str(main_term), "normalized_slack_lower_bound": str(slack),
            "growth_lean_sha256": hashlib.sha256((HERE/"Growth.lean").read_bytes()).hexdigest()}


def check_orders(orders):
    require(len(orders) == LIMIT, "missing orders")
    for i, (n, t, a, e, c, margin) in enumerate(orders, 1):
        require(n == i and min(a, e, c) >= 0 and a+e+c == t, f"partition at {i}")
        require(margin == t-3*(a+e), f"margin at {i}")
        if i >= 246:
            require(margin >= 0, f"target failed at {i}")
    # Literal adjacent fractions at small orders and on both sides of the cutoff.
    sample = list(range(1, 41)) + [100, 244, 245, 246, 247, 500]
    for i in sample:
        fr = sorted(Fraction(p, q) for q in range(1, i+1) for p in range(q+1)
                    if gcd(p, q) == 1)
        t = len(fr)-1
        avg = Fraction(1, t)
        gaps = [y-x for x, y in itertools.pairwise(fr)]
        counts = (t, sum(g > avg for g in gaps), gaps.count(avg), sum(g < avg for g in gaps))
        require(counts == orders[i-1][1:5], f"literal Farey sequence at {i}")
    return len(sample)


def check_bands(lean, bands, orders):
    # Read each endpoint directly from the lists supplied to the theorem certify.
    chunks = re.findall(r"certify \[(.*?)\] \(by decide\) \(by decide \+kernel\)", lean, re.S)
    witness = [tuple(map(int, row)) for chunk in chunks for row in
               re.findall(r"\((\d+),(\d+),(\d+),(\d+)\)", chunk)]
    require(len(witness) == len(bands), "witness count")
    start = 246
    for (q, r, t, s, k, d, count, margin), row in zip(bands, witness):
        require(row == (r,t,s,k), f"witness mismatch at {q}")
        require(q == start and q <= r <= LIMIT, f"coverage at {q}")
        require(t == orders[r-1][1] and s == isqrt(t) and s <= q, f"upper bound at {q}")
        require(k > 0 and d == r//(k+1) and d <= q//k, f"cutoff at {q}")
        require(r*r <= 4*t and 3*count-2*t == margin >= 0, f"inequalities at {q}")
        require(min(x[4] for x in orders[q-1:r]) >= count, f"transfer at {q}")
        start = r+1
    require(start == LIMIT+1, "coverage end")
    return len(chunks)


def crosscheck_oeis(orders, cache):
    results = {}
    for seq, col in [(262669, 2), (262670, 3)]:
        url = f"https://oeis.org/A{seq}/b{seq}.txt"
        if cache:
            raw = (cache / f"b{seq}.txt").read_bytes()
        else:
            req = Request(url, headers={"User-Agent": "Lean-Farey-verification/1.0"})
            with urlopen(req, timeout=30) as f:
                raw = f.read()
        terms = [tuple(map(int, l.split())) for l in raw.decode().splitlines()
                 if l.strip() and not l.lstrip().startswith("#")]
        for n, value in terms:
            require(0 <= n <= LIMIT and value == (orders[n-1][col] if n else 0),
                    f"A{seq} at {n}")
        results[f"A{seq}"] = {"url": url, "checked": len(terms), "last": max(terms)[0]}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default=shutil.which("cc") or shutil.which("leanc"))
    parser.add_argument("--oeis", action="store_true", help="compare both public OEIS files")
    parser.add_argument("--cache", type=Path, help="directory with downloaded OEIS b-files")
    parser.add_argument("--out", type=Path, help="write the two CSV files and summary here")
    args = parser.parse_args()
    require(args.cc, "a C compiler is required")
    lean = (HERE / "Intervals.lean").read_text()
    diffs = check_tables(lean)
    large = (HERE / "Large.lean").read_text()
    table = re.search(r"def tableM : Nat := 0x[0-9a-f]+", lean)[0]
    require(table in large, "the two proofs must use the same coefficient table")
    analytic = check_large(diffs, large)
    with tempfile.TemporaryDirectory() as tmp:
        ocsv, orders = run_c("sweep", args.cc, Path(tmp))
        bcsv, bands = run_c("certificate", args.cc, Path(tmp))
    samples = check_orders(orders)
    chunks = check_bands(lean, bands, orders)
    target = orders[245:]
    result = {
        "large_order_checks": analytic,
        "growth_checks": check_growth(orders),
        "checked_orders": len(target),
        "bands": len(bands),
        "batches": chunks,
        "literal_fraction_checks": samples,
        "tightest_order": min(target, key=lambda x:x[5]),
        "order_245": orders[244],
        "last_order": orders[-1],
        "orders_with_ties": sum(x[3] != 0 for x in target),
        "largest_tie_count": max(target, key=lambda x:x[3]),
        "zero_margin_bands": [row for row in bands if row[-1] == 0],
        "orders_csv_sha256": hashlib.sha256(ocsv).hexdigest(),
        "bands_csv_sha256": hashlib.sha256(bcsv).hexdigest(),
        "intervals_lean_sha256": hashlib.sha256(lean.encode()).hexdigest(),
    }
    if args.oeis or args.cache:
        result["oeis"] = crosscheck_oeis(orders, args.cache)
    report = json.dumps(result, indent=2)+"\n"
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        (args.out/"orders.csv").write_bytes(ocsv)
        (args.out/"bands.csv").write_bytes(bcsv)
        (args.out/"summary.json").write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
