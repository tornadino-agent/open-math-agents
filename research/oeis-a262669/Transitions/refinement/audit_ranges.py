"""Independent rational checks of all chart costs and the arithmetic tail.

The finite chart planner supplies only a list of slopes. No optimality or
rounding assertions from the planner enter the bounds below.
"""

import csv
from fractions import Fraction as F
from math import gcd, isqrt, prod
from pathlib import Path

import estimate

HERE = Path(__file__).resolve().parent
SCALE = 10**24
GRID = 10**18
B = F(69, 125)
PRIMES = [p for p in range(2, 5000) if all(p % d for d in range(2, isqrt(p) + 1))]


def check(ok, where):
    if not ok:
        raise ArithmeticError(where)


def round_up(x):
    return F(-(-x.numerator * SCALE // x.denominator), SCALE)


def sqrt_under(x):
    x = F(x)
    return F(isqrt(x.numerator * SCALE * SCALE // x.denominator), SCALE)


def sqrt_over(x):
    return sqrt_under(x) + F(1, SCALE)


def cap(x, p=1):
    m = 1
    count = 0
    for a in PRIMES:
        if a <= p:
            continue
        if m * a > x:
            return count
        m *= a
        count += 1
    raise ArithmeticError("insufficient primes")


def period(seq):
    avg = F(sum(seq), len(seq))
    partial = [F(0)]
    for t in seq:
        partial.append(partial[-1] + t - avg)
    return avg, max(partial) - min(partial)


def constants():
    table = {}
    for i in range(210):
        d = gcd(i, 210)
        if d not in table:
            avg, rng = period([int(gcd(z, d) == 1) for z in range(d)])
            table[d] = avg, avg + rng
    densities, errors = zip(*(table[gcd(i, 210)] for i in range(210)))
    return *period(densities), *period(errors)


V, R, E, T = constants()


def harmonic(p, e=1):
    return sum(F(1, t**e) for t in PRIMES if 7 < t <= p)


def cost_choices(X):
    prior = None
    for j, p in enumerate(PRIMES[4:330], 1):
        m = cap(X, p)
        # For a fixed number of remaining prime factors, the first
        # cutoff has both the smallest slope and the smallest intercept.
        if m != prior:
            yield E + harmonic(p) + m, E + T + j + m
            prior = m


def residual(U):
    z = 50001
    count = 0
    for j in range(1, (U - 1) // z + 1):
        for i in range(1, j + 1):
            if (
                1000 * i * z <= 552 * U
                and 1000 * j <= 3283 * i
                and 100000 * i * j * z * z <= 30411 * U * U
                and gcd(i, j) == 1
            ):
                count += 1
    return count


def original_slopes(k):
    seq = sorted({F(h, t) for t in range(1, k + 1) for h in range(t, 4 * t + 1)})
    return [(v.numerator, v.denominator) for v in seq]


def cells(slopes):
    right = F(1)
    for i, (h, k) in enumerate(slopes):
        check(h > 0 and k > 0 and gcd(h, k) == 1, "slope")
        if i + 1 == len(slopes):
            left = B
        else:
            g, v = slopes[i + 1]
            check(h * v < g * k, "order")
            edge = F(k + v, h + g)
            n = isqrt(edge.numerator * GRID * GRID // edge.denominator)
            left = max(B, F(n, GRID))
        check(B <= left < right, "partition")
        yield h, k, left, right
        if left == B:
            return
        right = left
    raise ArithmeticError("incomplete partition")


def check_ranges():
    with (HERE / "levels.csv").open() as f:
        levels = {int(x[0]): list(map(int, x[4:])) for x in csv.reader(f)}
    data = estimate.read_levels(HERE / "levels.csv")
    with (HERE / "ranges.csv").open() as f:
        table = csv.reader(f)
        next(table)
        entries = [tuple(map(int, row)) for row in table]
    log = 2 * sum(F(28, 97) ** j / j for j in range(1, 28, 2))
    start = 160001
    checked = 0
    last = {
        80000000: (103, 480),
        128000000: (127, 550),
        223000000: (113, 480),
        10**9: (150, 700),
        10**14: (120, 1200),
    }
    for n, u, r, k, number, X, tail, margin in entries:
        check(n == start and n <= u and 0 < r <= GRID and margin > 0, n)
        start = u + 1
        base = prod(F(p - 1, p) for p in PRIMES[: cap(u)])
        rho = F(r, GRID)
        check(rho <= base or (u < 4000000 and rho**3 * u <= 20000), ("density", n))
        old = n >= 80000000
        truncated = X in levels
        if old:
            check(not truncated and tail == 0 and base >= rho and X == 3 * k * u, n)
            rho = base
            slopes = original_slopes(k)
            p, y = last[n]
            eps = F(cap(X, y), y)
            alpha = V - harmonic(y, 2) - eps
            delta = V + R + harmonic(y) + eps
            costs = [
                (E + harmonic(p) + cap(X, p), E + T + sum(7 < t <= p for t in PRIMES) + cap(X, p))
            ]
        else:
            slopes = estimate.Bounds(n, u, r, X, data).choose(k)
            check(slopes[0] == (1, 1), "initial chart")
            if truncated:
                check(residual(u) == tail, ("large gcd", n))
                alpha = F(603, 1000)
                delta = F(776955, 10**6)
                costs = [
                    (F(c, 210), F(g, 210))
                    for c, g in zip([609, 630, 651, 672, 693, 735, 777, 840, 945], levels[X])
                ]
            else:
                check(tail == 0, n)
                alpha = V - F(3, 4) * harmonic(347, 2) - F(cap(X, 347), 347)
                delta = R + harmonic(347)
                costs = list(cost_choices(X))
        mass = rho * n
        acc = F(tail) / mass
        num = 0
        for h, t, a, c in cells(slopes):
            num += 1
            L = h * a + t / a
            U = h * c + t / c
            check(F(69, 125) * u * max(L, U) + F(1000 * t, 551) / a < X, ("height", n, h, t))
            m = 2 * sqrt_under(h * t)
            side1 = F(69, 125) * (L - m) / rho + F(1000 * t, 551 * n) / a
            side2 = F(69, 125) * (U - m) / rho
            leading = 1 / sqrt_under(mass * h * t)
            if old:
                C, G = costs[0]
                loss = 2 * delta * leading + C * (side1 + side2) + 3 * G / mass
            else:
                H = sqrt_over(F(553, 1000 * n) / sqrt_under((h * t) ** 3)) / rho
                dis = 2 * delta * leading
                if truncated:
                    dis = min(dis, F(26, 25) * leading + F(51391, 100000) * H)
                loss = F(177, 200) * alpha * H + dis
                if (h, t) == (1, 1):
                    loss /= 2
                else:
                    loss += min(A * side2 + g / mass for A, g in costs)
                loss += min(A * side1 + g / mass for A, g in costs)
            acc += round_up(loss)
        check(num == number, ("charts", n, num, number))
        checked += num
        check(log * alpha - acc >= F(99, 500) + F(margin, 10**9), ("margin", n))
    check(start == 10**53, "last endpoint")
    print(f"Rational audit confirmed all {checked:,} chart costs and {len(entries)} range bounds.")


if __name__ == "__main__":
    check_ranges()
