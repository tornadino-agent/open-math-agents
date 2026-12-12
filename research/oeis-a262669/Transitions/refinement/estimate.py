"""Exact bounds for the refinement. The minimization only selects charts.
Every selected partition is checked again by rational inequalities.
"""

import csv
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import charts

S = 10**18
B = 552 * S // 1000
P = 50000
XMAX = 2**30
COST = (609, 630, 651, 672, 693, 735, 777, 840, 945)
DEN = 10**9
CUBE = 20000
need = charts.need
up = charts.ceil


def upper(q):
    return up(S * q.numerator, q.denominator)


def lower(q):
    return (S * q.numerator) // q.denominator


def area():
    z = F(125 - 69, 125 + 69)
    return 2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(10))


def load(path):
    with path.open() as f:
        return [tuple(map(int, t)) for t in csv.reader(f)]


def read_levels(path):
    t = load(path)
    need(len(t) == 2 and [r[0] for r in t] == [2**28, XMAX], "level cutoffs")
    for x in t:
        need(
            len(x) == 4 + len(COST)
            and 0 <= x[1] <= 776955
            and 0 <= x[2] <= 256955
            and 0 <= x[3] <= 256955
            and all(a >= b for a, b in zip(x[4:], COST)),
            x,
        )
    return {x[0]: x for x in t}


@lru_cache(None)
def prime_bounds(X):
    """Analytic line weights. All primes above 7 are included here."""
    w, d, e, f = charts.wheel_constants()
    t = F()
    v = F()
    candidates = []
    Y = 347
    for j, p in enumerate(charts.PS[4:330], start=1):
        need(p > 7, "prime list")
        t += F(1, p)
        v += F(1, p * p)
        r = charts.cap(X, p)
        if p == Y:
            a = w - F(3, 4) * v - F(r, Y)
            D = d - w + t
        candidates.append((e + t + r, f + j + r))
    # For each possible slope keep only non-dominated pairs.
    keep = []
    for c, g in sorted(candidates):
        if not keep or g < keep[-1][1]:
            keep.append((c, g))
    return a, D, keep


def line_data(X, groups):
    if X in groups:
        return (
            F(603, 1000),
            F(776955, 10**6),
            [(F(c, 210), F(g, 210)) for c, g in zip(COST, groups[X][4:])],
        )
    return prime_bounds(X)


@lru_cache(None)
def candidates(K):
    pts = sorted(
        (F(h, k), h, k)
        for k in range(1, K + 1)
        for h in range(k, 1 + (S * S * k) // (B * B))
        if gcd(h, k) == 1
    )
    return [(h, k) for _, h, k in pts]


@lru_cache(None)
def root_pair(m):
    return isqrt(m * S * S), isqrt(isqrt(m**3 * S**4))


def join(left, right):
    h, k = left
    g, j = right
    return isqrt((k + j) * S * S // (h + g))


def height(p, x):
    h, k = p
    return h * x + up(k * S * S, x)


def tail(u):
    # Both coordinates of the reduced pair are positive. The ratio
    # cutoff follows from x>bR and w/s<1/40000.
    # Include the diagonal (1,1) if it survives the truncated sieve.
    d = P + 1
    total = 0
    for i in range(1, 1 + 552 * u // (1000 * d)):
        end = min((u - 1) // d, 3283 * i // 1000, 30411 * u * u // (100000 * d * d * i))
        total += sum(gcd(i, j) == 1 for j in range(i, end + 1))
    return total


class Bounds:
    def __init__(self, n, u, r, X, groups):
        self.n, self.u, self.r, self.X = n, u, r, X
        self.finite = X in groups
        alpha, D, cs = line_data(X, groups)
        need(0 < alpha <= 1 and D >= 0, "quadrature slopes")
        self.alpha = upper(alpha)
        self.delta = upper(D)
        self.volume = lower(alpha * area())
        self.itr = up(S * S, isqrt(r * n * S))  # S/sqrt(rho*N)
        self.itq = up((isqrt(553 * S * S // (1000 * n)) + 1) * S, r)
        self.cs = [(upper(c), upper(g * F(S, r * n))) for c, g in cs]
        self.residual = tail(u) if self.finite else 0

    def loss(self, p):
        h, k = p
        d, j = root_pair(h * k)
        quad = up(885 * self.alpha * self.itq, 1000 * j)
        sums = up(2 * self.delta * self.itr, d)
        if self.finite:
            smoothed = up(104 * S * self.itr, 100 * d) + up(51391 * S * self.itq, 100000 * j)
            sums = min(sums, smoothed)
        # When h=k=1 the right arm is outside x<=R.
        return up(quad + sums, 2 if p == (1, 1) else 1)

    def side(self, p, x, left):
        h, k = p
        gap = height(p, x) - 2 * root_pair(h * k)[0]
        v = up(552 * gap * S, 1000 * self.r)
        if left:
            v += up(1000 * k * S * S, 551 * self.n * x)
        return up(min(c * v + d * S for c, d in self.cs), S)

    def choose(self, K):
        """Shortest path over increasing slopes with at most 14 steps per jump.
        Optimality is immaterial. The next method checks the whole route.
        """
        p = candidates(K)
        score = [10**200] * len(p)
        parent = [-1] * len(p)
        score[0] = 0
        best, j = 10**200, -1
        for i, x in enumerate(p):
            own = score[i] + self.loss(x)
            closing = own + self.side(x, B, True)
            if closing < best:
                best, j = closing, i
            for z in range(i + 1, min(i + 15, len(p))):
                y = p[z]
                cut = join(x, y)
                cost = own + self.side(x, cut, True) + self.side(y, cut, False)
                if cost < score[z]:
                    score[z], parent[z] = cost, i
        result = []
        while j != -1:
            result.append(p[j])
            j = parent[j]
        return result[::-1]

    def check(self, path):
        need(path and path[0] == (1, 1), "first slope")
        cost = 0
        hi = S
        for i, p in enumerate(path):
            h, k = p
            need(h > 0 and k > 0 and gcd(h, k) == 1, p)
            lo = join(p, path[i + 1]) if i + 1 < len(path) else B
            need(B <= lo < hi <= S, "nonempty contiguous chart")
            for x in (lo, hi):
                y = up(552 * self.u * height(p, x), 1000) + up(1000 * k * S * S, 551 * x)
                need(y <= S * self.X, ("top of chart", self.n, p, x, self.X))
            cost += self.loss(p) + self.side(p, lo, True)
            if i:
                cost += self.side(p, hi, False)
            hi = lo
        need(hi == B, "last endpoint")
        cost += up(self.residual * S * S, self.n * self.r)
        margin = self.volume - cost - 198 * S // 1000
        need(margin > 0, ("surplus", self.n, self.u, margin))
        return margin * DEN // S


def bands():
    n = 160001
    while n < 34000000:
        v = min(n * 102 // 100, 4000000) if n < 4000000 else min(n * 11 // 10, 34000000)
        r = lower(charts.uniform(v - 1))
        if n < 4000000:
            r = max(r, charts.cube_root_floor(CUBE * S**3 // (v - 1)))
        k = min(6 * S // r, 1000 * XMAX // (2034 * (v - 1)))
        X = 2**28 if 2033 * k * (v - 1) <= 1000 * 2**28 else XMAX
        yield n, v - 1, r, k, X
        n = v
    for v in (40000000, 50000000, 80000000):
        k = 38
        yield n, v - 1, lower(charts.uniform(v - 1)), k, up(2033 * k * (v - 1), 1000)
        n = v


def evaluate(path):
    need(area() > F(594, 1000), "logarithm bound")
    need(
        F(1925, 10000) ** 2 > F(1, 27) and 2 * (F(1, 4) + F(1925, 10000)) == F(885, 1000),
        "rounding factor",
    )
    need((1 + F(1, 40000)) / F(552, 1000) ** 2 < F(3283, 1000), "aspect ratio")
    groups = read_levels(path)
    data = []
    start = 160001
    for n, u, r, k, X in bands():
        need(start == n <= u and 0 < r <= S and k >= 1, "range")
        need(F(r, S) <= charts.uniform(u) or (u < 4000000 and r**3 * u <= CUBE * S**3), "density")
        need((n < 34000000) == (X in groups), "choice of sieve")
        bounds = Bounds(n, u, r, X, groups)
        selected = bounds.choose(k)
        margin = bounds.check(selected)
        data.append((n, u, r, k, len(selected), X, bounds.residual, margin))
        start = u + 1
    need(start == 80000000, "joint with original analytic estimates")
    # The five estimates above 80 million use the original constants
    # and do not depend on either numerical level sieve.
    for n, u, k, r, opt in charts.regions():
        if n < 80000000:
            continue
        need(start == n <= u and opt and r <= charts.uniform(u), "analytic coverage")
        surplus, _, count = charts.budget(n, u, k, r, charts.analytic(3 * k * u, *opt))
        need(surplus > 0, "analytic surplus")
        data.append((n, u, lower(r), k, count, 3 * k * u, 0, int(surplus * DEN)))
        start = u + 1
    need(start == 10**53, "end of range")
    return data


if __name__ == "__main__":
    print("first,last,densityTimes1e18,K,charts,levelBound,tailPairs,marginTimes1e9")
    for r in evaluate(HERE / "levels.csv"):
        print(",".join(map(str, r)))
