"""Integer bounds for Farey-slope charts. No floating-point tests."""

import csv
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import gcd, isqrt, prod
from pathlib import Path

S = 10**18
W = 210
XMAX = 4608000000
B = S * 69 // 125


def need(test, msg):
    if not test:
        raise ArithmeticError(msg)


def ceil(x, y):
    return -(-x // y)


def primes(n):
    v = bytearray(n + 1)
    out = []
    for p in range(2, n + 1):
        if not v[p]:
            out.append(p)
            for i in range(2 * p, n + 1, p):
                v[i] = 1
    return out


PS = primes(5000)


def cap(x, p=1):
    m = k = 1
    for t in PS:
        if t > p:
            m *= t
            if m > x:
                return k - 1
            k += 1
    raise ArithmeticError("need additional primes")


def uniform(U):
    z = cap(U)
    return F(prod(p - 1 for p in PS[:z]), prod(PS[:z]))


def period(weights):
    n = len(weights)
    m = sum(weights) / n
    x = [0] + list(accumulate(v - m for v in weights))
    return m, max(x) - min(x) + m


def wheel(d):
    return period([F(int(gcd(i, d) == 1)) for i in range(1, d + 1)])


@lru_cache(None)
def wheel_constants():
    w, e = zip(*(wheel(gcd(r, W)) for r in range(1, W + 1)))
    return *period(w), *period(e)


def analytic(X, P, Y):
    w, d, e, f = wheel_constants()
    big = [p for p in PS if 7 < p <= Y]
    mid = [p for p in PS if 7 < p <= P]
    need(7 <= P <= Y <= PS[-1], "prime cutoffs")
    eps = F(cap(X, Y), Y)
    return (
        w - sum(F(1, p * p) for p in big) - eps,
        d + sum(F(1, p) for p in big) + eps,
        e + sum(F(1, p) for p in mid) + cap(X, P),
        f + len(mid) + cap(X, P),
    )


def height(x, h, k):
    return h * x + ceil(k * S * S, x)


@lru_cache(None)
def geometry(K):
    # All consecutive centers in [1,4]. Slope boundaries are mediants
    # mapped back to x by x=1/sqrt(slope) and rounded down.
    seq = sorted(
        (S * h // k, h, k) for k in range(1, K + 1) for h in range(k, 4 * k + 1) if gcd(h, k) == 1
    )
    y = S
    length = dt = de = dv = 0
    for (_, h, k), (_, u, v) in zip(seq, seq[1:]):
        x = max(B, isqrt((k + v) * S * S // (h + u)))
        need(B <= x < y and h * v < k * u, "disjoint partition")
        need(h <= 7 * k // 2, "slope bound")
        dt += height(x, h, k) + height(y, h, k) - 4 * isqrt(h * k * S * S)
        de += ceil(k * S * S, x)
        dv += isqrt(S * S // (h * k)) + 1
        length += 1
        y = x
        if y == B:
            break
    need(y == B, "chart endpoint")
    return length, F(dt, S), F(de, S), F(dv, S)


def budget(N, U, K, rho, params=None):
    if params is None:
        params = (F(59, 100), F(1362, 1000), F(4), F(147, 10))
    a, D, C, E = params
    length, v, e, m = geometry(K)
    H = rho * N
    z = isqrt(S * S * H.numerator // H.denominator)
    area = a * F(594, 1000)
    weights = 2 * D * m * F(S, z)
    ends = C * (F(552, 1000) * v / rho + e / F(551 * N, 1000)) + 3 * E * length / H
    edge = F(99, 500)
    return area - weights - ends - edge, (area, weights, ends, edge), length


def cube_root_floor(x):
    l, r = 0, 1
    while r**3 <= x:
        r *= 2
    while l + 1 < r:
        m = (l + r) // 2
        if m**3 <= x:
            l = m
        else:
            r = m
    return l


def regions():
    n = 160001
    while n < 20000000:
        u = min(n * 9 // 8, 20000000)
        r = F(cube_root_floor(100000 * 10**18 // (u - 1)), 10**6)
        k = max(range(4, 36), key=lambda j: budget(n, u - 1, j, r)[0])
        yield n, u - 1, k, r, None
        n = u
    for u, k in [(40000000, 30), (64000000, 24), (80000000, 19)]:
        yield n, u - 1, k, uniform(u - 1), None
        n = u
    for u, k, p, y in [
        (128000000, 43, 103, 480),
        (223000000, 60, 127, 550),
        (10**9, 70, 113, 480),
        (10**14, 112, 150, 700),
        (10**53, 288, 120, 1200),
    ]:
        yield n, u - 1, k, uniform(u - 1), (p, y)
        n = u


def audit(path):
    # Lower bound for log(125/69) by the odd-power series.
    z = F(125 - 69, 125 + 69)
    need(2 * sum(z ** (2 * i + 1) / (2 * i + 1) for i in range(5)) > F(594, 1000), "area constant")
    with path.open() as f:
        rows = [tuple(map(int, t)) for t in list(csv.reader(f))[1:]]
    levels = [t for t in rows if t[0] == XMAX and t[1] == 590000 and t[4] == 840]
    need(
        len(levels) == 1 and levels[0][2] <= 1362000 and levels[0][5] <= 3087,
        "quadrature or endpoint discrepancy",
    )
    start = 160001
    result = []
    for n, u, k, r, p in regions():
        need(start == n <= u and 0 < r <= 1, "coverage")
        if n < 20000000:
            need(u < 20000000 and r**3 * u <= 100000, "cube density")
        else:
            need(uniform(u) >= r, "totient density")
        if p:
            params = analytic(3 * k * u, *p)
        else:
            need(3 * k * u <= XMAX, "tilted-weight range")
            params = None
        surplus, terms, length = budget(n, u, k, r, params)
        need(surplus > 0, ("margin", n, float(surplus)))
        result.append(
            (n, u, k, length, r.numerator, r.denominator, *(p or (0, 0)), int(surplus * 10**9))
        )
        start = u + 1
    need(start == 10**53, "last order")
    return result


if __name__ == "__main__":
    data = audit(Path(__file__).with_name("levels.csv"))
    print("start,end,K,cells,rhoNum,rhoDen,P,Y,marginPartsPerBillion")
    for row in data:
        print(",".join(map(str, row)))
