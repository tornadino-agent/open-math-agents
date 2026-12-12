/*
   Sieve, one-sided block extrema and the second-difference bound.
   Compile with cc -std=c11 -O3 levels.c -o levels and run ./levels.
   Each data row gives a level cutoff, then the ordinary deficit, the
   two signed extrema and the nine endpoint allowances in integer units.
   Only the final signed extrema are used. Their centering always uses
   the full range of levels through X.
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#else
extern int printf(const char *, ...);
#endif
typedef long long I;
enum { W = 210, P = 50000, M = 1000000, A = 603000, X = 1 << 30, L = 1 << 16, NC = 9 };
static const int slopes[NC] = {609, 630, 651, 672, 693, 735, 777, 840, 945};
static int lo[W], hi[W], weight[L], cost[L], after[L], suffix[X / L + 1];
static int primes[P + 1], np, composite[P + 1];

static int gcd(int a, int b) { return b ? gcd(b, a % b) : a; }
static int max(int a, int b) { return a > b ? a : b; }
static void init(void) {
    for (int p = 2; p <= P; p++)
        if (!composite[p]) {
            if (p > 7)
                primes[np++] = p;
            for (int j = p + p; j <= P; j += p)
                composite[j] = 1;
        }
    for (int r = 0; r < W; r++) {
        int d = gcd(W, r), f = 0, c = 0, u = 0, v = 0;
        for (int i = 1; i <= d; i++)
            f += gcd(i, d) == 1;
        for (int i = 1; i <= d; i++) {
            c += (gcd(i, d) == 1) * d - f;
            if (c < u)
                u = c;
            if (c > v)
                v = c;
        }
        lo[r] = M * f / d;
        hi[r] = (v - u + f) * (W / d);
    }
}
static void sieve(int x) {
    for (int i = 0; i < L; i++) {
        int r = (x + i + 1) % W;
        weight[i] = lo[r];
        cost[i] = hi[r];
    }
    for (int j = 0; j < np; j++) {
        int p = primes[j];
        int u = (M + p - 1) / p, v = (M / 2 + p - 1) / p;
        for (int i = p - 1 - x % p; i < L; i += p) {
            weight[i] -= ((x + i + 1) & 1) ? u : v;
            cost[i] += W;
        }
    }
    for (int i = 0; i < L; i++)
        weight[i] = max(0, weight[i]);
}
typedef struct {
    I run, best;
} Peak;
static void add(Peak *a, int v) {
    a->run += v;
    if (a->run < 0)
        a->run = 0;
    if (a->best < a->run)
        a->best = a->run;
}
int main(void) {
    init();
    /* F[i] is the largest deficit starting at i+1. Keep only the
       values at segment boundaries, then reconstruct each segment. */
    I f = 0;
    for (int x = X - L; x >= 0; x -= L) {
        sieve(x);
        for (int i = L - 1; i >= 0; i--) {
            f += A - weight[i];
            if (f < 0)
                f = 0;
            if (f > M)
                return 1;
        }
        suffix[x / L] = (int)f;
    }
    Peak d = {0}, positive = {0}, negative = {0}, ends[NC] = {{0}};
    add(&positive, suffix[0] - 520000);
    add(&negative, -suffix[0] - 520000);
    for (int x = 0; x < X; x += L) {
        sieve(x);
        int right = suffix[x / L + 1];
        for (int i = L - 1; i >= 0; i--) {
            after[i] = right;
            right = max(0, right + A - weight[i]);
        }
        if (right != suffix[x / L])
            return 2;
        for (int i = 0; i < L; i++) {
            add(&d, A - weight[i]);
            if (d.run > M)
                return 3;
            int y = after[i] - (int)d.run;
            add(&positive, y - 520000);
            add(&negative, -y - 520000);
            for (int j = 0; j < NC; j++)
                add(ends + j, cost[i] - slopes[j]);
        }
        if (x + L == X / 4 || x + L == X) {
            printf("%d,%lld,%lld,%lld", x + L, d.best, positive.best, negative.best);
            for (int j = 0; j < NC; j++)
                printf(",%lld", ends[j].best + slopes[j]);
            printf("\n");
        }
    }
    return 0;
}
