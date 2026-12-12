/*
   Independent verification in one forward pass. Use trial division
   for the prime list, all cyclic starting points for the wheel,
   extrema of prefix sums for the block bounds and one segment of
   look-ahead for future minima. Run this with no arguments.
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#else
extern int printf(const char *, ...);
#endif
typedef long long I;
enum { W = 210, X = 1073741824, B = 262144, P = 50000 };
static const int c[] = {609, 630, 651, 672, 693, 735, 777, 840, 945};
static int primes[P], np, value[W], loss[W], subtract[B], divisors[B];
static I sums[2][B + 1], minima[B + 1], prefix, peak, ordinary, surplus;
static I small[9], upper[9], sig[2], low[2], maximal[2];

static int coprime(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a == 1;
}
static void setup(void) {
    for (int p = 11; p <= P; p += 2) {
        int d = 3;
        while (d * d <= p && p % d)
            d += 2;
        if (d * d > p)
            primes[np++] = p;
    }
    for (int r = 0; r < W; r++) {
        int d = 1;
        for (int i = 1; i <= W; i++)
            if (W % i == 0 && r % i == 0)
                d = i;
        int n = 0, worst = 0;
        for (int i = 0; i < d; i++)
            n += coprime(i, d);
        for (int start = 0; start < d; start++) {
            int t = 0;
            for (int k = 0; k <= d; k++) {
                int bad = (k + 1) * n - d * t;
                if (bad > worst)
                    worst = bad;
                t += coprime(start + k, d);
            }
        }
        loss[r] = worst * W / d;
        value[r] = 1000000 * n / d;
    }
}
static void segment(int x, I *s) {
    for (int i = 0; i < B; i++)
        subtract[i] = divisors[i] = 0;
    for (int i = 0; i < np; i++) {
        int p = primes[i];
        for (int j = (x / p + 1) * p; j <= x + B; j += p) {
            int d = (j % 2) ? p : 2 * p;
            subtract[j - x - 1] += 1 + 999999 / d;
            divisors[j - x - 1]++;
        }
    }
    s[0] = prefix;
    for (int i = 1; i <= B; i++) {
        int j = x + i;
        int v = value[j % W] - subtract[i - 1];
        prefix += (v < 0 ? 0 : v) - 603000;
        s[i] = prefix;
        surplus += loss[j % W] + W * divisors[i - 1];
        for (int k = 0; k < 9; k++) {
            I a = surplus - (I)c[k] * j;
            if (a < small[k])
                small[k] = a;
            if (a - small[k] > upper[k])
                upper[k] = a - small[k];
        }
    }
}
static void centered(I s, I future) {
    if (s > peak)
        peak = s;
    if (peak - s > ordinary)
        ordinary = peak - s;
    I t = 2 * s - peak - future;
    for (int k = 0; k < 2; k++) {
        sig[k] += (k ? -t : t) - 520000;
        if (sig[k] < low[k])
            low[k] = sig[k];
        if (sig[k] - low[k] > maximal[k])
            maximal[k] = sig[k] - low[k];
    }
}
int main(void) {
    setup();
    I saved[9];
    segment(0, sums[0]);
    for (int x = 0; x < X; x += B) {
        int b = (x / B) % 2;
        I *s = sums[b], *next = sums[1 - b];
        for (int i = 0; i < 9; i++)
            saved[i] = upper[i] + c[i];
        I m = s[B];
        if (x + B < X) {
            segment(x + B, next);
            /* With the global deficit <= 1000000, this condition means
               all levels after the next block have prefix >= s[B]. */
            if (next[B] - s[B] < 1000000)
                return 1;
            for (int i = 1; i <= B; i++)
                if (next[i] < m)
                    m = next[i];
        }
        minima[B] = m;
        for (int j = B - 1; j >= 0; j--)
            minima[j] = s[j] < minima[j + 1] ? s[j] : minima[j + 1];
        if (!x)
            centered(0, minima[0]);
        for (int i = 1; i <= B; i++)
            centered(s[i], minima[i]);
        if (ordinary > 1000000)
            return 2;
        if (x + B == X / 4 || x + B == X) {
            printf("%d,%lld,%lld,%lld", x + B, ordinary, maximal[0], maximal[1]);
            for (int i = 0; i < 9; i++)
                printf(",%lld", saved[i]);
            printf("\n");
        }
    }
    return 0;
}
