/*
   Second check of the thin-strip exceptions of A262669.
   Ordinary integer division and binary Euclid, no reciprocal table,
   prime-factor tests, or reuse of the summatory totients in cubic.c.
   cc -O3 -std=c11 audit.c -o audit
   ./audit first last worker workers > rows.csv   (workers numbered from 0)
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern int atoi(const char *);
extern void *calloc(unsigned long, unsigned long);
extern void free(void *);
#endif
#ifndef CUBE_LIMIT
#define CUBE_LIMIT 100000
#endif
typedef unsigned long long U;

static int primitive(unsigned i, unsigned j) {
    /* i is odd and j is positive here. */
    while (j) {
        j >>= __builtin_ctz(j);
        unsigned lo = i < j ? i : j;
        j = (i > j ? i : j) - lo;
        i = lo;
    }
    return i == 1;
}
int main(int argc, char **argv) {
    if (argc != 5)
        return 1;
    int a = atoi(argv[1]), b = atoi(argv[2]), k = atoi(argv[3]), workers = atoi(argv[4]);
    if (a < 160001 || a > b || b > 19999999 || k < 0 || k >= workers)
        return 2;
    unsigned *f = calloc(b + 1, sizeof(unsigned));
    if (!f)
        return 3;
    /* Invert sum_{d|m} phi(d) = m by subtracting proper divisors. */
    for (int i = 1; i <= b; i++)
        f[i] = i;
    for (int i = 1; i <= b; i++)
        for (int j = 2 * i; j <= b; j += i)
            f[j] -= f[i];
    int seq = 0;
    U t = 0;
    for (int n = 1; n <= b; n++) {
        U s = t;
        t += f[n];
        if (n < a)
            continue;
        /* Compare via floor(h^3/n), avoiding any need for 128-bit types.
           h <= n so both terms are <= n^2. */
        U h = f[n], floor_cube_div_n = h * (h * h / n) + (h * (h * h % n)) / n;
        if (floor_cube_div_n >= (U)CUBE_LIMIT * n)
            continue;
        if (seq++ % workers != k)
            continue;
        unsigned total = 0;
        int l = (int)((61ULL * n + 199) / 200), r = (int)(21ULL * n / 40);
        for (int i = l + (1 - l % 2); i <= r; i += 2) {
            unsigned u = (s - 1) / (unsigned)i, v = (t - 1) / (unsigned)i;
            for (unsigned j = u + 1; j <= v; j++)
                total += primitive(i, j);
        }
        printf("%d,%llu,%u,%u\n", n, s, f[n], total);
        if (500ULL * total <= 99 * h)
            return 4;
    }
    free(f);
    return 0;
}
