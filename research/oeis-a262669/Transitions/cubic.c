/*
   Direct count for orders with phi(n)^3 < 100000 n^2.
   Build with cc -std=c11 -O3 cubic.c -o cubic.
   Run ./cubic worker workers 160001 19999999 (workers numbered from 0).
   Each output row is n, T(n-1), phi(n), odd primitive pairs.
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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
typedef __uint128_t Wide;
static int *spf;
static U *s;
static int *phi;
static int prepare(int upper) {
    spf = calloc(1 + upper, sizeof(*spf));
    s = calloc(1 + upper, sizeof(*s));
    phi = calloc(1 + upper, sizeof(*phi));
    if (!spf || !s || !phi)
        return 2;
    phi[1] = 1;
    for (int q = 2; q <= upper; q++) {
        if (!spf[q])
            for (int j = q; j <= upper; j += q)
                if (!spf[j])
                    spf[j] = q;
        int p = spf[q], m = q / p;
        phi[q] = phi[m] * (p - (m % p != 0));
        s[q] = s[q - 1] + (U)phi[q];
    }
    return 0;
}
static inline unsigned int quotient(U v, unsigned int i, U reciprocal) {
    const Wide p = (Wide)v * reciprocal;
    unsigned int z = (unsigned int)(p >> 64);
    /* Ceiling the reciprocal overshoots by less than v / 2^64.
       Only crossing an integer needs correction. In this case the
       low word must be below v and the corrected quotient fits. */
    if ((U)p < v && (U)z * i > v)
        z--;
    return z;
}

enum { GROUP = 256 };
static int orders[GROUP], hits[GROUP], lo[GROUP], hi[GROUP];
static U bottom[GROUP], top[GROUP];

typedef struct {
    unsigned m, b;
} Test;
static int divisors(int i, Test *f) {
    /* Sixteen slots suffice since 3^16 > 20000000. */
    int t = 0;
    for (int j = i; j > 1;) {
        unsigned p = spf[j], r = p;
        /* Odd p has inverse p modulo 8, each Newton step doubles the
           precision. r*j (mod 2^32) <= floor((2^32-1)/p) iff p|j. */
        for (int k = 0; k < 4; k++)
            r *= 2 - p * r;
        f[t].m = r;
        f[t].b = ~0u / p;
        t++;
        do
            j /= p;
        while (j % p == 0);
    }
    return t;
}
static inline int unit(int j, int t, Test *f) {
    for (int h = 0; h < t; h++)
        if (f[h].m * (unsigned)j <= f[h].b)
            return 0;
    return 1;
}
static int check(int n) {
    for (int j = 0; j < n; j++) {
        int q = orders[j];
        lo[j] = (int)((305LL * q + 999) / 1000);
        hi[j] = (int)(525LL * q / 1000);
        bottom[j] = s[q - 1];
        top[j] = s[q];
        hits[j] = 0;
        if (phi[q] > 3500000 || !lo[j] || top[j] >= (U)lo[j] * q || (U)hi[j] * hi[j] > bottom[j] ||
            4 * (bottom[j] + 1) <= (U)q * q || top[j] - bottom[j] != (U)phi[q] || phi[q] > q)
            return 4;
    }
    /* For a fixed odd i, the orders satisfying .305 q <= i <= .525 q
       are consecutive within a sorted group. Factor i once. */
    int l = 0, r = 0;
    for (int i = lo[0] | 1; i <= hi[n - 1]; i += 2) {
        while (l < n && hi[l] < i)
            l++;
        while (r < n && lo[r] <= i)
            r++;
        if (l == r)
            continue;
        Test f[16];
        const int t = divisors(i, f);
        const U rec = ~0ULL / (U)i + 1;
        for (int h = l; h < r; h++) {
            int a = quotient(bottom[h], i, rec), b = quotient(top[h], i, rec);
            for (int j = a + 1; j <= b; j++)
                hits[h] += unit(j, t, f);
        }
    }

    for (int i = 0; i < n; i++) {
        int q = orders[i];
        if (500ULL * hits[i] <= 99ULL * phi[q])
            return 5;
        printf("%d,%llu,%d,%d\n", q, bottom[i] + 1, phi[q], hits[i]);
    }
    return 0;
}
int main(int argc, char **argv) {
    if (argc != 5 || sizeof(unsigned) != 4)
        return 1;
    int id = atoi(argv[1]), np = atoi(argv[2]), upper = atoi(argv[4]);
    if (id < 0 || id >= np || np > 64 || upper < 2 || upper > 20000000)
        return 1;
    if (prepare(upper))
        return 2;
    int n = 0, worker = 0, l = atoi(argv[3]);
    if (l < 2 || l > upper)
        return 1;
    for (int q = l; q <= upper; q++) {
        if ((Wide)phi[q] * phi[q] * phi[q] >= (Wide)CUBE_LIMIT * q * q)
            continue;
        orders[n++] = q;
        if (n == GROUP) {
            if (worker == id) {
                int z = check(n);
                if (z)
                    return z;
            }
            worker = (worker + 1) % np;
            n = 0;
        }
    }
    if (n && worker == id) {
        int z = check(n);
        if (z)
            return z;
    }
    free(phi);
    free(s);
    free(spf);
    return 0;
}
