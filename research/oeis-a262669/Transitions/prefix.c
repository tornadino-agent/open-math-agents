/*
   Exact first 160000 transitions, independently of the Lean proof.
   Compile with cc -O3 -std=c11 prefix.c -o prefix and run ./prefix.
   Define DETAIL to print every value of a(n), including a(0).
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#else
extern int printf(const char *, ...);
#endif

enum { LAST = 160000, SMALL = 128 };
typedef long long I;
static int phi[LAST + 1], spf[LAST + 1], rank[LAST + 1];
static int edge[LAST + 1], inside[LAST + 1];
static I T[LAST + 1];
static int gcd(int a, int b) { return b ? gcd(b, a % b) : a; }
static int min(int a, int b) { return a < b ? a : b; }
static int max(int a, int b) { return a > b ? a : b; }
static int upto(int x, int i) { return (x / i) * phi[i] + rank[x % i]; }
static int direct(int n) {
    int a = 0;
    for (int i = 1; i <= n; i++)
        for (int j = n + 1 - i; j <= n; j++)
            a += (i * j < T[n] && gcd(i, j) == 1);
    return a;
}
int main(void) {
    for (int n = 1; n <= LAST; n++)
        phi[n] = n;
    for (int n = 1; n <= LAST; n++) {
        if (n > 1 && !spf[n])
            for (int j = n; j <= LAST; j += n)
                if (!spf[j])
                    spf[j] = n;
        for (int j = 2 * n; j <= LAST; j += n)
            phi[j] -= phi[n];
        T[n] = T[n - 1] + phi[n];
        if (n > SMALL && (4 * T[n - 1] <= (I)n * n || T[n] > (I)n * n))
            return 1;
    }
    for (int i = 1; i <= LAST; i++) {
        /* The primitive partners are periodic in j with period i. */
        for (int j = 1; j <= i; j++)
            rank[j] = 1;
        for (int u = i; u > 1;) {
            int p = spf[u];
            do
                u /= p;
            while (u % p == 0);
            for (int j = p; j <= i; j += p)
                rank[j] = 0;
        }
        for (int j = 1; j <= i; j++)
            rank[j] += rank[j - 1];
        if (rank[i] != phi[i])
            return 2;
        edge[i] = upto((int)((T[i] - 1) / i), i);
        /* i < j < q and ij >= T(q-1) > q^2/4 imply i > q/4. */
        int r = min(LAST, 4 * i - 1);
        for (int q = max(SMALL + 1, i + 1); q <= r; q++) {
            if (T[q] <= (I)i * i || T[q - 1] > (I)i * (q - 1))
                continue;
            int lo = max(i, (int)((T[q - 1] - 1) / i));
            int hi = min(q - 1, (int)((T[q] - 1) / i));
            if (hi > lo)
                inside[q] += upto(hi, i) - upto(lo, i);
        }
    }
    int flat[] = {0, 1, 3, 4, 8, 12, 17, 23, 41, 59};
    int j = 0;
    I a = 0;
#ifdef DETAIL
    printf("q,T,a\n0,0,0\n");
#endif
    for (int q = 1; q <= LAST; q++) {
        /* Above SMALL, every split pair has product <= q^2/4 < T(q-1).
           It was long, so exactly phi(q) old pairs are lost. */
        I prev = a;
        if (q <= SMALL)
            a = direct(q);
        else
            a += 2 * (inside[q] + edge[q]) - phi[q];
        if (a < prev)
            return 3;
        if (a == prev) {
            if (j >= 10 || q - 1 != flat[j++])
                return 4;
        }
#ifdef DETAIL
        printf("%d,%lld,%lld\n", q, T[q], a);
#endif
    }
    if (j != 10)
        return 5;
#ifndef DETAIL
    printf("%d,%lld,%lld,%d\n", LAST, T[LAST], a, j);
#endif
    return 0;
}
