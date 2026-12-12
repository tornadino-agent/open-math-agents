/*
   Independent reconstruction of the one-sided bounds, for the chosen
   means 0.59 and 4. Counts prime powers by sieving each progression.
   The final quotient is either 1 or a single prime above sqrt(limit).
   Uses cumulative sums and prefix minima instead of a suffix recurrence.
   cc -O3 -std=c11 audit_levels.c -o audit_levels
   ./audit_levels 4608000000
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern long long atoll(const char *);
#endif

enum { W = 210, B = 131072, M = 1000000 };
typedef long long I;
static int density[W], charge[W], amount[B], num[B];
static I part[B];
static int prime[15000], np;
static int gcd(int a, int b) { return b ? gcd(b, a % b) : a; }
static void setup(I limit) {
    for (int r = 0; r < W; r++) {
        int d = gcd(W, r), f = 0, e = 0;
        for (int i = 1; i <= d; i++)
            f += gcd(i, d) == 1;
        density[r] = M * f / d;
        for (int i = 0; i < d; i++) {
            int seen = 0;
            for (int k = 0; k < d; k++) {
                int loss = f * (k + 1) - seen * d;
                if (loss > e)
                    e = loss;
                seen += gcd(i + k, d) == 1;
            }
        }
        charge[r] = e * W / d;
    }
    for (int p = 2; (I)p * p <= limit; p++) {
        int i = 0;
        while (i < np && prime[i] * prime[i] <= p && p % prime[i])
            i++;
        if (i == np || prime[i] * prime[i] > p)
            prime[np++] = p;
    }
}
int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    I x = atoll(argv[1]);
    if (x <= 0 || x > 10000000000LL)
        return 2;
    setup(x);
    I v = 0, e = 0, vl = 0, el = 0, vd = 0, ed = 0, iv = 0, ie = 0;
    for (I start = 1; start <= x; start += B) {
        int n = (int)(x - start + 1 < B ? x - start + 1 : B);
        for (int j = 0; j < n; j++) {
            part[j] = 1;
            amount[j] = num[j] = 0;
        }
        for (int h = 0; h < np; h++) {
            I p = prime[h], pwr = p;
            while (pwr <= start + n - 1) {
                I off = (pwr - start % pwr) % pwr;
                if (pwr == p && p > 7) {
                    int w = (int)((p + M - 1) / p);
                    for (I j = off; j < n; j += pwr) {
                        part[j] *= p;
                        amount[j] += w;
                        num[j]++;
                    }
                } else
                    for (I j = off; j < n; j += pwr)
                        part[j] *= p;
                pwr *= p;
            }
        }
        for (int j = 0; j < n; j++) {
            I t = start + j, q = t / part[j];
            if (q > 7) {
                amount[j] += (int)((M + q - 1) / q);
                num[j]++;
            }
            int d = density[t % W] - amount[j];
            v += 590000 - (d > 0 ? d : 0);
            e += charge[t % W] + W * (num[j] - 4);
            if (v < vl)
                vl = v;
            if (e < el)
                el = e;
            if (v - vl > vd) {
                vd = v - vl;
                iv = t;
            }
            if (e - el > ed) {
                ed = e - el;
                ie = t;
            }
        }
    }
    printf("%lld,590000,%lld,%lld,840,%lld,%lld\n", x, vd + 590000, iv, ed + 840, ie);
    return 0;
}
