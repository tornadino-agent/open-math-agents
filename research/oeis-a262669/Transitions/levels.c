/*
   One-sided count bounds for the integer levels of Farey gap charts.
   Build with cc -std=c11 -O3 levels.c -o levels
   ./levels 4608000000
   All level sums are exact integers, at scales 10^6 and 210.
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
extern int printf(const char *, ...);
extern long long atoll(const char *);
#endif

typedef long long I;
enum { W = 210, M = 1000000, BLOCK = 65536, ROOT = 100000 };
static int low[W], loss[W], prime[ROOT + 1], np, composite[ROOT + 1];
static int weight[BLOCK], cost[BLOCK];
static I remaining[BLOCK];

static int gcd(int a, int b) {
    while (b) {
        int r = a % b;
        a = b;
        b = r;
    }
    return a;
}
static void setup(void) {
    for (int p = 2; p <= ROOT; p++)
        if (!composite[p]) {
            prime[np++] = p;
            for (int j = p + p; j <= ROOT; j += p)
                composite[j] = 1;
        }
    for (int r = 0; r < W; r++) {
        int d = gcd(W, r), f = 0;
        for (int i = 1; i <= d; i++)
            f += gcd(i, d) == 1;
        int t = 0, a = 0, b = 0;
        for (int i = 1; i <= d; i++) {
            t += (gcd(i, d) == 1) * d - f;
            if (t < a)
                a = t;
            if (t > b)
                b = t;
        }
        low[r] = M * f / d;
        loss[r] = (b - a + f) * (W / d);
    }
}
static void strip(I x, int n) {
    for (int i = 0; i < n; i++) {
        I h = x + i + 1;
        remaining[i] = h;
        weight[i] = low[h % W];
        cost[i] = loss[h % W];
    }
    for (int j = 0; j < np && (I)prime[j] * prime[j] <= x + n; j++) {
        int p = prime[j];
        int unit = 1 + (M - 1) / p;
        for (int i = p - 1 - (int)(x % p); i < n; i += p) {
            do
                remaining[i] /= p;
            while (remaining[i] % p == 0);
            if (p > 7) {
                weight[i] -= unit;
                cost[i] += W;
            }
        }
    }
    for (int i = 0; i < n; i++) {
        I p = remaining[i];
        if (p > 7) {
            weight[i] -= 1 + (M - 1) / p;
            cost[i] += W;
        }
        if (weight[i] < 0)
            weight[i] = 0;
    }
}
/* At the end of each prefix, v and c are the largest deficit and excess
   on any suffix of that prefix, including the empty suffix. */
typedef struct {
    int a, b;
    I v, c, vm, cm, vend, cend;
} Bound;
static void check(Bound *d, I x, int n) {
    I v = d->v, c = d->c;
    for (int i = 0; i < n; i++) {
        v += d->a - weight[i];
        if (v < 0)
            v = 0;
        c += cost[i] - d->b;
        if (c < 0)
            c = 0;
        if (v > d->vm) {
            d->vm = v;
            d->vend = x + i + 1;
        }
        if (c > d->cm) {
            d->cm = c;
            d->cend = x + i + 1;
        }
    }
    d->v = v;
    d->c = c;
}
static void row(const Bound *b, I x) {
    printf("%lld,%d,%lld,%lld,%d,%lld,%lld\n", x, b->a, b->vm + b->a, b->vend, b->b, b->cm + b->b,
           b->cend);
}
int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
    I upper = atoll(argv[1]);
    if (upper < 1 || upper > (I)ROOT * ROOT)
        return 1;
    setup();
    Bound t[] = {{594000, 777, 0, 0, 0, 0, 0, 0},
                 {590000, 840, 0, 0, 0, 0, 0, 0},
                 {585000, 882, 0, 0, 0, 0, 0, 0},
                 {580000, 945, 0, 0, 0, 0, 0, 0}};
    printf("limit,alpha,D,Dend,C,E,Eend\n");
    for (I x = 0; x < upper;) {
        int n = (upper - x < BLOCK) ? (int)(upper - x) : BLOCK;
        strip(x, n);
        for (int j = 0; j < 4; j++)
            check(&t[j], x, n);
        x += n;
        if (x == upper || x % (128 * 1024 * 1024) == 0)
            for (int j = 0; j < 4; j++)
                row(&t[j], x);
    }
    return 0;
}
