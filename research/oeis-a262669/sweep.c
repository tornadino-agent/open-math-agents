/*
   Independent check of Farey gap statistics by visiting all denominator pairs.
   Build with cc -O3 -std=c11 sweep.c -o sweep and run ./sweep > orders.csv
   No floating point, Moebius table, packed arithmetic or interval grouping.
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#else
extern int printf(const char *,...);
#endif
enum { LAST = 19999 };
static int full[LAST+2], delta[LAST+2], short_delta[LAST+2], tie[LAST+2];

static int coprime(int x, int y) {
    while (y != 0) {
        int r = x % y;
        x = y;
        y = r;
    }
    return x == 1;
}

int main(void) {
    /* Compute T from phi by subtracting the counts for proper divisors. */
    for (int i=1; i<=LAST; ++i) full[i]=i;
    for (int i=1; i<=LAST; ++i) {
        for (int j=2*i; j<=LAST; j+=i) full[j]-=full[i];
    }
    for (int i=1; i<=LAST; ++i) full[i]+=full[i-1];

    /* A primitive pair i >= j occurs in orders i..i+j-1. It is short
       while T(n) < i*j, and possibly tied at the following order.
       The last order with T(n) < i*j moves right as j increases. */
    for (int i=1; i<=LAST; ++i) {
        int last=0;
        for (int j=1; j<=i; ++j) {
            if (!coprime(i,j)) continue;
            const int w=i==j?1:2;
            const int stop=i+j<=LAST?i+j:LAST+1;
            const int p=i*j;
            delta[i]+=w;
            delta[stop]-=w;
            while (last<LAST && full[last+1]<p) ++last;
            int first_long=last+1;
            if (first_long>stop) first_long=stop;
            if (first_long>i) {
                short_delta[i]+=w;
                short_delta[first_long]-=w;
            }
            if (first_long>=i && first_long<stop && full[first_long]==p)
                tie[first_long]+=w;
        }
    }
    printf("q,T,a,e,c,margin\n");
    int total=0,shorts=0;
    for (int n=1; n<=LAST; ++n) {
        total+=delta[n];
        shorts+=short_delta[n];
        if (total!=full[n]) return 2;
        const int a=total-shorts-tie[n], margin=3*shorts-2*total;
        if (a<0 || (n>245 && margin<0)) return 3;
        printf("%d,%d,%d,%d,%d,%d\n", n,total,a,tie[n],shorts,margin);
    }
    return 0;
}
