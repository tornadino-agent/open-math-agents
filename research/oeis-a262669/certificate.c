/*
   Generate the interval witnesses for the Farey gap bound (A262669.R2.H3).
   cc -O3 -std=c11 certificate.c -o certificate && ./certificate > bands.csv
   The Lean proof checks its own copy of the witness data independently.
*/
#if __has_include(<stdio.h>)
#include <stdio.h>
#else
extern int printf(const char *,...);
#endif

enum { LAST = 19999 };
static int least[LAST+1], phi[LAST+1], total[LAST+1], mu[LAST+1], prefix[LAST+1];

static int root(int v) {
    int l=0,h=1<<15;
    while (h-l>1) {
        int m=(h+l)/2;
        if (m*m>v) h=m;
        else l=m;
    }
    return l;
}

static void initialise(void) {
    for (int i=2; i<=LAST; ++i) {
        if (least[i]) continue;
        for (int j=i; j<=LAST; j+=i) if (!least[j]) least[j]=i;
    }
    phi[1]=mu[1]=1;
    for (int i=1; i<=LAST; ++i) {
        if (i>=2) {
            int p=least[i], rem=i/p;
            phi[i]=phi[rem]*(rem%p ? p-1 : p);
            mu[i]=rem%p ? -mu[rem] : 0;
        }
        total[i]=total[i-1]+phi[i];
        prefix[i]=prefix[i-1]+mu[i];
    }
}

/* All i,j in [1,m] with i*j > u, given b=floor(sqrt(u)) <= m. */
static int box(int m, int b, int u) {
    int count=m*m-b*b;
    for (int j=b+1; j<=m; ++j) count-=2*(u/j);
    return count;
}

/* Direct Mobius count of primitive pairs. No divisor cutoff. */
static long long count(int n, int t) {
    int s=root(t);
    if (s>=n) return 0;
    long long value=0;
    for (int d=1; d<=n; ++d) {
        if (mu[d]) value+=mu[d]*box(n/d,s/d,t/(d*d));
    }
    return value;
}

static int works(int q, int r) {
    return 4*total[r]>=r*r && 3*count(q,total[r])>=2*total[r];
}

/* Cross-check the split used in Lean against the direct count above. */
static int check_split(int q, int r, int k, long long expected) {
    int t=total[r], s=root(t), D=r/(k+1);
    long long square=0,above=0;
    if (D>q/k || s>q) return 0;
    for (int d=1; d<=D; ++d) {
        if (!mu[d]) continue;
        above+=mu[d]*box(q/d,s/d,t/(d*d));
        square+=mu[d]*(r/d)*(r/d);
    }
    for (int i=1; i<=k; ++i) {
        const int hi=q/i;
        square+=(2*i-1)*(prefix[r/i]-prefix[D]);
        for (int j=1; j<=i; ++j) {
            int lo=root(t/(i*j));
            if (lo<D) lo=D;
            if (lo<hi) above+=(i==j?1:2)*(prefix[hi]-prefix[lo]);
        }
    }
    return square==2*t-1 && above==expected;
}

int main(void) {
    initialise();
    printf("q,r,t,s,k,D,Q,margin\n");
    for (int q=246; q<=LAST;) {
        int r=q, k=1;
        if (!works(q,r)) return 1;
        while (r<LAST && works(q,r+1)) ++r;
        while (k*k*k<r) ++k;
        long long value=count(q,total[r]);
        if (!check_split(q,r,k,value)) return 2;
        printf("%d,%d,%d,%d,%d,%d,%lld,%lld\n",
               q,r,total[r],root(total[r]),k,r/(k+1),value,3*value-2*total[r]);
        q=r+1;
    }
    return 0;
}
