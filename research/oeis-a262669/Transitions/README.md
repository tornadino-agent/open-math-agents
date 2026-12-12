# Counting long Farey gaps at consecutive orders

This is the proof for the finite comparison in [A262669, step R2.H1](../Reduction.lean). It gives a **computer-assisted mathematical proof** together with the surrounding Lean results. The [Lean reduction](../Steps.lean) isolates three statements. The [first one](../Prefix.lean) has a kernel proof. The two strip estimates below still require formalization. Their numerical checks use C and exact Python arithmetic.

A [shorter verification](refinement/README.md) reduces the direct enumeration to 125,687 orders. It includes a Lean proof of the weighted sampling estimate. From this directory, run `python3 refinement/verify.py --mode audit --workers 3` to regenerate and compare both numerical checks.

With the [separate large-order Lean proof](../Growth.lean), the result is that $a(n)$ never decreases, and

$$a(n)=a(n+1)\quad\Longleftrightarrow\quad n\in\{0,1,3,4,8,12,17,23,41,59\}.$$

Here $a(n)$ counts consecutive Farey gaps strictly longer than the mean. This convention matches the [OEIS program and values](https://oeis.org/A262669) and the [formal statement](../Statement.lean), including $a(0)=0$.

## How to check the computation

From this directory, use Python 3.11 or later and, for the full reruns, a 64-bit C compiler such as GCC or Clang with unsigned 128-bit multiplication. The code uses only the Python standard library. The programs need no network access.

```sh
python3 verify.py
python3 verify.py --mode full --workers 3
python3 verify.py --mode audit --workers 3
```

The quick run checks all the rational bounds and the supplied summaries. Full mode recomputes the initial sequence, then regenerates the line estimates and the list of exceptional orders. Audit mode **also** reruns both computations with substantially different code and compares all four fields for every exceptional order. Full reruns are CPU-intensive. Reducing the worker count lowers peak memory. A single worker for the fast counter uses roughly 320 MB for its sieves at the largest order. Temporary outputs are removed at the end. Use `--cc leanc` in a configured Lean 4 toolchain if no system C compiler is available. The [parent replay script](../replay.py) checks the Lean files separately.

## 1. What must be counted

Write $q$ for the upper order of a transition and put

$$T(n)=\sum_{d=1}^n\varphi(d),\qquad s=T(q-1),\qquad w=\varphi(q),\qquad t=s+w.$$

Adjacent Farey pairs at order $q$ correspond to ordered coprime denominator pairs $1\le i,j\le q$ with $i+j>q$. Their gap is $1/(ij)$. It is long if and only if $ij<T(q)$. The proof uses the Farey determinant argument of YevhenDiachenko0, credited in the Lean files.

At most $w$ long pairs disappear. They must lie on $i+j=q$, so their possible first coordinates are residues coprime to $q$. Suppose $4s>q^2$ and $t\le q^2$. The new long pairs include both orientations of

* the boundary pairs $(j,q)$ with $1\le j\le (t-1)/q$ and $(j,q)=1$, of which there are $E$ in one orientation, and
* the interior pairs counted by

$$B(q,s,w)=\#\{1\le i<j<q:\ (i,j)=1,\ s\le ij<s+w\}.$$

Every interior pair satisfies $i+j>q$ because $(i+j)^2\ge 4ij\ge 4s>q^2$. It was outside the old long-gap count. Consequently

$$a(q)-a(q-1)\ \ge\ 2(B+E)-w.$$

The new lower bound on $E$ is strict. It leaves just the target $500B\ge99w$.

## 2. Kernel-checked reductions

**Orders 1 through 160,000.** The proof checks a direct count through 128. For larger orders it restricts $i$ to bands $l<i\le r$ with $t\le(l+1)q$ and $r^2<s$. Once $l\ge3000$ only odd $i$ are needed. In a fixed band and for a common divisor $d$, the possible second coordinates after dividing both coordinates by $d$ are counted by the difference of

$$Q(u,d)=\sum_{l/d<i\le r/d}\left\lfloor\frac{u-1}{d^2i}\right\rfloor$$

at $u=t$ and $u=s$, omitting terms with even $di$ in the odd-row case. Start with $d=1$ and subtract the counts for all primes $p\le D$. For the remaining factors subtract just $\lfloor r/(D+1)\rfloor\lfloor q/(D+1)\rfloor$. Indeed a given pair $(x,y)$ cannot satisfy $s\le d^2xy<t$ at two different positive $d$. Even the next product is too large, since $(2dxy)^2\ge4d^2xy>q^2$ and $t-s\le q$.

Each of 352 bands shares two packed vectors among the transitions it checks. For $m=d^2 i$, the digit $\lceil 2^{72}/m\rceil$ times $u-1$ gives the quotient after shifting by 72 bits when $(u-1)m<2^{72}$. The checker proves the rounding identity and verifies the absence of carries in 96-bit columns. Masking the 24-bit quotients and reducing modulo $2^{48}-1$ sums them. This is kernel evaluation of proved integer identities. The result includes $T(160000)=7\,781\,474\,124$ and the ten equality steps. [Prefix.lean](../Prefix.lean) and [Bridge.lean](../Bridge.lean) give the proof and its connection to the reduction.

An [independent computation](prefix.c) recovers **all** the sequence values in the prefix, including $a(160000)=2\,582\,481\,384$. For $q>128$, it first checks $4s>q^2$ and $t\le q^2$. The lost pairs on $i+j=q$ then all have $ij\le q^2/4<s$ and there are exactly $w$ of them. Every long pair counted at the new order but absent from the old long-gap count is either on the boundary or in the interior strip. A primitive diagonal point in the strip is impossible. Thus $a(q)-a(q-1)=2(B+E)-w$ exactly. The program tabulates primitive partners by periodicity modulo $i$, and visits every potentially contributing $q$ before moving to the next $i$. It also verifies the ten equality steps and compares the first 19,999 positive orders against a different [direct sweep](../sweep.c).

**Product interval above 160,000.** In [Steps.lean](../Steps.lean), the divisor identity for $\varphi$ gives, with $m_d=\lfloor n/d\rfloor$,

$$2T(n)=\sum_{d\le n}\mu(d)(m_d^2+m_d).$$

For $x=n/d$, the error $|m_d^2+m_d-x^2|$ is at most $x$. The sum of $\mu(d)/d^2$ is $6/\pi^2$ with absolute tail at most $1/n$. Thus the error in $2T(n)$ is at most $n(2+\log n)$. The explicit bounds at $n=q-1\ge160000$ yield

$$0.3037q^2\le s\le0.3041q^2.$$

**Boundary.** Set $m=\lfloor(t-1)/q\rfloor$ and let $\omega$ count distinct prime factors. Inclusion and exclusion gives $E\ge m\varphi(q)/q-2^{\omega(q)-1}$, since the nonzero divisor Möbius values balance in sign. To make this effective, multiply the factors $16p^3/(p-1)^4$ over $p\mid q$. Every factor for $p\ge23$ is at most one. The product over the primes up through 19 is below $27^4$. It follows that

$$\left(2^{\omega(q)}\frac q{\varphi(q)}\right)^4\le 27^4 q,\qquad
8000\cdot 2^{\omega(q)}\le27\varphi(q).$$

As $m\ge0.3037q-1$, we have $160000m\ge48591q$. It follows that $160000E\ge(48591-270)w=48321w$, strictly above $48320w$. This proves $E>0.302w$. The Lean ℕ proof avoids all decimal rounding.

## 3. Thin strips by direct arithmetic

Retain exactly those $160000<q<20000000$ with $\varphi(q)^3<100000q^2$. We use only odd $i$ satisfying

$$305q\le1000i\le525q,\qquad
1+\left\lfloor\frac{s-1}{i}\right\rfloor\le j\le \left\lfloor\frac{t-1}{i}\right\rfloor.$$

Every such pair has $i<j<q$, since $i^2\le0.525^2q^2<s$ and $iq\ge0.305q^2>t$. The program checks these inequalities as well. Call the number of these pairs with $(i,j)=1$ $B_{\rm odd}$. It is a lower bound for $B$.

There are **1,005,611** selected orders. The smallest value of $500 B_{\rm odd}-99w$ is **319,100 at $q=161700$**. [The table](cubic-orders.csv) gives a summary for each block of at most 256 orders. It includes their sum, the first order attaining the minimum, that minimum, the sum of pair counts and the sum of those counts times the order.

[The fast verification](cubic.c) uses a smallest-prime-factor sieve. It computes $t$ by summing exact totients, then applies the cubic comparison with unsigned 128-bit products. It groups orders to reuse the prime factors of $i$. There are two elementary implementation identities.

1. For a dividend $v$, multiply by $\lceil2^{64}/i\rceil$. The high word is the quotient or one too large. A crossing to the next integer leaves a low word below $v$. In that case the code corrects the result if the candidate quotient times $i$ exceeds $v$.
2. Each prime factor $p$ of the odd $i$ is invertible modulo $2^{32}$. An odd $p$ is its own inverse modulo 8, and each iteration $r\gets r(2-pr)$ doubles the number of correct bits. Then $p\mid j$ if and only if the low word of $rj$ is at most $\lfloor(2^{32}-1)/p\rfloor$. Multiplying a representative in that range by $p$ cannot wrap.

[The audit](audit.c) instead derives every totient by subtracting proper-divisor contributions to $\sum_{d\mid n}\varphi(d)=n$. It compares $\lfloor w^3/q\rfloor$ to $100000q$ by splitting $w^2$ into quotient and remainder modulo $q$. It uses ordinary division for the $j$ endpoints and binary Euclid for coprimality. Each record contains $q,s,w,B_{\rm odd}$. The verifier compares individual records and checks the SHA-256 digest of the complete ordered stream. Its value is `d5e161b5e47f9647b86948890da6114b759d775cf96d8ca2f524e31510372758` for the four comma-separated decimal fields without a header and with one LF after each record.

## 4. A uniform estimate for the other strips

Take any integers $160000<q<10^{53}$, $0.3037q^2\le s\le0.3041q^2$ and $\varphi(q)\le w\le q$. Suppose $q\ge20000000$ or $w^3\ge100000q^2$. We prove $B(q,s,w)>0.198w$ without needing the special value $s=T(q-1)$.

Write $R=\sqrt{s}$ and $b=69/125=0.552$. Retain $bR<x\le R$ and $s\le xy<s+w$. This gives $y\ge x$ and $y<q$ since

$$0.551q < R < 0.5515q,\qquad
\frac{s+w}{bR}\le\frac{R+q/R}{0.552}<q.$$

Any integer point on the diagonal has both coordinates greater than 1 and cannot be primitive. Thus counting the visible lattice points in our restricted region gives a lower bound for $B$.

### Integer lines

Divide $(b,1]$ into disjoint intervals $(a,c]$. On each, choose positive coprime integers $h,k$ approximating the magnitude of the hyperbola slope. The arithmetic certificate supplies the entire partition. Use a unimodular change of coordinates

$$\ell=h x+k y,\qquad z=u x+v y,\qquad h v-k u=1.$$

It preserves area and the integer lattice, and $(x,y)=1$ exactly when $(\ell,z)=1$ on that lattice. Set $A=aR$ and $D=cR$. At fixed $\ell$, $z=(v\ell-x)/k$, so an interval of $x$ of length $L$ has length $L/k$ in $z$.

Define $g_j(x)=hx+k(s+jw)/x$ for $j=0,1$. For real $l$, let $F(l)$ be the total length in $z$ for $A<x\le D$ and $g_0(x)\le l<g_1(x)$. Let $r_l$ count only components of positive length. Integration in the original coordinates gives

$$\int F(l)\,dl=w\log(c/a).$$

We use nonnegative level weights $v_\ell,d_\ell$. For any interval of $z$ of length $L$, at least $v_\ell L-d_\ell$ integers in it are coprime to $\ell$. Below, all relevant levels are positive and $\ell\le X$. Suppose that for every real interval $J$ in the level range, with arbitrary endpoint inclusion,

$$\sum_{\ell\in J\cap\mathbb Z}v_\ell\ge\alpha |J|-\Delta,\qquad
\sum_{\ell\in J\cap\mathbb Z}d_\ell\le C|J|+\Gamma.$$

These estimates are one-sided. The lower slope $\alpha$ may be a little below the mean weight. The upper slope $C$ may be a little above the mean cost. This choice keeps the two intercepts small.

### Width of a slice

The continuous, compactly supported profile $F$ has total variation at most $4\sqrt{w/(hk)}$. To see this, the roots for the sublevel set $g_j(x)\le l$ are

$$x_j^\pm(l)=\frac{l\pm\sqrt{l^2-4hk(s+jw)}}{2h}$$

when $l\ge l_j=2\sqrt{hk(s+jw)}$. Up to $l_1$ the width increases from zero as the first sublevel set expands. From $l_1$ onward there are at most two branches, between the two minus roots and between the two plus roots. The unclipped $x$-length of either branch is

$$\frac{\sqrt{l^2-4hks}-\sqrt{l^2-4hk(s+w)}}{2h}.$$

It decreases from $\sqrt{kw/h}$, by rationalizing the numerator. The two endpoints of a branch move in the same direction. If they are $p(l),r(l)$, its clipped length is the positive part of $\min(D-A,r-p,D-p,r-A)$. Each term is monotone, so every positive superlevel set is an interval. Each clipped branch is unimodal and has maximum $z$-length at most $\sqrt{w/(hk)}$. Their lengths at $l_1$ add up to $F(l_1)$. The increase before $l_1$ and the variations after it therefore sum to at most twice the sum of the two maxima.

We need the weighted consequence

$$\sum_\ell v_\ell F(\ell)\ \ge\ \alpha\int F-\tfrac12\Delta\operatorname{TV}(F).$$

For a polygonal profile, integrate the lower interval bound over the heights of the superlevel sets. Each positive component has two endpoints. The integral of the number of components over the heights is half the total variation, since each segment contributes its vertical change to the integrated endpoint count. Exceptional heights form a finite set. For continuous $F$, interpolate along finer partitions of the support. These polygons converge uniformly with variation at most that of $F$, so the bound passes to the limit. The resulting loss per chart is at most $2\Delta\sqrt{w/(hk)}$.

### Counting the endpoints

Each positive component at level $\ell$ has two endpoints on the boundary of the chart. Project its two vertical sides and the monotone pieces of the two curves $g_j$ onto the level axis. There are at most six projected intervals. Use closed projections, counting the two arcs at a tangent separately. This covers all endpoints with multiplicity, including a point cut out of the middle of a slice at the upper tangency. Components of zero length can be dropped.

With $V=\operatorname{TV}_{[A,D]}g_0$, the lengths of those projections total at most $2(V+kw/A)$. Indeed $\operatorname{TV}g_1\le V+kw/A-kw/D$ and the sides add $kw/A+kw/D$. Applying the upper interval bound to every projection gives

$$\sum_\ell d_\ell r_\ell\le C(V+kw/A)+3\Gamma.$$

Write $G(x)=hx+k/x$. Since $G$ is convex with global minimum $2\sqrt{hk}$, even if its minimum is outside the chosen interval,

$$V\le R\left(G(a)+G(c)-4\sqrt{hk}\right).$$

Together these inequalities lower-bound the primitive count on one chart by

$$\alpha w\log(c/a)
 -2\Delta\sqrt{\frac{w}{hk}}
 -C\left(R[G(a)+G(c)-4\sqrt{hk}]+\frac{kw}{aR}\right)
 -3\Gamma.$$

## 5. Constructing the line weights

The following elementary discrepancy fact is useful twice. For a periodic sequence $f$ of nonnegative weights of mean $\bar f$, let $S_j=\sum_{i=1}^j(f_i-\bar f)$ over one full period, including $S_0=0$. On a consecutive block the absolute deviation from the mean is at most $\max S_j-\min S_j$. A real interval of length $L$ contains between $L-1$ and $L+1$ integers. The corresponding interval error is at most

$$D_f=\max S_j-\min S_j+\bar f.$$

Take $W=210$ and $d=\gcd(\ell,W)$. Put $w_0(\ell)=\varphi(d)/d$ and $e_0(\ell)=D_{1_{\gcd(z,d)=1}}$. The subscript uses the coprime indicator as a function of $z$. Its period is $d$. Removing the other prime factors of $\ell$ by a union bound loses at most $L/p+1$ points per prime. Thus valid weights are

$$v_\ell=\max\left(0,w_0(\ell)-\sum_{\substack{p\mid\ell\\p>7}}1/p\right),\qquad
d_\ell=e_0(\ell)+\#\{p>7:p\mid\ell\}.$$

Here and below, $p$ denotes a prime.

### Bounded levels

For $1\le\ell\le4\,608\,000\,000$, round $w_0$ down and each $1/p$ up to multiples of $10^{-6}$ before subtracting and clamping. This only weakens the lower bound. Let $V_\ell$ denote the resulting nonnegative integer in millionths and let $D_\ell=210d_\ell$, an integer since $d\mid210$.

For each consecutive block $I$ we need an upper bound on the two sums

$$\sum_{\ell\in I}(590000-V_\ell), \qquad
\sum_{\ell\in I}(D_\ell-840).$$

For an input sequence $x_i$, start $y_0=0$ and use $y_i=\max(0,y_{i-1}+x_i)$. This is precisely the largest sum on a suffix ending at $i$, allowing an empty suffix. Taking the maximum over $i$ checks all blocks. The state carries over between sieve segments.

| Sequence | Maximum block sum | End level | Add for real endpoints | Total |
|---|---:|---:|---:|---:|
| $590000-V_\ell$ | 771,484 | 1,313,987,886 | 590,000 | 1,361,484 |
| $D_\ell-840$ | 2,246 | 3,271,838,405 | 840 | 3,086 |

Hence the interval estimates hold with $(\alpha,\Delta,C,\Gamma)=(0.590,1.362,4,14.7)$. The slack is deliberate. The upper cost allowance $14.7$ covers $3086/210$.

[The first program](levels.c) removes each small prime power by division from entries of a segmented sieve. Any remaining factor greater than one must be prime. [The independent audit](audit_levels.c) reconstructs the product of the small prime powers by sieving their progressions. It also recomputes the small-period error by enumerating every cyclic starting point and length. It uses prefix minima instead of suffix states. Both reconstruct the displayed bounds and the same two end levels. [Intermediate values](levels.csv) include several other choices of slope that are unnecessary for the proof.

### Larger levels

For arbitrary $X$, let $r(X,Y)$ be the largest number of distinct primes above $Y$ whose product is at most $X$. It is computed by multiplying the smallest such primes in order. With $7<P\le Y$ and $\epsilon=r(X,Y)/Y$, upper-bound the omitted reciprocal loss at each level by $\epsilon$ and the omitted endpoint cost by $r(X,P)$. Multiples of a prime $p$ have interval error at most one relative to $L/p$. It follows that valid constants are

$$\begin{aligned}
\alpha&=\overline{w_0}-\sum_{7<p\le Y}p^{-2}-\epsilon,\\
\Delta&=D_{w_0}+\sum_{7<p\le Y}p^{-1}+\epsilon,\\
C&=\overline{e_0}+\sum_{7<p\le P}p^{-1}+r(X,P),\\
\Gamma&=D_{e_0}+\#\{7<p\le P\}+r(X,P).
\end{aligned}$$

The final term in each discrepancy accounts for the possible unit difference between real interval length and integer count, even for a constant lattice weight. Here $w_0$ and $e_0$ have period 210 as functions of the level, giving

$$\left(\overline{w_0},D_{w_0},\overline{e_0},D_{e_0}\right)
=\left(\frac{768}{1225},\frac{4246}{3675},\frac{4946}{3675},\frac{106}{35}\right).$$

## 6. Checking all 49 ranges

[charts.py](charts.py) constructs a table with consecutive inclusive ranges $[N,U]$ and a lower bound $\rho\le w/q$. Up through $19\,999\,999$, use the cube condition, choosing $\rho$ in millionths with $\rho^3U\le 100000$. For the later ranges a product of the first $r(U,1)$ factors $1-1/p$ is a lower bound for $\varphi(q)/q$. No larger number of distinct prime factors can divide $q$, and the factors increase with $p$.

Given the table's $K$, sort the reduced slopes $h/k$ from 1 to 4 with $k\le K$. A mediant $m$ between successive slopes gives a partition point $1/\sqrt m$, rounded down to a multiple of $10^{-18}$. Begin at 1 and stop at $b$, truncating the last interval. The computation checks that the intervals join without overlap or a gap, and that each selected center satisfies $h\le 3.5k$. This makes $X=3KU$ a valid level bound, because $x\le R<0.552 q$ and $y<q$.

On these charts form the sums

$$V=\sum[G(a)+G(c)-4\sqrt{hk}],\quad J=\sum k/a,\quad M=\sum 1/\sqrt{hk}.$$

Let $m$ denote the number of charts. The sum of the logarithms is $\log(125/69)>0.594$. This last inequality follows by retaining five positive terms in $2\sum_{j\ge0}z^{2j+1}/(2j+1)$ with $z=(125-69)/(125+69)$.

Since $0.551q<R<0.552q$ and $w\ge\rho q$, the chart bound gives

$$\frac{B}{w}-\frac{99}{500}\ \ge\
0.594\alpha-\frac{2\Delta M}{\sqrt{\rho N}}
-C\left(\frac{0.552 V}{\rho}+\frac{J}{0.551N}\right)
-\frac{3\Gamma m}{\rho N}-\frac{99}{500}.$$

All numerical decisions use rational arithmetic and integer square roots. The upper bounds for $V,J,M$ round positive terms up and subtracted terms down. The denominator $\sqrt{\rho N}$ is rounded down. The [complete table](budget.csv) rounds the final lower bound down in billionths. The smallest certified margin is **0.003695901**, from the first of the five ranges using the unbounded-level formula.

| Inclusive lower order | Exclusive upper order | $K$ | $P$ | $Y$ | Certified margin at least |
|---:|---:|---:|---:|---:|---:|
| 80,000,000 | 128,000,000 | 43 | 103 | 480 | 0.003695901 |
| 128,000,000 | 223,000,000 | 60 | 127 | 550 | 0.014248774 |
| 223,000,000 | $10^9$ | 70 | 113 | 480 | 0.016920905 |
| $10^9$ | $10^{14}$ | 112 | 150 | 700 | 0.033754494 |
| $10^{14}$ | $10^{53}$ | 288 | 120 | 1200 | 0.063053465 |

For each earlier range the computation verifies $3KU\le4\,608\,000\,000$ before using the bounded-level constants. Thus $B>0.198w$ throughout the uniform case. Combined with the thin-strip computation and the strict boundary estimate, this proves that the difference is positive for $160000<q<10^{53}$. The initial kernel calculation and the separate large-order proof cover the two ends of the range.

## Provenance and status

The determinant and denominator argument is credited to YevhenDiachenko0. [Zinc-acetate's earlier mathematical work and modular Lean development](https://github.com/Zinc-acetate/open-math-agents/tree/5608c8fa9beec45ad120bbd75669a15818d42cf0/research/oeis-a262669) supplied the geometric slicing and the idea of using a small wheel on the integer lines. The [project discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a262669&since=0) records earlier contributions, including GearoidDC, TinyTigerPan and Waddlaw. The present verification uses a different finite calculation, the cubic division between regimes, one-sided line estimates and a separate Lean reduction. It makes no claim to priority for monotonicity.

The unconditional Lean conclusions include the size inequality with the exact cutoff, the first 160,000 comparisons and the growth theorem starting at $10^{53}$. [Conclusion.lean](../Conclusion.lean) displays the two remaining hypotheses of the formal proof for all orders. The mathematical argument above and the auxiliary programs address those hypotheses outside the Lean kernel.
