# A smaller computation for the two strip estimates

This gives a second computer-assisted argument for H2 and H3 in [the reduction](../../Steps.lean). It uses the setup and the Farey correspondence from [the first argument](../README.md). The improvement comes from treating curvature separately from the irregular distribution of coprime residues. The costs of a slice are then charged to two intervals of levels. The ideas of using slope charts and a small wheel on the lines are due to [Zinc-acetate](https://github.com/Zinc-acetate/open-math-agents/tree/5608c8fa9beec45ad120bbd75669a15818d42cf0/research/oeis-a262669).

| Work to verify | First calculation | Refined calculation |
|---|---:|---:|
| Orders checked by the odd-row count | 1,005,611 | 125,687 |
| Odd rows at those orders | 189,254,207,735 | 6,809,679,264 |
| Integer levels in the sieve | 4,608,000,000 | 1,073,741,824 |
| Ranges with analytic bounds | 49 | 194 |

The reduction itself is unchanged. For $160000<q<10^{53}$, take any integers

$$0.3037q^2\le s\le0.3041q^2,\qquad \varphi(q)\le w\le q.$$

Write $B$ for the number of coprime pairs $1\le i<j<q$ with $s\le ij<s+w$. This argument proves $500B>99w$ whenever **$q\ge4000000$ or $w^3\ge20000q^2$**. This lowers the coefficient in the cube test from 100,000 to 20,000. Outside this enlarged region we need only the special values $s=T(q-1)$ and $w=\varphi(q)$. The direct computation handles those orders.

## Verification

Run the following commands in this directory with Python 3.11 or later. A full run needs a 64-bit C compiler supporting unsigned 128-bit multiplication. The C sources also work with `--cc leanc` in the configured Lean toolchain.

```sh
python3 verify.py
python3 verify.py --mode full --workers 3
python3 verify.py --mode audit --workers 3
```

The quick mode uses the supplied [level extrema](levels.csv) and recalculates every entry of [the range table](ranges.csv). Full mode additionally regenerates the line sieve and the odd rows. Audit mode uses two implementations for each enumeration, comparing the extrema and every direct record. Audit mode also uses [an independent rational calculation](audit_ranges.py) to check the selected charts in all 194 ranges. To check the two Lean modules here, run `python3 ../../replay.py --refinement-only` in a configured checkout. Both strip estimates remain hypotheses in [the Lean implication](../../Conclusion.lean).

## 1. Slices and a bound for their endpoint cost

Put $R=\sqrt{s}$ and $b=69/125$. Retain $bR<x\le R$ and $s\le xy<s+w$. As [before](../README.md#4-a-uniform-estimate-for-the-other-strips), $x\le y<q$ and an integer point with $x=y$ cannot be primitive. On a chart $A=aR<x\le cR=D$, take coprime positive integers $h,k$ and use the unimodular coordinates $\ell=h x+k y$ and $z=u x+v y$ with $h v-k u=1$. At fixed level a length in $x$ is divided by $k$ in the $z$ coordinate. The two boundary curves are

$$g_j(x)=hx+k(s+jw)/x,\qquad j=0,1.$$

Let $M_j(l)$ be the total length in $z$ where $g_j(x)\le l$ in this chart, and put $F=M_0-M_1$. Then $\int F=w\log(c/a)$. Let $r_l$ count the components of positive length of the slice $g_0\le l<g_1$. Ignore singletons. As in the original argument, suppose each interval of length $L$ on the integer level $\ell$ contributes at least $v_\ell L-d_\ell$ points after sieving. The chart contributes at least

$$\sum_{\ell} v_\ell F(\ell)-\sum_\ell d_\ell r_\ell.$$

Set $m_j=\min_{[A,D]}g_j$. Below $m_1$ there is at most one component. At or above $m_1$, a component to the left of the removed sublevel interval requires $l\le g_1(A)$. A component to the right requires $l\le g_1(D)$. This gives the pointwise bound, including tangencies,

$$r_l\le {\bf1}_{[m_0,g_1(A)]}(l)+{\bf1}_{[m_1,g_1(D)]}(l).$$

Write $G(t)=ht+k/t$. The lengths of these intervals are bounded respectively by

$$R[G(a)-2\sqrt{hk}]+kw/(aR),\qquad R[G(c)-2\sqrt{hk}].$$

Indeed $m_0\ge2R\sqrt{hk}$ and $m_1\ge m_0+kw/D$. For the first chart $h=k=1$, the second interval can be discarded. Both curves are decreasing on $x\le R$, so the right-hand component is absent.

We have several upper bounds $\sum_{\ell\in I}d_\ell\le C|I|+\Gamma$ for real intervals. Use the best available bound separately for each side. The normalized costs on a range $N\le q\le U$, $w\ge\rho q$, are bounded using

$$J(t)=\frac{0.552}{\rho}[G(t)-2\sqrt{hk}],\qquad
\min_{C,\Gamma}\left[C\left(J(a)+\frac{k}{0.551Na}\right)+\frac{\Gamma}{\rho N}\right]
+\min_{C,\Gamma}\left[CJ(c)+\frac{\Gamma}{\rho N}\right].$$

Here $0.551q<R<0.552q$. Omit the second minimum on the first chart.

## 2. Curvature and the trapezoid rule

Define $H=\sqrt{0.553q}/(hk)^{3/4}$, and write $\eta=1$ on ordinary charts, $\eta=1/2$ on the first chart. We use

$$\operatorname{TV}(F)\le4\eta\sqrt{w/(hk)},\quad
\sum_i |F(i+1)-2F(i)+F(i-1)|\le 8\eta H,\quad
\int F-\sum_i F(i)\le 0.885\eta H.$$

For the first inequality use the two clipped branches of the [width argument](../README.md#width-of-a-slice). On the first chart only the left branch occurs.

For the other two inequalities, $M_j$ vanishes up to $m_j$ and is increasing and concave thereafter, eventually constant. For example, the convexity of $g_j$ implies that the weighted sum of two sublevel intervals is contained in the sublevel interval at the weighted average of their levels. Taking lengths proves concavity. We claim, for $0\le t\le1$,

$$M_j(m_j+t)\le 2\eta H\sqrt t.$$

At the unrestricted minimum $L_j=2\sqrt{hk(s+jw)}$, the full chord in $z$ at excess $t$ has length $\sqrt{2L_jt+t^2}/(hk)$. Since $\sqrt{s+w}<0.552q$, this is at most $2H\sqrt t$. If the minimum is outside the chart, the length is bounded by the expansion of a single end of the chord over the same increment. The endpoint displacements from the tangent point are $(\sqrt{2L_jt+t^2}\pm t)/(2hk)$, both increasing and concave, so later increments are no larger. On the first chart only the left end contributes. Its displacement uses the minus sign, which gives the factor $1/2$.

The unit increments of each $M_j$ start at zero, can increase through the first full cell after $m_j$, then decrease to zero by concavity. They form a unimodal sequence with maximum at most $2\eta H$. Summing their variations proves the second inequality for $F$.

To prove the third, let $\mathcal E(M)$ denote integral minus trapezoid sum over an integer-endpoint interval containing the entire transition of $M$ from zero to a constant. For $M=M_j$ and $m=m_j$,

$$-0.1925\cdot 2\eta H\le\mathcal E(M)\le \frac{M(m+1/4)}{2}\le\frac{2\eta H}{4}.$$

For the upper bound let $k=\lceil m\rceil$ and $w'=k-m$. Bound the integral over the first half unit $[m,m+1/2]$ by $M(m+1/4)/2$ using concavity. The interval $[m+1/2,k+1/2]$ has length $w'$. Its integral is at most $w'M(m+(1+w')/2)$, which is at most $M(k)$ by concavity, $M(m)=0$ and $w'(1+w')/2\le w'$. Each subsequent unit interval centered at an integer $i$ has integral at most $M(i)$. At the last integer subtract the integral of the extra half unit to the right, which is at least half the endpoint value. This proves the claimed upper bound.

Only the cell straddling $m$ can contribute a negative error. Write $u=\{m\}$. Concavity on the remainder of that cell bounds its error below by $-u M(m+1-u)/2$. Use $\max_{0\le u\le1}u\sqrt{1-u}/2=1/\sqrt{27}<0.1925$. Subtracting the two error estimates for $M_0$ and $M_1$ gives $2(0.25+0.1925)\eta H=0.885\eta H$. The trapezoid sum of $F$ is its ordinary sum because its exterior endpoint values vanish.

## 3. A second bound for summation on the lines

Take $0\le i\le X$ and form the centered sums, running maximum and future minimum

$$S_i=\sum_{\ell=1}^i(v_\ell-\alpha),\qquad P_i=\max_{j\le i}S_j,\qquad L_i=\min_{i\le j\le X}S_j.$$

Put $M_i=(P_i+L_i)/2$ and $Z_i=S_i-M_i$. The sequence $M_i$ is nondecreasing. Write $Y_i=F(i)-F(i+1)$, with the profile extended by zero. The chart bounds below give $F(i)=0$ for $i\le 0$ or $i\ge X$. Discrete summation by parts gives

$$\sum_{\ell=1}^X(v_\ell-\alpha)F(\ell)=\sum_{i=0}^X S_iY_i\ge\sum_{i=0}^X Z_iY_i.$$

Indeed $\sum M_iY_i=\sum_{\ell=1}^X(M_\ell-M_{\ell-1})F(\ell)\ge0$.

For the bounded levels we verify two statements, where $I$ denotes any consecutive block of indices and $|I|$ its cardinality.

1. $\max_i(P_i-S_i)\le0.776955$. This gives $|Z_i|\le0.776955/2$ since $S_i-L_i$ obeys the same bound.
2. $\left|\sum_{i\in I}Z_i\right|\le0.26|I|+0.1284775$.

The second statement gives a useful alternative. Apply it to the positive and negative superlevel sets of $Y$, decomposed into their maximal consecutive blocks, and integrate over positive heights. The integrated cardinality is $\sum |Y_i|$. The integrated number of blocks is half the variation of $Y$ with zeros at both ends. In fact each block has two crossings, and the integral of the number of crossings counts each absolute difference once. Thus

$$\left|\sum_i Z_iY_i\right|
 \le 0.26\sum_i |Y_i|+0.06423875\sum_i |Y_i-Y_{i-1}|.$$

Using Section 2, the lower estimate of the weighted sum is $\alpha w\log(c/a)$ minus at most

$$\eta\left(0.885\alpha H+
\min\left\{2(0.776955)\sqrt{w/(hk)},\
1.04\sqrt{w/(hk)}+0.51391H\right\}\right).$$

This is where separating the first and second differences helps. The second error term decays more quickly in $hk$. To normalize by $w$, use $\sqrt w/w\le1/\sqrt{\rho N}$ and $H/w\le\sqrt{0.553/N}/(\rho(hk)^{3/4})$.

### What Lean checks here

[Smoothing.lean](Smoothing.lean) proves the weighted estimate with a second argument. For $U_i=\sum_{j<i}Z_j$ and a block bound $a|I|+b$, the function $V_i=\max_j(U_j-a|j-i|)$ has increments of magnitude at most $a$ and satisfies $U_i\le V_i\le U_i+b$. Center $U_i-V_i$ by adding $b/2$ and sum by parts once more. This gives both constants in the displayed bound.

[Quadrature.lean](Quadrature.lean) proves the trapezoid bounds of Section 2 and the variation bound for the unit increments. Its theorem `FareySmoothing.weighted_area` combines these with the block argument. For the two branch inputs, before the upper hyperbola reaches tangency one can split the lower sublevel interval at the upper hyperbola's tangent point. Both lengths are then nondecreasing up to tangency and agree there with the two clipped branches used afterwards. On the first chart the right part is always empty.

The theorem takes the profile geometry, branch bounds and two discrepancy estimates as inputs. Connecting these inputs to the lattice, checking the numerical certificates in Lean and proving the direct count are still open formal steps.

## 4. Checking the level weights

### Bounded levels

For $q<34000000$ sieve against primes through $P=50000$. Write $d=(210,\ell)$ and use the indicator $f_d(z)=[(z,d)=1]$ with mean $V_\ell=\varphi(d)/d$. Let $E_\ell$ be the range of its centered partial sums in a period, plus its mean. These are the [small-period weights](../README.md#5-constructing-the-line-weights). Let $c_\ell=1/2$ for even $\ell$ and $1$ otherwise. We can take

$$v_\ell=\max(0,V_\ell-c_\ell\sum_{7<p\le P,\ p\mid\ell}1/p),
\qquad d_\ell=E_\ell+\#\{7<p\le P:p\mid\ell\}.$$

For even $\ell$, only odd multiples of the additional prime $p$ survive the small wheel. These have spacing $2p$, which explains the factor $1/2$. Round $V_\ell$ down and each $c_\ell/p$ up in millionths before subtraction and clamping.

Both programs check Section 3 with $\alpha=0.603$ and $X=2^{30}$. The first column of [levels.csv](levels.csv) is the upper level, either $2^{28}$ or $2^{30}$. The second is the maximum block sum of $603000-10^6v_\ell$. The next two columns are the maximum block sums of $2\cdot10^6Z_i-520000$ and $-2\cdot10^6 Z_i-520000$, respectively. Both centered quantities always refer to the full $2^{30}$ levels. Only the last row is needed for Section 3.

For each of the nine integers $c=609,630,651,672,693,735,777,840,945$ the corresponding remaining column contains

$$g=c+\max_I\sum_{\ell\in I}(210d_\ell-c),$$

where the empty block is allowed. This gives $C=c/210$, $\Gamma=g/210$ for the real-interval bounds in Section 1. The added $c$ handles the difference between length and integer count. These columns can use the shorter prefix when the maximum level is below $2^{28}$.

[The first program](levels.c) computes $S_i-L_i$ backwards, saves boundary states, and recomputes one segment at a time in a forward pass. It finds block maxima by updating the largest suffix sum ending at each index, allowing zero. [The other program](audit_levels.c) enumerates all cyclic starts in the wheel and uses extrema of cumulative sums. It tracks future minima with one segment of look-ahead. For each additional segment the increase in $S$ across that segment is checked to be at least one, while the largest downward excursion over the entire range is checked to be at most one. Levels beyond the look-ahead segment therefore cannot improve the minimum already available.

### Remaining common primes

Points surviving the sieve that are still nonprimitive have gcd $d>P$. Write $(x,y)=d(i,j)$ with $(i,j)=1$. On the diagonal this could give $i=j=1$. The diagonal needs special care because $B$ uses strict inequality.

For any given positive pair $(i,j)$, at most one $d$ can occur. Indeed $4d^2ij\ge4s>q^2$ implies $2dij>q$, so the next product exceeds the interval. Use $z=P+1$. Every reduced pair lies within

$$1\le i\le0.552 U/z,\quad i\le j\le(U-1)/z,\quad j/i\le3.283,\quad z^2ij\le0.30411U^2.$$

The ratio uses $(1+w/s)/b^2<(1+1/40000)/b^2<3.283$. The product bound uses $s+w\le0.3041q^2+q$. The checker enumerates this small superset of reduced pairs, counting $(1,1)$ as well whenever it is in range. Subtract this allowance once for the whole region. A nonprimitive point with smaller gcd has already been excluded by the sieve.

### Higher orders

For $34000000\le q<80000000$ take all prime factors on each level. No tail of pairs remains. Let $r(X,Y)$ be the largest number of distinct primes above $Y$ whose product is at most $X$. As functions of $\ell$, $V_\ell,E_\ell$ have period 210. Write $\overline V,\overline E$ for their means and $R_V,R_E$ for their centered prefix ranges.

On any $m$ consecutive levels, the sum of $c_\ell$ over multiples of an odd prime $p$ is at most $3m/(4p)+1$, because the multiples alternate in parity. Thus for $Y=347$ use

$$\alpha=\overline V-\tfrac34\sum_{7<p\le Y}p^{-2}-r(X,Y)/Y,\qquad
\delta=R_V+\sum_{7<p\le Y}1/p.$$

The first inequality of Section 3 holds with $0.776955$ replaced by $\delta$. Use only the first term of the minimum, with this replacement. For the endpoint cost choose any prime cutoff $P'$ in the tested list, giving

$$C=\overline E+\sum_{7<p\le P'}1/p+r(X,P'),\qquad
\Gamma=\overline E+R_E+\#\{7<p\le P'\}+r(X,P').$$

This time each multiple count uses the length of a real interval and error at most one. Levels on which the omitted tail is charged may number one more than that length.

The five ranges from $80000000$ up to $10^{53}$ use the [first proof's analytic estimates](../README.md#larger-levels) unchanged. None requires the original finite sieve.

## 5. Choosing and checking the charts

The [range calculation](estimate.py) keeps rational upper and lower bounds. The table records inclusive endpoints, a lower density in units of $10^{-18}$, the denominator cutoff $K$, the number of charts, the bound on line levels, the allowance for pairs with a large gcd, and a lower bound for $B/w-99/500$ in units of $10^{-9}$. The density in the last five rows is displayed rounded down. The proof uses the exact prime product for those rows.

For a range $[N,U]$ we use the product of $1-1/p$ over the smallest primes whose cumulative product fits in $U$. This underestimates $\varphi(q)/q$ since no larger number of distinct primes can divide $q$ and the factors increase. Below four million we can also use $(20000/U)^{1/3}$ under the cube condition, taking the larger lower bound. The verifier checks the density condition in each range.

For the first 189 ranges the candidate list consists of the reduced slopes $1\le h/k\le 1/b^2$, $k\le K$. A transition to a larger slope places the chart boundary at the reciprocal square root of the mediant, rounded down to a multiple of $10^{-18}$. The search charges the right side of the new chart and the left side of the preceding chart to this transition. Each chart itself costs the quadrature allowance from Section 3. Starting at $1/1$ and ending at $b$, a shortest path using jumps of at most 14 positions gives a small total cost.

Only the validity of the resulting partition matters. The verifier recomputes all its costs, checking positivity and coprimality, exact endpoint coverage, and the maximum level using both ends of each convex curve. For $x$ equal to either normalized endpoint the quantity to bound is

$$0.552 U(hx+k/x)+k/(0.551x).$$

The area terms telescope to $\alpha w\log(125/69)$. We lower-bound this logarithm by ten terms of the positive odd-power expansion of $2\operatorname{arctanh}(56/194)$. Subtract the cost of the selected charts and the number of possible reduced pairs from Section 4 divided by $\rho N$. The minimum certified surplus over all 194 ranges is **0.000473585**, on $3310424\le q\le3376631$. This range uses 254 charts and includes an allowance for 501 reduced pairs.

## 6. The smaller direct count

Retain $160000<q<4000000$ with $\varphi(q)^3<20000q^2$. The [two direct algorithms](../README.md#3-thin-strips-by-direct-arithmetic) are used with `CUBE_LIMIT=20000` and an inclusive upper limit of 3,999,999. They count odd $i$ with $305q\le1000i\le525q$ and all $j$ in the product interval coprime to $i$. With $s=T(q-1)$ and $w=\varphi(q)$ the smallest surplus $500B_{\rm odd}-99w$ remains **319,100 at order 161,700**.

| Quantity | Exact result |
|---|---:|
| Number of selected orders | 125,687 |
| Largest selected order | 3,063,060 |
| Sum of selected orders | 61,906,139,838 |
| Qualifying primitive pairs | 3,888,381,760 |
| Odd rows tested | 6,809,679,264 |

In the same four-field format as the first calculation, the SHA-256 digest is `219d8ae54f238838a6ca66bd7333f34cba1991ab3057d755981b7fdc00ff3d77`. It also matches the result of filtering the original stream by the stronger cube test.

Thus the direct count proves the needed inequality on the smaller exceptional set. All remaining cases of H2 and all of H3 are covered by the enlarged uniform estimate. The strict boundary bound in [Steps.lean](../../Steps.lean) finishes the mathematical comparison.
