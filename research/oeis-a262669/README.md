# Farey gaps and the cutoff at 245

For each order $n$, form the Farey sequence by listing the reduced fractions in $[0,1]$ with denominator at most $n$, in increasing order. If there are $T$ gaps, the mean gap is $1/T$. Let $a,e,c$ be the counts of gaps longer than, equal to and shorter than this mean.

The [Left to Solve formal statement](Statement.lean) follows the values and program of [OEIS A262669](https://oeis.org/A262669) for the longer gaps. For example, at order 5 both gaps of size $1/5$ exceed the average $1/10$. The [companion sequence A262670](https://oeis.org/A262670) counts ties.

## Result

For every $n \ge 246$, even if **all ties are counted as long**, at most one third of the gaps are long.

$$3(a+e)\le T=a+e+c.$$

This is stronger than the original size inequality $2a+e\le c$. At 245 there are no ties, so both versions fail there. For the separate growth question, the combined mathematical argument gives the **exact equality cases** for all $n\ge0$. Every other step is strictly increasing.

$$a(n)=a(n+1)\quad\Longleftrightarrow\quad n\in\{0,1,3,4,8,12,17,23,41,59\}.$$

**Verification status.** Lean proves the size result for all orders and the comparison for upper orders $q\le160000$ and $q\ge10^{53}$. The [formal reduction](Steps.lean) handles the middle orders conditional on two primitive lattice point bounds. A [computer-assisted proof](Transitions/README.md) establishes those two bounds using exact integer computations and analysis. Formalizing them is the remaining work for an unconditional Lean proof of monotonicity.

**For a faster check of the two remaining bounds**, see [the refined argument](Transitions/refinement/README.md). It reduces the direct calculations from 1,005,611 orders to 125,687 and adds Lean proofs of [weighted summation](Transitions/refinement/Smoothing.lean) and [quadrature](Transitions/refinement/Quadrature.lean). The PDF describes the first calculation. Run these commands from this directory to check the refinement separately.

```sh
python3 Transitions/refinement/verify.py --mode audit --workers 3
python3 replay.py --refinement-only
```

[Intervals.lean](Intervals.lean) covers orders 246 through 19,999. [Large.lean](Large.lean) proves the bound for all larger orders. [AllOrders.lean](AllOrders.lean) combines the proofs and computes all three counts at order 245 to show that the cutoff is exact. The [two size proofs](https://github.com/lefttosolve2/open-math-agents/pull/276052) and [growth proof](https://github.com/lefttosolve2/open-math-agents/pull/276277) are three of the four R2 steps. The reduction of the fourth step is in [PR 276882](https://github.com/lefttosolve2/open-math-agents/pull/276882). The [illustrated note](A262669.pdf) explains both arguments.

| Order | All gaps $T$ | Long $a$ | Ties $e$ | Short $c$ | $T-3(a+e)$ |
|---:|---:|---:|---:|---:|---:|
|245|18,344|6,116|0|12,228|−4|
|246|18,424|6,130|0|12,294|34|
|247|18,640|6,194|2|12,444|52|
|4,830|7,091,370|2,353,462|18|4,737,890|30,930|
|19,999|121,582,396|40,350,318|0|81,232,078|531,442|

## The finite range

A separate integer sweep found the smallest positive margin of 34 at order 246, and ties at 6,360 of the 19,754 orders. Those statistics come from the numerical check. The Lean target concerns the inequality.

## How one certificate covers many orders

For positive integers $i,j\le n$ define $Q(n,t)$ to count the ordered coprime pairs with $ij>t$. The classical Farey correspondence says the neighboring denominators are exactly those coprime pairs with $i+j>n$, each occurring once. Their gap is $1/(ij)$. Also $Q(n,0)+1=2T(n)$, by reflecting the primitive lattice points in the diagonal. Only $(1,1)$ is fixed.

Each of the 4,989 certificates gives a contiguous interval $[q,r]$ and a number $t$ satisfying

$$Q(r,0)+1\le 2t,\qquad r^2\le 4t,\qquad 2t\le 3Q(q,t).$$

For $q\le n\le r$, we have $T(n)\le t$. A pair counted by $Q(q,t)$ satisfies $(i+j)^2\ge 4ij>4t\ge r^2$. It occurs at every order in the interval, and its gap is strictly shorter than the mean. Consequently $3c(n)\ge 3Q(q,t)\ge 2t\ge 2T(n)$, exactly the desired bound.

The certificate for orders 7,406–7,410 has $t=16,690,716$ and $Q(7406,t)=11,127,144$. Here $3Q=2t$ exactly. The true margin at an individual order is larger.

## Arithmetic behind the certificates

Write $B(m,u)$ for the number of ordered positive pairs $i,j\le m$ with $ij>u$, without imposing coprimality. With $b=\lfloor\sqrt u\rfloor\le m$, counting on either side of the diagonal gives

$$B(m,u)=m^2-b^2-2\sum_{i=b+1}^m\left\lfloor u/i\right\rfloor.$$

Define weights $\mu(d)$ by the identity $\sum_{d\mid g}\mu(d)=[g=1]$. Applied to the greatest common divisor, this gives

$$Q(n,t)=\sum_{d=1}^n\mu(d) B\left(\left\lfloor n/d\right\rfloor,\left\lfloor t/d^2\right\rfloor\right).$$

The Lean file checks the divisor identity for every relevant positive integer. Its numerical tables supply witnesses and need no trust.

* For small $d$ the checker evaluates many integer quotients simultaneously. A base-$2^{60}$ column contains $\lceil 2^{44}/i\rceil$. After multiplying by $u$, the low 16 bits above bit 43 give $\lfloor u/i\rfloor$ exactly. The proof bounds the rounding error, prevents carries between columns, and proves that reduction modulo $2^{60}-1$ sums the selected digits exactly.
* For $d>D=\lfloor r/(k+1)\rfloor$, the remaining points lie in a $k$ by $k$ square. Reverse the summation. A fixed point $(i,j)$ contributes the sum of weights over the interval $D<d\le n/\max(i,j)$ with $ij d^2>t$. Two cumulative sums give this contribution. The root guess used for the lower endpoint is tested against both consecutive squares.

## Why the bound holds indefinitely

The large-order proof uses the fixed threshold $u=0.30412$. Set $F=1-u+u\log u$. The rational Taylor lower bound on $\exp(1.19034)$ through degree 11 gives $\log u\ge -1.19034$. In particular $F\ge 0.33387$ and $-2u\log u\le0.73$.

### A square above a hyperbola

Write $V(m,w)$ for the number of positive integer points in the square $[1,m]^2$ satisfying $ij>w$. For $m=\lfloor x\rfloor\ge 1$ the following two estimates hold.

$$ F m^2-0.73x \le V(m,ux^2) \le Fm^2+1.05x+2. $$

The lower bound improves to $Fm^2$ when $x$ is integral. This saving for the first divisor matters. The number of points in row $i$ is $\max(0,m-\lfloor w/i\rfloor)$. Let $k=\lfloor um\rfloor+1$ and $\delta=k-um$. The elementary harmonic bounds are

$$ \log(m/k)+\tfrac12(1/m-1/k)\le S=\sum_{i=k+1}^m1/i \le \log(m/k). $$

The right inequality follows from $\log z\le z-1$. For the left, apply $y\le\sinh y$ to $y=\log(i/(i-1))$ and sum.

For the **lower bound**, keep a fraction $\delta$ of row $k$ and all subsequent rows. Since $\delta/k+S\le -\log u$ by $\log(um/k)\le um/k-1$, we obtain

$$ V(m,w)\ge (1-u)m^2+w\log u. $$

Put $w=ux^2$, then use $x^2-m^2\le2x$. For the **upper bound**, decrease the threshold to $um^2$. The rows below $k$ are empty. In each remaining row, the round-off contributes at most one. The lower estimate on $S$ and $\log(k/(um))\le\delta/(um)$ give

$$
\begin{aligned}
 V(m,um^2) &\le (m+1)(m-k+1)-um^2(1/k+S) \\
 &\le Fm^2 + \tfrac32(1-u)m + 1 + \delta\left(\frac{m}{2k}-1\right).
\end{aligned}
$$

Now $0<\delta\le1$ and $k\ge m/4$. This proves the claimed upper bound.

### Summing the errors

Set $D=20000$ and $Z=Q(n,0)=2T(n)-1$. Use $P_d=\max(0,\mu(d))$ and $N_d=\max(0,-\mu(d))$. The checked sums below run from $d=1$ through $D$.

| Sum | Certified bound |
|---|---:|
| $\sum \mu(d)/d^2$ | between 0.60792 and 0.607928 |
| $\sum P_d/d$ and $\sum N_d/d$ | each at most 3.54 |
| $\sum N_d(1/d-1/d^2)$ | at most 3.08 |
| $\sum N_d$ | at most 7,000 |

The kernel checks the integer sums with $1/d$ and $1/d^2$ rounded down at scale $10^{12}$. The error for each sign is at most $20000/10^{12}$. The proof identifies the tabulated coefficients with Mathlib's Möbius function by uniqueness of the divisor identity.

For $d>D$ the absolute error of each weighted term, both in the square and in the comparison with $F$ times the square, is at most $(n/d)^2$. Telescoping costs at most

$$ R=n^2\sum_{d=D+1}^n \frac{1}{d(d-1)}=n^2/D-n. $$

The negative endpoint term is important for orders close to $D$. For the smaller divisors put $x=n/d$, $m=\lfloor x\rfloor$. From $0\le x^2-m^2\le 2x(1-1/d)$, the signed estimates yield

$$0.60792n^2-2(3.54)n-R\le Z\le0.607928n^2+2(3.08)n+R.$$

Thus $Z\ge0.607n^2$ and $Z+1\le2un^2$. In particular $T(n)\le \lfloor un^2\rfloor$ and $4T(n)\ge n^2$. For the region above the hyperbola, use the lower row estimate when the weight is positive, and the upper one when it is negative. The first term has no loss, which reduces $3.54$ to $2.54$ in the first contribution.

$$
\begin{aligned}
 Q(n,\lfloor un^2\rfloor)-FZ
 &\ge -0.73(2.54)n-1.05(3.54)n-14000-R \\
 &\ge -0.000315n^2.
\end{aligned}
$$

Since $(3\cdot0.33387-1)\cdot0.607-3\cdot0.000315=0.00003227$, we have $3Q(n,\lfloor un^2\rfloor)\ge Z+1=2T(n)$ for every $n\ge20000$. Each pair counted here contributes a short gap. This completes the proof.

## Strict growth for large orders

[Growth.lean](Growth.lean) gives a self-contained proof that $a(n-1)<a(n)$ at every order $n\ge10^{53}$. This is step R2.H2. Step R2.H1 is the comparison below that order. The very large threshold in H2 is part of the project's reduction, with no claim that it is optimal.

### Which pairs can change?

Write $A=T(n-1)$ and $L=\varphi(n)$, so $T(n)=A+L$. The loss is at most $L$, because a disappearing pair has $i+j=n$ and the map to its first coordinate is injective into the residues coprime to $n$. There are two types of gains.

* New pairs $(i,n)$ with $1\le i\le\lfloor0.30n\rfloor$ and $\gcd(i,n)=1$ contribute at least $0.30L-2\lfloor\sqrt n\rfloor-2$ in one orientation. The divisor formula for the coprime count costs at most one unit per divisor, and $n$ has at most $2\lfloor\sqrt n\rfloor$ divisors.
* Existing pairs with $0.31n\le i<0.55n$ and $A/i<j\le A/i+w$, where $w=20L/(11n)$, move from short to long. Indeed $A<ij<A+L$, $i<j<n$, and $i+j>n$. We show that the number of such coprime pairs exceeds $0.2L+2\lfloor\sqrt n\rfloor+2$.

Both types are counted again with their coordinates reversed. Together they give strictly more than $L$ gains.

For the coordinate bounds we use $0.303 n^2\le A$ and $T(n)\le 0.305 n^2$. The growth proof derives these independently of the size proof. The sum of $\mu(d)/d^2$ is $6/\pi^2$ with absolute tail at most $1/N$ beyond $N$. Replacing $\lfloor N/d\rfloor^2$ by $(N/d)^2$ in the primitive square costs at most $2N(1+\log N)$. This gives the two bounds from $N=n-1$ and $N=n$.

### A strip of width at most two

For each common divisor $d$, rescale both coordinates by $1/d$. Put $X=n/d$, $t=A/d^2$, $W=w/d$ and let $B_d$ be the number of integer points in this strip before testing coprimality. Each row contributes $\lfloor t/i+W\rfloor-\lfloor t/i\rfloor$. For any positive integer $R$ with $27R^3\le X$, the key estimate is

$$|B_d-0.24XW|\le R+2+40\frac XR(1+\log R).$$

Here is the argument behind `FareyGrowth.strip_estimate`.

1. At the first uncovered row $i$, choose a reduced $p/q$ with $1\le q\le R$ and $|qt/i^2-p|\le 1/R$ by Dirichlet approximation. For $f(i)=t/i^2$ and $i\le j$ in the strip, $3(j-i)/X\le f(i)-f(j)\le22(j-i)/X$. Hence $|qf(j)-p|\le 2/R$ on the next $q$ rows, and $1\le p\le4q$. The secant slope magnitude lies between $f(i)$ and $f(j)$. Thus $t/(i+h)$ differs from $t/i-ph/q$ by at most $2/R$ for $0\le h<q$.
2. On this complete block use the permutation $h\mapsto ph\bmod q$. For real $a,b$ it gives

   $$\sum_{h=0}^{q-1}\big(\lfloor a-ph/q\rfloor-\lfloor b-ph/q\rfloor\big)=\lfloor qa\rfloor-\lfloor qb\rfloor.$$

   Moving the endpoints outward or inward by $2/R$ bounds the deviation from $qW$ by $4q/R+1\le5$.
3. Give each row satisfying $|qf(j)-p|\le2/R$ weight $1/q$. Each complete block contributes at least one unit of weight. For fixed $p,q$, there are at most $1+4X/(3qR)\le2X/(qR)$ eligible rows by the lower bound on slope change. Summing over $1\le p\le4q$, $1\le q\le R$ gives total weight at most $8(X/R)(1+\log R)$. The final incomplete block costs at most $R$. Accounting for the two endpoints of the row interval costs at most $W\le2$.

### Summing the strip estimates

Write $s^{200}=n$, so $s\ge1.84$. Choose $D=\lfloor s^{107}\rfloor$ and $R=\lfloor s^{31}/3\rfloor$. The condition $27R^3\le n/d$ now holds for every $d\le D$.

For the small divisors the main term in the Möbius sum is at least $0.24nw\sum_{d\le D}\mu(d)/d^2\ge0.264L$. Its error is at most

$$D(R+2)+40(n/R)(1+\log R)(1+\log D)\le s^{138}+24640s^{173}.$$

Here $R\ge s^{31}/4$, $1+\log R\le7s^2$ and $1+\log D\le22s^2$ by $\log s\le0.2s^2$.

For $d>D$ the rescaled pairs $(r,k)$ belong to **disjoint sets** as $d$ varies. Indeed $A<d^2rk<A+L$ implies $n^2<4d^2rk\le(2drk)^2$. Increasing $d$ even by one raises the product by more than $n\ge L$. The total contribution from these divisors is therefore at most $(n/(D+1))^2\le s^{186}$.

To compare the combined error with $L$, observe that $(p/(p-1))^{100}\le p$ for primes $p\ge31$. The product of $p/(p-1)$ over the primes below 31 is less than seven. Consequently $(n/L)^{100}\le7^{100}n$, or $s^{198}\le7L$. Since $1.84^{25}>4\cdot10^6$ and $1.84^{12}>1500$, exact rational arithmetic gives

$$s^{138}+24640s^{173}+s^{186}+2s^{100}+2<0.064L.$$

The gains exceed the losses, proving strict growth in the claimed range.

## The comparison below $10^{53}$

Write $s=T(q-1)$ and $w=\varphi(q)$. A bound on the new pairs with one denominator $q$ leaves a simple target inside the square. For upper orders $q>160000$, it suffices to find at least $99w/500$ coprime pairs $i<j<q$ with $s\le ij<s+w$. The proof makes the boundary contribution strictly larger than $151w/500$ in each orientation. This is why the two weak inequalities below suffice for **strict** growth.

| Range | Argument | Status |
|---|---|---|
| $1\le q\le 160000$ | [Prefix.lean](Prefix.lean) checks a packed computation on 352 bands after a direct count through 128. | Lean, including all ten equalities |
| $160000<q<20000000$ with $w^3<100000q^2$ | [A direct count](Transitions/README.md#3-thin-strips-by-direct-arithmetic) keeps only odd first coordinates. The smallest surplus $500B_{\rm odd}-99w$ is 319,100 at $q=161700$. | 1,005,611 orders, two independent implementations |
| Other $160000<q<10^{53}$ | [The strip estimate](Transitions/README.md#4-a-uniform-estimate-for-the-other-strips) permits any $0.3037q^2\le s\le0.3041q^2$ and $\varphi(q)\le w\le q$ satisfying the wide-strip condition. | Geometry and 49 ranges with exact arithmetic |
| $q\ge10^{53}$ | [Growth.lean](Growth.lean) uses the estimates above. | Lean |

The names H1, H2 and H3 in [Steps.lean](Steps.lean) denote the first three rows of this table. [Bridge.lean](Bridge.lean) proves H1, then gives the finite comparison assuming H2 and H3. [Conclusion.lean](Conclusion.lean) records the exact remaining hypotheses for the original result and the list of equalities.

## Reproducing the checks

The numerical test needs Python 3.10 or newer and a C11 compiler.

```sh
python3 verify.py --out results
python3 verify.py --oeis
```

The first command works offline. The second compares the results with the [A262669 table](https://oeis.org/A262669/b262669.txt) and [A262670 table](https://oeis.org/A262670/b262670.txt). If you have those files locally, use `--cache DIRECTORY` to avoid a network request. The comparison covered all 5,001 and 105 entries respectively when these notes were prepared. The supplied [summary](summary.json) records the exact counts and SHA-256 digests.

* [certificate.c](certificate.c) regenerates the intervals and compares the direct Möbius count with the version that splits the divisor sum. The Python verifier compares each regenerated witness with the Lean source.
* [sweep.c](sweep.c) independently visits all ordered denominator pairs up to reflection. It tests coprimality by Euclid's algorithm and records each primitive pair's interval of validity in a difference array. It also checks the total gap count at every order against a totient computation. The Python verifier constructs and sorts rational fractions at 46 sample orders.
* [orders.csv.gz](orders.csv.gz) and [bands.csv.gz](bands.csv.gz) contain the two computations. The last column of the first file is the true margin $3c-2T$. In the second it is the lower bound $3Q(q,t)-2t$ for the entire band.

The [transition verification](Transitions/README.md#how-to-check-the-computation) needs Python 3.11 or newer. The first command checks the analytic estimates using the included tables. The second regenerates every table and compares two methods. It also recomputes all 160,001 values from order 0 to 160,000, including $a(160000)=2\,582\,481\,384$, and checks the overlap with the direct sweep.

```sh
python3 Transitions/verify.py
python3 Transitions/verify.py --mode audit --workers 3
```

The Lean files use the project's pinned Formal Conjectures checkout. After `tools/oma.sh setup` in the project, run the following command here.

```sh
python3 replay.py
```

If the repository lives elsewhere, set `OMA_REPO` to its absolute path. Alternatively set `FORMAL_CONJECTURES` to a configured checkout at commit `9097e2f90e66`. The script stages [the statement](Statement.lean) and [the first reduction](Reduction.lean) in a temporary directory, compiles the three submitted proofs, then checks the cutoff, the second reduction and the prefix proof. The final theorem `FareyTransition.conditional_result` explicitly assumes the two strip bounds. The project requires the name `OMA.solution` for each proof. The script assigns these declarations distinct names and renames shared namespaces to let Lean import the files together. It checks every listed theorem for dependencies beyond `propext`, `Classical.choice` and `Quot.sound`. The original statement file contains the upstream open conjecture. No checked result depends on its placeholder.

For a release check, run `sha256sum --check SHA256SUMS` from this directory. The manifest covers every supplied file except itself. The [Typst source](A262669.typ) uses Libertinus Serif, Adwaita Sans and DejaVu Sans Mono. To rebuild the PDF, run `typst compile A262669.typ`. Rebuilding may change its binary digest.

## Sources and credit

[NOELOO6](https://github.com/lefttosolve2/open-math-agents/pull/89779#issuecomment-7269442531) supplied the earlier mathematical proof of the original size claim. [Zinc-acetate](https://github.com/Zinc-acetate/open-math-agents/tree/6caefcf6a364b50b9422e8a887321f9f75529f57/research/oeis-a262669) described a computer-assisted treatment of monotonicity. The [later Lean archive](https://github.com/Zinc-acetate/open-math-agents/tree/5608c8fa9beec45ad120bbd75669a15818d42cf0/research/oeis-a262669) records earlier modular proofs of the size inequality and of strict growth from 52,500,000, together with work on the remaining comparisons. The present proofs independently cover three project targets. They do not establish priority for the underlying mathematical results or verify every calculation in those earlier sources.

The source files come from [Left to Solve](https://github.com/lefttosolve2/open-math-agents/tree/a3c97ee7bfb197209eb7c188426abeac6c09c656). Sudharsan Rajendiran supplied the statement. SaarShai supplied the [R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/169417). The formal correspondence between neighboring fractions and coprime denominator pairs is reused from [YevhenDiachenko0's proof](https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/oeis-a262669.R1.H1.lean). The finite proof adapts a telescoping argument from carterleffen. The large-order proof uses an integer version of a divisor identity from PrimordialAA. The growth proof uses the reciprocal-zeta calculation by ivillar, coprime counts by ppleskov and the divisor bound by bigdegenenergy. See the credit lines in the Lean source, [LICENSE](LICENSE) and [NOTICE](NOTICE).
