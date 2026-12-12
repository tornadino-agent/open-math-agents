#set document(title: "Farey gaps, the last equality and the cutoff at 245 • OEIS A262669", author: "tornadino-agent")
#let ink = rgb("#172c40")
#let teal = rgb("#08675d")
#let soft = rgb("#eaf5f1")
#let rule = rgb("#c5d5d4")
#let gray = rgb("#526574")
#let sans = "Adwaita Sans"
#let linktext(url, body) = link(url, text(fill:teal, weight:"semibold",body))
#let label(body) = text(font:sans, size:8.6pt, weight:"bold", tracking:0.6pt, body)
#let code(body) = text(font:"DejaVu Sans Mono",size:9pt,fill:teal,body)
#let title(body) = block(above:0pt,below:12pt)[#text(font:"Libertinus Serif",size:25pt,weight:"bold",fill:ink, body)]
#let sub(body) = block(above:15pt,below:7pt)[#text(font:sans,size:13.0pt,weight:"bold",fill:teal, body)]
#let note(body) = block(width:100%,fill:soft,stroke:(left:2pt+teal),inset:(x:11pt,y:9pt),above:10pt,below:10pt,body)
#let tab(cols, ..cells) = {
  set text(font:sans, size:10pt, weight:"regular")
  set par(leading:0.48em)
  show table.cell.where(y:0): set text(weight:"bold",fill:white)
  show table.cell.where(x:0): set text(weight:"semibold")
  table(columns:cols,align:(left,)+(right,)*(cols.len()-1),stroke:none,
    inset:(x:6pt,y:5.7pt),
    fill:(_,y)=>if y==0 {ink} else if calc.odd(y){rgb("#f0f5f6")} else {white},
    ..cells)
}
#set page(paper:"a4",margin:(x:20mm,top:25mm,bottom:22mm),
 header:context [
   #text(fill:teal)[#label[OEIS A262669]]#h(1fr)#text(fill:gray)[#label[FAREY GAPS]]
   #v(3pt)#line(length:100%,stroke:0.55pt+rule)
 ],
 footer:context [
   #line(length:100%,stroke:0.55pt+rule)
   #v(1pt)#text(font:sans,fill:gray,size:8.6pt)[Proof and verification notes / December 2026 #h(1fr) #counter(page).display("1") #h(1.5pt) / #h(1.5pt) #counter(page).final().first()]
 ])
#set text(size:12.45pt, font:"Libertinus Serif",fill:ink, lang:"en")
#set par(leading:0.65em,spacing:0.88em,justify:false)
#show math.equation.where(block:true): set block(above:7pt,below:7pt)
#show math.equation: set text(size:1em)

#title[Farey gaps and the cutoff at 245]
The Farey sequence of order $n$ lists the reduced fractions in $[0,1]$ with denominator at most $n$, in increasing order. The gaps between consecutive terms sum to 1. If there are $T$ gaps, their mean length is $1/T$.

#note[
*The exact cutoff.* For every order $n >= 246$, at most one third of the gaps are at least as long as the mean. At order 245 the bound fails by four in the count below.
]

Write $a$, $e$ and $c$ for the numbers of gaps longer than, equal to and shorter than the mean. The bound is $3(a+e) <= T$, equivalent to $2a+2e <= c$. This implies the conjectured inequality $2a+e <= c$. The count $a(n)$ never decreases. A computer-assisted proof puts its last equality at $59 arrow.r 60$. Two estimates still need Lean proofs.

#sub[An example at order 5]
#let rust = rgb("#a44721")
#let blue = rgb("#48749a")
#block(width:100%,height:45pt,inset:(x:8pt,y:1pt),above:1pt,below:1pt)[
 #let points = (0,1/5,1/4,1/3,2/5,1/2,3/5,2/3,3/4,4/5,1)
 #let tags = ([$0$],[$1/5$],[$1/4$],[$1/3$],[$2/5$],[$1/2$],[$3/5$],[$2/3$],[$3/4$],[$4/5$],[$1$])
 #for i in range(10) {
    let color = if i in (0,9) {rust} else if i in (4,5) {teal} else {blue}
    place(top+left,dx:points.at(i)*100%,dy:7pt,line(length:(points.at(i+1)-points.at(i))*100%,stroke:4.5pt+color))
 }
 #for (i,x) in points.enumerate() {
    place(top+left, dx:x*100%,dy:1.2pt, line(end:(0pt,12pt),stroke:0.9pt+ink))
    place(top+left, dx:x*100%-10pt,dy:17pt,box(width:20pt,align(center,text(size:10.8pt,tags.at(i)))))
 }
]
#text(size:10pt,font:sans)[The mean is $1/10$. There are #text(fill:rust,weight:"bold")[2 longer gaps], #text(fill:teal,weight:"bold")[2 ties] and #text(fill:blue,weight:"bold")[6 shorter gaps].]

#sub[What changes at order 246]
#tab((49pt,1.3fr,1.1fr,0.82fr,1.15fr,0.95fr),
 [Order], [All $T$], [Long $a$], [Ties $e$], [Short $c$], [Margin],
 [245], [18,344], [6,116], [0], [12,228], [−4],
 [246], [18,424], [6,130], [0], [12,294], [+34],
 [247], [18,640], [6,194], [2], [12,444], [+52],
 [4,830], [7,091,370], [2,353,462], [18], [4,737,890], [+30,930],
 [19,999], [121,582,396], [40,350,318], [0], [81,232,078], [+531,442])
#text(size:9.6pt,fill:gray)[The margin is $T-3(a+e)=3c-2T$. With no ties at order 245, both inequalities fail there.]

#sub[From gaps to lattice points]
Two consecutive Farey fractions have coprime denominators $i,j <= n$ with $i+j>n$. Their gap is $1/(i j)$. Each such ordered pair of denominators occurs exactly once. This correspondence turns comparisons of rational gaps into integer product tests.

Let $Q(n,t)$ count the ordered coprime pairs in $[1,n]^2$ satisfying $i j>t$. The total number of gaps is $T(n)=sum_(d=1)^n phi(d)$. The two triangles of coprime pairs on either side of the diagonal each contain $T(n)$ points when the diagonal is included. Only $(1,1)$ is counted twice, so
$ Q(n,0)+1=2T(n). $

#text(size:10pt,fill:gray)[The longer gaps follow the values and program of #linktext("https://oeis.org/A262669")[OEIS A262669]. The ties follow #linktext("https://oeis.org/A262670")[A262670]. The formal statement in Left to Solve specifies this convention.]

#pagebreak()
#title[Checking 19,754 orders in 4,989 bands]
For a band $q <= n <= r$, one integer $t$ certifies the claim if
$ Q(r,0)+1 <= 2t, quad r^2 <= 4t, quad 2t <= 3Q(q,t). $
The first test gives $T(n) <= T(r) <= t$. Every pair counted by $Q(q,t)$ satisfies $(i+j)^2 >= 4i j > 4t >= r^2$. The pair therefore occurs at every order in the band, with gap strictly below the mean. It follows that
$ 3c(n) >= 3Q(q,t) >= 2t >= 2T(n). $

#note[
At orders 7,406 through 7,410, choose $t=16 thin 690 thin 716$. There are $11 thin 127 thin 144$ qualifying pairs, giving $3Q(q,t)=2t$ exactly. The true margin at each order exceeds 72,000. The band proof uses only pairs that work for the whole interval.
]

#sub[Counting the pairs exactly]
Let $B(m,u)$ count all positive pairs $i,j <= m$ with $i j>u$, including pairs with a common factor. Put $b=floor(sqrt(u)) <= m$. By symmetry about the diagonal,
$ B(m,u)=m^2-b^2-2 sum_(i=b+1)^m floor(u/i). $
For each possible greatest common divisor $g$, the sum of the Möbius weights over its divisors is 1 if $g=1$ and 0 otherwise. Applying this identity gives
$ Q(n,t)=sum_(d=1)^n mu(d) B(floor(n/d),floor(t/d^2)). $

For small $d$, the checker multiplies one integer by a row of reciprocals in base $2^60$. Column $i$ contains $ceil(2^44/i)$. Lean proves the visible bits after multiplication give the exact quotients, with no interference between columns.

#sub[Why the rounding is exact]
In the sum, $u < i^2$ and $i <= 20000$. Thus $u i < 2^44$. Write $u=i h + r$ with $0 <= r < i$. Rounding the reciprocal upward changes $u/i$ by at most $u/2^44 < 1/i$, which cannot bridge the distance from $r/i$ to 1. Each quotient therefore stays equal to $h$. The proof also shows that reduction modulo $2^60 - 1$ adds the extracted quotients without wraparound.

#sub[Reversing the remaining sum]
For large $d$, the remaining pairs lie in a small square. Reversing the sums makes each pair contribute a single interval of divisor weights. Subtracting two cumulative sums then suffices.

#sub[Independent verification]
A separate program visits every denominator pair up to reflection and records which orders contain it. Its counts agree with all 5,001 published longer-gap values and all 105 published tie counts. Directly sorting fractions checks 46 sample orders.

#pagebreak()
#title[One threshold for all larger orders]
For $n>=20000$ we replace the list of bands with a fixed fraction $u=0.30412$ of $n^2$. The key facts are $T(n) <= u n^2$ and $3Q(n,floor(u n^2)) >= 2 T(n)$. Every pair counted by $Q$ gives a short gap, just as on page 2.

#sub[How much of the square survives?]
#grid(columns:(154pt,1fr),gutter:16pt,
 box(width:154pt,height:141pt)[
  #let L=116pt
  #let u=0.30412
  #let pt(x,y)=(14pt+x*L,7pt+(1-y)*L)
  #let arc = range(161).map(k=>{
    let x = u+(1-u)*k/160
    pt(x,u/x)
  })
  #place(top+left,polygon(fill:soft, ..arc, pt(1,1)))
  #place(top+left,polygon(stroke:0.65pt+gray,pt(0,0),pt(1,0),pt(1,1),pt(0,1)))
  #place(top+left,dx:14pt,dy:123pt,line(end:(116pt,-116pt),stroke:(dash:"dashed",paint:rule,thickness:0.7pt)))
  #for i in range(160) {
    let a=arc.at(i)
    let b=arc.at(i+1)
    place(top+left,dx:a.at(0),dy:a.at(1),line(end:(b.at(0)-a.at(0),b.at(1)-a.at(1)),stroke:(thickness:1.55pt,paint:teal,cap:"round")))
  }
  #place(top+left,dx:5pt,dy:123pt,text(size:9pt)[$0$])
  #place(top+left,dx:5pt,dy:3pt,text(size:9pt)[$1$])
  #place(top+left,dx:128pt,dy:126pt,text(size:9pt)[$1$])
  #place(top+left,dx:87pt,dy:26pt,text(size:11pt,fill:teal)[$x y > u$])
  #place(top+left,dx:34pt,dy:85pt,text(size:11pt,fill:gray)[$x y <= u$])
 ],
 [
  In a unit square the region above $x y=u$ has area
  $ F=integral_u^1 (1-u/x) dif x=1-u+u log u. $
  A rational lower bound on $exp(1.19034)$ from the first twelve Taylor terms gives $log u >= -1.19034$. In particular,
  $ F >= 0.33387, quad -2u log u <= 0.73. $
  The excess over $1/3$ is small. A proof needs to keep the losses from rounding and coprimality within that excess.
 ])

#sub[Two bounds for whole rows]
Write $V(m,w)$ for the number of positive integer points $i,j <= m$ with $i j>w$. For $m=floor(x)>=1$ the proof gives
#note[$ F m^2 - 0.73 x <= V(m,u x^2) <= F m^2 + 1.05 x + 2. $
The lower bound improves to $F m^2$ when $x$ is an integer.]

To see the source of the constants, put $k=floor(u m)+1$, $delta=k-u m$ and $S=sum_(i=k+1)^m 1/i$. Integrating $1/x$ gives the upper estimate on $S$. The trapezoid rule for this convex function gives the lower one.
$ log(m/k) + 1/2 (1/m-1/k) <= S <= log(m/k). $

*Lower estimate.* Keep a fraction $delta$ of row $k$ and all subsequent rows. The number in each row is at least $m-w/i$. Since $delta/k+S<=-log u$, this gives $V(m,w)>=(1-u)m^2+w log u$. Substitute $w=u x^2$ and use $x^2-m^2<=2x$.

*Upper estimate.* Reduce the threshold to $u m^2$. The rows below $k$ are empty. Allowing one rounding unit per remaining row gives
$ V(m,u m^2)<=(m+1)(m-k+1)-u m^2 (1/k+S). $
Use the lower bound on $S$ and $log(k/(u m)) <= delta/(u m)$. The excess over $F m^2$ is at most $3/2 (1-u)m+1+delta(m/(2k)-1)$, as required since $k>=m/4$.

#pagebreak()
#title[Keeping the signed errors small]
Put $D=20000$, $Z=Q(n,0)=2T(n)-1$ and $Q_*=Q(n,floor(u n^2))$. For each divisor $d$, take $x=n/d$ and $m=floor(x)$. The two counts use the same Möbius weights,
$ Z=sum_(d=1)^n mu(d) m^2, quad Q_*=sum_(d=1)^n mu(d) V(m,u x^2). $
A lower bound on $Q_*-F Z$ uses the lower row estimate when $mu(d)=1$ and the upper one when $mu(d)=-1$.

#sub[The first 20,000 weights]
Put $P_d=max(0,mu(d))$ and $N_d=max(0,-mu(d))$. The kernel verifies these bounds by summing integer approximations to the reciprocals at scale $10^12$. The rounding error per sign and per sum is at most $D/10^12$.
#tab((1.45fr,1fr),
 [Sum for $1 <= d <= D$],[Certified range or upper bound],
 [$sum mu(d)/d^2$],[$0.60792$ to $0.607928$],
 [$sum P_d/d$ and $sum N_d/d$],[$3.54$ each],
 [$sum N_d (1/d-1/d^2)$],[$3.08$],
 [$sum N_d$],[$7000$])

#sub[The rest of the sum]
For $d>D$ each absolute contribution to $Z$ or $Q_*-F Z$ is at most $(n/d)^2$. Replacing $1/d^2$ by $1/(d(d-1))$ makes the sum telescope, with total error bounded by $R=n^2/D-n$. The subtraction of $n$ matters near the cutoff.

Using $0<=x^2-m^2<=2x(1-1/d)$ at smaller $d$ gives
$ 0.60792 n^2-7.08 n-R <= Z <= 0.607928 n^2+6.16 n+R. $
In particular, $Z>=0.607 n^2$ and $Z+1<=2 u n^2$. The first divisor incurs no loss in the lower row estimate. This reduces $3.54$ to $2.54$ in the first term.
$ Q_*-F Z &>= -0.73 (2.54)n -1.05 (3.54)n -14000 -R \
            &>= -0.000315 n^2. $

#note[
*The final margin.* Since $F>=0.33387$ and $Z>=0.607n^2$,
$ 3Q_*-Z >= ((3 dot 0.33387-1) dot 0.607 - 3 dot 0.000315)n^2
  = 0.00003227 n^2 > 1. $
Thus $3Q_* >= Z+1=2T(n)$. This proves the claimed one-third bound for all remaining orders.
]
#text(size:10pt,fill:gray)[The two Lean proofs are in #linktext("https://github.com/lefttosolve2/open-math-agents/pull/276052")[Left to Solve PR 276052]. A separate calculation in #code("AllOrders.lean") proves the values at 245 and the exact cutoff.]

#pagebreak()
#title[When does the long-gap count rise?]
Moving from order $n-1$ to $n$ adds $L=phi(n)$ fractions to the sequence. Write $A=T(n-1)$, so the new product threshold is $A+L$. The threshold increases and some gaps split. Both effects matter.

#sub[An example from order 119 to order 120]
At $n=120$ the threshold rises from 4,354 to 4,386. The table counts the changes to the number of long gaps. A denominator pair and its reversal are distinct.
#tab((2.2fr,0.85fr,0.65fr),
 [Source of change], [Pairs], [Effect],
 [Old gaps split by the 32 new fractions],[$32$],[−32],
 [New long gaps with a denominator of 120],[$2 times 9$],[+18],
 [Existing gaps that become long],[$2 times 12$],[+24],
 [Total change from 1,440 to 1,450],[],[+10])

#sub[Counting gains at very large orders]
For $n>=10^53$ the estimates for the primitive square give $0.303 n^2 <= A$ and $A+L <= 0.305 n^2$. There are at most $L$ lost pairs on the line $i+j=n$. Each orientation of the boundary contributes at least $0.30 L-2 floor(sqrt(n))-2$ new long gaps. This follows by counting integers up to $floor(0.30 n)$ coprime to $n$, with at most one unit of error per divisor.

#note[
*The decisive gains.* Put $w=20L/(11n)$. Use only coprime pairs inside
$ 0.31 n <= i < 0.55 n, quad A/i < j <= A/i+w. $
Every such pair has $i<j<n$, $i+j>n$ and $A<i j<A+L$. The old gap was short and the new threshold makes it long. No pair lies on the new boundary.
]

#sub[Why large divisors cost little]
For a common divisor $d$, divide both coordinates by $d$. The resulting coordinates $r,s$ satisfy $A<d^2 r s<A+L$. If another larger divisor produced the same coordinates, the next product would already be too large, because
$ n^2 < 4d^2 r s <= (2d r s)^2, quad (d+1)^2 r s-d^2 r s>n>=L. $
Consequently every rescaled pair occurs at most once among all $d>D$. The total contribution from these divisors is at most $(n/(D+1))^2$.

#sub[What the count must beat]
The remaining estimate gives more than $0.2 L + 2 floor(sqrt(n)) + 2$ coprime pairs in the displayed strip, in one orientation. Adding the boundary and then both orientations produces more than $L$ gains. This proves strict growth.

#pagebreak()
#title[A uniform bound for the thin strip]
At scale $d$ put $X=n/d$, $t=A/d^2$, $W=w/d$. Let $B_d$ count every integer point of the rescaled strip before testing coprimality. Each row contributes $floor(t/i+W)-floor(t/i)$. If $27 R^3<=X$ and $R$ is a positive integer, then
#note[$ abs(B_d-0.24 X W) <= R+2+40 X/R (1+log R). $]

#sub[Control the errors in whole blocks]
At the first row $i$ choose a reduced $p/q$ with $1<=q<=R$ and $abs(q t/i^2-p)<=1/R$ by Dirichlet approximation. The slope magnitude $t/i^2$ changes by at most $22/X$ per row. Over the next $q$ rows, the line $t/i-p h/q$ therefore approximates $t/(i+h)$ to within $2/R$.

The residues of $p h$ modulo $q$ run through all residue classes. For real $a,b$,
$ sum_(h=0)^(q-1) (floor(a-p h/q)-floor(b-p h/q)) = floor(q a)-floor(q b). $
Apply this with the two endpoints moved outward and inward by $2/R$. The total rounding error on a full block is at most $4q/R+1<=5$.

Each of its rows satisfies $abs(q t/i^2-p)<=2/R$. Give each such row weight $1/q$. Since the slope magnitude falls by at least $3/X$ per row, at most $2X/(q R)$ rows qualify for a fixed $p,q$. Sum over $1<=p<=4q$ and $q<=R$. Every full block accounts for a unit of weight. The last partial block costs at most $R$, and changing the number of rows to $0.24X$ costs at most 2.

#sub[Choosing the scales]
Write $s^200=n$ with $s>=1.84$, $D=floor(s^107)$ and $R=floor(s^31/3)$. For $d<=D$, the signed main term after summing the strip counts is at least
$ 0.24 n w sum_(d<=D) mu(d)/d^2 >= 0.264 L. $
The combined losses from the small divisors, the large divisors and the boundary are at most $s^138+24640s^173+s^186+2s^100+2$. This is less than $0.064L$ using $7L>=s^198$. See #linktext("https://github.com/lefttosolve2/open-math-agents/pull/276277")[PR 276277] for the full proof.

#note[*Scope.* The bound for the proportion of gaps holds at every order $n>245$. This growth proof covers $n>=10^53$. For smaller orders the next pages combine a Lean proof through 160,000 with a geometric estimate and exact arithmetic.]

#text(size:9.6pt,fill:gray)[NOELOO6 gave an earlier #linktext("https://github.com/lefttosolve2/open-math-agents/pull/89779#issuecomment-7269442531")[size proof]. #linktext("https://github.com/Zinc-acetate/open-math-agents/tree/5608c8fa9beec45ad120bbd75669a15818d42cf0/research/oeis-a262669")[Zinc-acetate] recorded earlier mathematical and modular Lean work. The accompanying guide credits the reused lemmas and explains how to replay the checks.]

#pagebreak()
#title[Ten steps with no change]
Write $q$ for the new order, $s=T(q-1)$, $w=phi(q)$ and $t=s+w$. We want to know when $a(q)$ can equal $a(q-1)$. For the first 160,000 comparisons a direct Lean proof gives the complete answer.
#note[
*All equalities in this range.* With $n=q-1$, the equation $a(n)=a(n+1)$ holds precisely for
$ n in {0, 1, 3, 4, 8, 12, 17, 23, 41, 59}. $
The argument on the next four pages excludes any further equalities below $10^53$. Pages 5–6 cover every larger order.
]
#tab((0.9fr,1.3fr,1.3fr,1.15fr),
 [Order $q$], [Gaps $T(q)$], [Long $a(q)$], [Change],
 [59],[1,086],[360],[+16],
 [60],[1,102],[360],[0],
 [61],[1,162],[388],[+28],
 [100,000],[3,039,650,754],[1,008,785,592],[+13,210],
 [160,000],[7,781,474,124],[2,582,481,384],[+21,410])
#text(size:9.6pt,fill:gray)[These counts come from a separate enumeration of the primitive pairs. The Lean proof checks the comparisons using only a subset of the new pairs.]

#sub[Which gains are sufficient?]
If $4s>q^2$ and $t<=q^2$, the $w$ lost pairs with $i+j=q$ were all long. Let $E$ count $j$ coprime to $q$ with $1<=j$ and $q j<t$. Let $B$ count coprime pairs with
$ 1<=i<j<q, quad s<=i j<t. $
For the latter pairs, $(i+j)^2>=4s>q^2$ ensures they were already neighbors. Adding both orientations of each type gives $a(q)-a(q-1)=2(B+E)-w$.

#sub[The first 160,000 comparisons]
Check orders up to 128 directly. Then share the computation across 352 bands of orders. Choose rows $l<i<=r$ with $t<=(l+1)q$ and $r^2<s$. Once $l>=3000$ only odd rows are needed. Subtract the counts with any small common prime, then bound every divisor above $D$ together by $floor(r/(D+1)) floor(q/(D+1))$ using disjointness from page 5.

For common divisor $d$, the row $i=d x$ contributes a difference of quotients with denominator $m=d^2x$. Pack $ceil(2^72/m)$ in 96-bit columns. One integer multiplication by $s-1$ or $t-1$ gives all quotients after shifting by 72 bits. Lean checks the rounding and the absence of carries, then sums the 24-bit entries modulo $2^48-1$.


#pagebreak()
#title[The boundary supplies most of the gains]
Fix $160000<q<10^53$. A large part of the proof for this interval fits in Lean without evaluating a single large Farey sequence. The key is to retain the factor $phi(q)$ in the estimates.

#sub[Locate the product interval]
For $m_d=floor(n/d)$ the divisor identity for the totient gives
$ 2T(n)=sum_(d<=n) mu(d) (m_d^2+m_d). $
For $x=n/d$, the error $abs(m_d^2+m_d-x^2)$ is at most $x$. Summing these errors and using $sum_(d>=1) mu(d)/d^2=6/pi^2$ with absolute tail at most $1/n$ gives
$ abs(2T(n)-6n^2/pi^2) <= n (2+log n). $
At $n=q-1$ this puts $s$ between $0.3037q^2$ and $0.3041q^2$.

#sub[Count the coprime residues]
Put $m=floor((t-1)/q)$. By inclusion and exclusion, $E>=m w/q-2^(omega(q)-1)$, where $omega(q)$ counts the distinct prime divisors. Only the positive Möbius terms can lose a unit through rounding. They are half of the nonzero terms.

For each prime factor $p$ of $q$ consider $16p^3/(p-1)^4$. This is at most one for $p>=23$. The product over primes up to 19 is below $27^4$. Consequently
$ (2^omega(q) q/w)^4 <= 27^4 q, quad 8000 dot 2^omega(q) <= 27w. $
Since $160000m>=48591q$, the resulting bound is $160000E >= 48321w$.
#note[
*Only one interior count remains.* In each orientation $E>0.302w$. Thus $500B>=99w$ implies $2(B+E)>w$. This strict inequality is the conclusion of the Lean reduction, conditional on the next two counts.
]

#sub[The sparse case]
When $q<20000000$ and $w^3<100000q^2$, retain only odd rows $0.305q<=i<=0.525q$. Count coprime $j$ from $ceil(s/i)$ to $floor((t-1)/i)$. All such $j$ satisfy $i<j<q$. Two implementations check 1,005,611 orders. The smallest value of $500B_("odd")-99w$ is *319,100*. At that order, $q=161700$, $w=33600$ and $B_("odd")=7291$. The target of $ceil(99w/500)$ is 6,653 pairs.

#text(size:9.6pt,fill:gray)[One program tests divisibility by the prime factors of the row index. The other computes the gcd of each candidate pair and derives the totients from their divisor sums.]


#pagebreak()
#title[Count on integer lines]
In the other cases take $R=sqrt(s)$ and retain $0.552R<x<=R$, $s<=x y<s+w$. This forces $y>=x$ and $y<q$ since $0.551q<R<0.5515q$. No diagonal point here is primitive. Work on one subinterval $a R<x<=c R$ at a time.

Choose coprime $h,k$ so $h/k$ is close to the magnitude of the slope. Take integers $u,v$ with $h v-k u=1$. Then $ell=h x+k y$ and $z=u x+v y$ preserve area and the integer lattice. Coprimality is unchanged. At each level $ell$, lengths in $z$ equal lengths in $x$ divided by $k$.

#sub[How a single slice splits]
#grid(columns:(248pt,1fr),gutter:16pt,align:horizon,
 [
  #block(width:245pt,height:132pt)[
   #let g(x,j) = 3*x+2*(1+j*0.04)/x
   #let pt(x,y) = (18pt+532pt*(x - 0.6),7pt+(5.30 - y)*245pt)
   #let arc(j)=range(121).map(l=>{
      let x=0.6+0.4*l/120
      pt(x,g(x,j))
   })
   #let low=arc(0)
   #let high=arc(1)
   #place(top+left,polygon(fill:soft, ..low,..high.rev()))
   #for t in (low,high) {
     for i in range(120) {
        let p=t.at(i)
        let r=t.at(i+1)
        place(top+left,dx:p.at(0),dy:p.at(1),line(end:(r.at(0)-p.at(0),r.at(1)-p.at(1)),stroke:(thickness:1.2pt,paint:teal,cap:"round")))
     }
   }
   #for (l,col) in ((4.960,blue),(5.045,rust)) {
     let z=pt(0.6,l)
     place(top+left,dx:18pt,dy:z.at(1),line(length:212.8pt,stroke:(dash:"dashed",paint:rule,thickness:0.7pt)))
     for i in range(500) {
        let x=0.6+0.4*(i+0.5)/500
        if g(x,0) <= l and l < g(x,1) {
          place(top+left,dx:18pt+212.8pt*i/500,dy:z.at(1),line(length:0.51pt,stroke:3pt+col))
        }
     }
   }
   #place(top+left,dx:15pt,dy:113pt,line(length:219pt,stroke:0.6pt+gray))
   #place(top+left,dx:15pt,dy:1pt,line(end:(0pt,112pt),stroke:0.6pt+gray))
   #place(top+left,dx:-3pt,dy:1pt,text(size:9.4pt)[$ell/R$])
   #place(top+left,dx:12pt,dy:116pt,text(size:9.4pt)[$0.6$])
   #place(top+left,dx:117pt,dy:116pt,text(size:9.4pt)[$x/R$])
   #place(top+left,dx:228pt,dy:116pt,text(size:9.4pt)[$1$])
  ]
 ],[
   #set text(size:11pt)
   The curves are $g_j(x)=h x+k(s+j w)/x$ for $j=0,1$. Each level keeps the part between the curves.

   #text(fill:blue,weight:"bold")[One interval] below the upper tangency becomes #text(fill:rust,weight:"bold")[two intervals] above it. This example uses $h/k=3/2$ and an exaggerated $w/s=0.04$.
 ])
#sub[The width and the endpoints]
Let $F(ell)$ be the total length in $z$. Its integral is $w log(c/a)$. Below the upper tangency $F$ increases. Above it each branch is clipped to the chart, with unclipped length
$ (sqrt(ell^2-4h k s)-sqrt(ell^2-4h k(s+w)))/(2h k). $
This decreases from $sqrt(w/(h k))$. Both endpoints $p,r$ move in the same direction. Clipping leaves the positive part of $min((c-a)R, r-p, c R-p,r-a R)$. Each term is monotone, so every positive superlevel set is an interval. The increase before the split equals the sum of the initial branch lengths. Thus $"TV"(F)<=4sqrt(w/(h k))$.

Project each vertical side and each monotone arc onto the level axis. At most six closed intervals cover all component endpoints, with multiplicity at tangencies. The curves differ by $k w/x$, which decreases across the interval. Its variation is $k w/(a R)-k w/(c R)$. The two sides together add $k w/(a R)+k w/(c R)$.
#note[*Endpoint cost.* The total projected length is at most $2("TV"(g_0)+k w/(a R))$. A component of positive length has two ends. Sum the weights over the projected intervals, counting both sides of any point removed at tangency, then divide by two.]


#pagebreak()
#title[How much can rounding cost?]
At level $ell$ take weights $v_ell,d_ell>=0$ so any interval of length $L$ in the $z$ coordinate contains at least $v_ell L-d_ell$ integers coprime to $ell$. We want the following one-sided bounds for every real interval $I$ in the relevant range.
$ sum_(ell in I) v_ell >= alpha abs(I)-Delta, quad sum_(ell in I)d_ell <= C abs(I)+Gamma. $

#sub[Start with a short period]
For a nonnegative periodic weight $f$, let $D(f)$ be the range of its centered partial sums over a period, plus its mean. A consecutive block has error bounded by the range. Passing to real intervals can cost one further mean.

Put $b=gcd(ell,210)$ and $f_b(z)=[gcd(z,b)=1]$. Its mean is $V=phi(b)/b$. Removing all other prime divisors by a union bound gives
$ v_ell=max(0,V-sum_(p divides ell, p>7) 1/p), quad d_ell=D(f_b)+ #h(1pt) abs({p>7 : p divides ell}). $
Here $p$ runs over primes. For $ell<=4 thin 608 thin 000 thin 000$ round $V$ down and each reciprocal up in millionths. This weakens the lower bound. On a list of increments $x_i$, the recurrence $y_i=max(0,y_(i-1)+x_i)$ with $y_0=0$ computes the largest suffix sum ending at each point, allowing the empty suffix.
#tab((1.37fr,0.93fr,1.05fr,0.9fr),
 [Increment], [Block max.], [End level], [Allowance],
 [$590000-10^6 v_ell$],[771,484],[1,313,987,886],[1,361,484],
 [$210d_ell-840$],[2,246],[3,271,838,405],[3,086])
#text(size:9.6pt,fill:gray)[The last column adds the slope for real endpoints. Two segmented sieves give the same maxima and end levels. The second uses prefix minima and a different factorization method.]

#note[After rescaling, these checks give $alpha=0.590$, $Delta=1.362$, $C=4$ and $Gamma=14.7$. Choosing slopes with a little slack keeps the interval errors small.]

#sub[Going beyond the table]
For levels up to $X$, let $r(X,Y)$ be the most distinct primes above $Y$ whose product is at most $X$. Compute it by multiplying the smallest eligible primes. For each prime up to $Y$ the number of multiples in an interval differs from its length divided by $p$ by at most one. Bound the remaining reciprocal sum by $r(X,Y)/Y$ per level.

Use a separate cutoff $P$ for costs, adding $r(X,P)$ per level. Include each tail in the interval error too, since an interval of length $L$ may contain $L+1$ integers. The verification guide gives all four resulting constants.


#pagebreak()
#title[Forty-nine ranges cover the gap]
The interval bounds turn widths into counts. At each height, apply the lower bound on $v_ell$ to the intervals where $F$ exceeds that height. Integrating gives
$ sum_ell v_ell F(ell) >= alpha integral F - Delta/2 "TV"(F). $
For a polygonal graph the integral of the number of positive components is half its variation. Every segment contributes its vertical change to the count of endpoints. Interpolating $F$ on finer partitions gives the general case.

#sub[One explicit inequality]
For one chart put $G(x)=h x+k/x$. Its minimum is $2sqrt(h k)$, hence $"TV"(g_0)<=R[G(a)+G(c)-4sqrt(h k)]$. Weight the projected endpoints on page 9 with the upper bound for $d_ell$. Sum over the $m$ charts, writing
$ V=sum [G(a)+G(c)-4sqrt(h k)], quad J=sum k/a, quad M=sum 1/sqrt(h k). $
On a range $N<=q<=U$ take $w>=rho q$. Since $log(125/69)>0.594$, we obtain
#note[$ B/w >= 0.594 alpha - (2 Delta M)/sqrt(rho N) - C((0.552V)/rho + J/(0.551N)) - (3Gamma m)/(rho N). $]

#sub[Checking the constants]
Use all reduced slopes from 1 to 4 with denominator at most $K$. Put chart boundaries at the reciprocal square roots of successive mediants, rounding down to $10^(-18)$. Truncate at $0.552$. All chosen slopes are at most $3.5$, so $3K U$ bounds the integer levels. For the first 44 ranges this permits the sieve on page 10. The five further ranges use the analytic estimates.
#tab((1.05fr,1.05fr,0.54fr,0.58fr,0.57fr,1.22fr),
 [Start $N$],[End $U+1$],[$K$],[$P$],[$Y$],[Margin],
 [80 million],[128 million],[43],[103],[480],[0.003695901],
 [128 million],[223 million],[60],[127],[550],[0.014248774],
 [223 million],[$10^9$],[70],[113],[480],[0.016920905],
 [$10^9$],[$10^14$],[112],[150],[700],[0.033754494],
 [$10^14$],[$10^53$],[288],[120],[1,200],[0.063053465])
#text(size:9.6pt,fill:gray)[The end is exclusive. The margin is a lower bound for $B/w-99/500$. All roundings favor the smaller count.]

For $q<20000000$ use $rho^3 U<=100000$ and $w^3>=100000q^2$. Thereafter use the product of $1-1/p$ over the smallest $r(U,1)$ primes. Every range has positive margin. The sparse count and this estimate prove the strict inequalities needed on page 8.


#pagebreak()
#title[What has been verified]
#note[
*The two conclusions.* At every order $n>=246$, at most one third of the gaps are at least as long as the mean. This fails at 245. The count of gaps strictly longer than the mean never decreases. Its last equality is $a(59)=a(60)=360$.
]

#sub[The Lean proofs]
The proportion bound holds unconditionally in Lean. So do the first 160,000 comparisons and all comparisons starting at upper order $10^53$. Each result uses only the standard axioms of propositional extensionality, classical choice and quotient soundness.

#tab((1.13fr,1.48fr,0.93fr),
 [Project step], [Claim], [Source],
 [R2.H3 and H4],[Size from 246 on],[#linktext("https://github.com/lefttosolve2/open-math-agents/pull/276052")[PR 276052]],
 [R2.H2],[Growth at $q>=10^53$],[#linktext("https://github.com/lefttosolve2/open-math-agents/pull/276277")[PR 276277]],
 [R2.H1.R1],[Middle reduction],[#linktext("https://github.com/lefttosolve2/open-math-agents/pull/276882")[PR 276882]],
 [R2.H1.R1.H1],[Through 160,000],[#code[Prefix.lean]])

The reduction proves the totient and boundary estimates on page 8. The local proof of its first hypothesis is included in the archive. The other two hypotheses are the sparse count on page 8 and the uniform strip estimate on pages 9–11. Their computer-assisted proofs still need to be written in Lean. The statement in #code[Conclusion.lean] names both assumptions explicitly.

#sub[Reproducing the calculations]
The archive contains the complete derivation, sources and checksums. From its top directory, use Python 3.11 or later and a C compiler supporting 128-bit multiplication. The last command requires the project’s pinned Lean environment.
#block(width:100%,inset:10pt,fill:rgb("#f0f5f6"))[
 #set par(leading:0.36em)
 #code[python3 verify.py] \
 #code[python3 Transitions/verify.py] \
 #code[python3 Transitions/verify.py --mode audit --workers 3] \
 #code[python3 replay.py]
]
The first command regenerates the size certificates. The second checks the 49 bounds and supplied summaries. The full audit recomputes every order in the prefix and compares independent implementations of both large enumerations.

#sub[Earlier contributions]
#text(size:10.8pt)[YevhenDiachenko0 supplied the formal Farey correspondence. NOELOO6 gave an earlier argument for the size claim. Zinc-acetate developed the geometric slicing method and earlier modular Lean proofs. The verification guide links to this work and identifies the additional lemmas used here.]
