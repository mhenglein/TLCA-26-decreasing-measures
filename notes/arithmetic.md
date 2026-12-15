# 14 December 2026. Arithmetic tests below half

[C016](../research/claims/C016.md) · [Issue 12](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12) · [Proof map](../formal/README.md) · [Checks](../reviews/arithmetic.md)

The shifted wrapper count $P=W+1$ turns a used β step into an addition.
For instance the new rule at length six accepts $P=30$ and $32$, and
rejects $31$. It also rejects $23$ and $29$, two values for which the
previous procedure falls back to enumerating typed terms. The new
[Lean criterion](../formal/FrontierResearch/ArithmeticFilter.lean)
computes every row through length nine without that search.

## The test

Let $n$ be the longest full β length and $M=2^n$. At a given length,
call $P$ feasible when some simply typed term has the two coordinates
$(n,P-1)$. The result type may vary. [C014](../research/claims/C014.md)
also supplies a closed term of a single type valid in every context.
The published original wrapper measure is the one used throughout.

Reject outside $n<P\le M$. At $n=0$ accept $P=1$ only. For positive lengths,
apply the following tests to the shifted count. Bit positions start at zero.
Use the **odd part** of a positive integer, obtained by stripping all
trailing zero bits.

| Region for $P/M$ | Necessary and sufficient condition within the envelope |
| --- | --- |
| $(1/2,1]$ | $P-M/2$ is a power of two ([C012](../research/claims/C012.md)). |
| $(3/8,1/2]$ | The odd part of $P-3M/8$ is 1 or 3. |
| $(5/16,3/8]$ | The odd part of $P-5M/16$ is 1 or 5. |
| $(1/4,5/16]$ | Use the bit and divisor rule below. |
| $1/4$ | Always feasible inside the envelope. |
| $[63/256,1/4)$ | $256P=63M$ or $1024P=255M$. |

The two odd-part tests have integral thresholds for $n\ge3$ and $n\ge4$
respectively. Smaller lengths have no inputs in those bands inside the
envelope. At $n=6$ the thresholds are 24 and 20. For instance $P=29$
has excess 5 above 24, so $W=28$ is impossible. At $P=27$ the excess is 3,
so $W=26$ occurs. At $P=23$ the excess over 20 is 3, which fails the
second test. At $n=9$, $P=127$ misses both allowed ratios below the quarter.
At $n=10$ the only feasible prices in the band are $P=252,255$.

### Bit and divisor rule

This rule works on the entire interval $M/4<P\le M/2$ when $n=m+2\ge4$.
Put $H=2^m$, $x=P-H$. Accept if any of the following holds.

1. $x$ has one or two set bits.
2. It has exactly three, at $j>\ell>i$, with $j+\ell=m+i$.
3. For some $t=0,1,2$, **$P$ itself** equals $(2^{t+1}+1)q$ with $q$
   feasible at length $m-t$. These are divisions by 3, 5 and 9. Use
   $q-1$ as the wrapper count when calling the earlier tests.

Otherwise reject. Each quotient exceeds one third of its own maximum,
so no quotient needs another factor search. See
[ArithmeticBits](../formal/FrontierResearch/ArithmeticBits.lean).

For a concrete instance take $n=10$, $H=256$, $P=297$. The excess 41
has positions 5, 3 and 0, with $5+3=8+0$. Thus $297=(2^5+1)(2^3+1)$
passes. For a case which needs a divisor take $P=270$ at the same
length. Its excess 14 has positions 3, 2 and 1, which fail the equation.
But $270=9\cdot30$ and $30$ is feasible at length six.

## Why these rules are exact

This is a reading guide to the kernel proofs. The separate complexity
proof is below. The notation $D(n,P)$ means the inductive proposition
[Product](../formal/FrontierResearch/Arithmetic.lean). The leaves are
1 at cost zero, a successor costs one, and a product adds the costs of
its factors. The question concerns an **exact** total of $n$ successors.
For example 4 has both a cost-two product and a cost-three successor
expression.

**Sufficiency.** Realize a product expression as a context with one free
variable, usable at every type. On an input of shifted price $A$ the
context multiplies it by $P$ and adds $n$ to the length. The variable
itself has factor 1. If $B$ represents a factor, $(\lambda x.B[x])\,z$
adds one to the factor and one to the length, since $x$ occurs in the
body. Composition multiplies the factors. Start the context on a
variable. This proves `product_sound` without any band hypothesis.

**The syntax restriction.** Write $R,A$ for shifted prices of the
residual and argument, with lengths $r,a$. A neutral spine combines
two prices by $R+A-1$ and adds lengths. An erasing cut gives $R+A$
at length $r+a+1$. A used cut gives $R+A$ at length $r+1$. Here the
argument occurs in the residual with its pending spine. This last
condition carries much more information than $a\le r$ and $A\le R$.

* [ArithmeticStep](../formal/FrontierResearch/ArithmeticStep.lean)
  proves that if $r=a+1$, then $R=A+1$ or $R=2A$. At equal lengths
  $R=A$ by the earlier price lemma. To pass from applications to the
  used occurrence, `through_used` composes a reflexive transitive
  relation through the syntax and remaining stack. The proof of the
  one-step case marks variables that cannot receive an argument. This
  controls substitution of normal terms when length stays the same,
  including in saved arguments. A normal substitution alone can
  create redexes.
* [ArithmeticPeak](../formal/FrontierResearch/ArithmeticPeak.lean)
  proves backward implications for substitution. If the result has
  maximal price, the original term was maximal at its own length. If
  the result is at least three quarters of its maximum, the original
  term was at least half. These statements require both finite
  evaluations. They use reflection of equal lengths along the surviving
  occurrence. In a high application with two nonzero child lengths,
  the left length is one and the right child is maximal.
* [ArithmeticBand](../formal/FrontierResearch/ArithmeticBand.lean)
  passes the threshold $3/4$ to used arguments. More generally, if
  $R/2^r>1/2$, [ArithmeticRatios](../formal/FrontierResearch/ArithmeticRatios.lean)
  gives $A=2^a$, or $R/2^r=A/2^a$, or the exceptional pair
  $(R/2^r,A/2^a)=(9/16,3/4)$. All ratios here refer to the respective
  lengths. [ArithmeticHalf](../formal/FrontierResearch/ArithmeticHalf.lean)
  propagates the two thresholds $15/32$ and $1/2$ individually.

**The two short tests.** Induct on the evaluation. At equal child
lengths a used cut doubles both the price and the power of two against
which it is compared. At distance one apply the one-step lemma. At
larger distances in the first band a large residual and the bound on
its used argument restrict the excess over $3M/8$ to $2^i$ or
$3\cdot2^i$. The second induction above $5M/16$ uses the ratios lemma
and a [two-step restriction](../formal/FrontierResearch/ArithmeticTwo.lean)
on maximal arguments to get the corresponding alternatives $2^i$ and
$5\cdot2^i$. The neutral and erased cases use $P\le2^n$ on each
component, with a separate increment case when one component carries
all but one unit of length. For the converses, set $c=3$ or 5 and write
the threshold as $c\,2^m$. The allowed counts are
$(c\,2^{m-i}+1)2^i$ or $c(2^{m-i}+1)2^i$. Use $3=2+1$ at cost two
and $5=2^2+1$ at cost three. See `band_iff` and
[`five_iff`](../formal/FrontierResearch/ArithmeticFive.lean).

### The rest of the second quarter

[ArithmeticQuarter](../formal/FrontierResearch/ArithmeticQuarter.lean)
first derives one of three [shapes](../formal/FrontierResearch/ArithmeticShape.lean)
for $H<P\le 2H$.

* $H+2^i$.
* $H+2^i+2^j$.
* $(2^{t+1}+1)q$ with $m=k+t$ and $D(k,q)$.

For the first two, use multiplication by powers of two after removing
the common power. For $i\ge j$ the two-bit construction is
$((2^{m-i}+1)2^{i-j}+1)2^j$. A single bit of positive index can be split
into two equal summands. For $H+1$ use the cost-three construction
of 4 times $2^{m-2}$ and increment. This explains $m\ge2$. The factor
case adds $t+2$ to the cost of $q$.

For necessity, the induction deals first with neutral or erased
combinations, using the upper-half classification on a component of
length $m+1$. Equal-length used cuts double the previous shape.
For other used cuts put $d=r-a$, where $r=m+1$.

| Case | Restriction used in the proof |
| --- | --- |
| $d=1$ | Increment gives $2A+1$, doubling gives $3A$. |
| $d\ge2,\ R>H$ | The three ratio alternatives give two powers, a factor $2^d+1$, or a multiple of 3 from the $9/16$ exception. |
| $d\ge2,\ R=H$ | The argument reaches at least half at its own length and contributes one or two powers. |
| $d=2,\ R<H$ | `distance_two` bounds the sum, by following the final application as explained below. |
| $d=3,\ R<H$ | $R$ lies in the $3/8$ band at its own length. At the $15/32$ endpoint a sub-half argument must also be exactly at $15/32$, giving $9A$. Otherwise the powers reduce to the first two shapes. |
| $d\ge4,\ R<H$ | The cap on $A$ forces $R/2^r>7/16$, hence $15/32$. Strict $P>H$ leaves only distance four and an upper-half argument. |

The distance-two proof in [ArithmeticExtension](../formal/FrontierResearch/ArithmeticExtension.lean)
uses a relation stable under chains of subterm inclusions. Two strict
one-step inclusions give four arithmetic possibilities. For one
two-step inclusion, distinguish whether the smaller term is a function
or an argument. An argument admits a short list of prices once the
small sums have been discarded. For a function, peel common head cuts
from the function and the application. Each adds the same saved price
on both sides. At a lambda, the new argument has length at most one
and the body grows by at most one unit of length. Reflecting maximality
bounds the substituted body when the original body was below maximum.
This controls the sum $R+A$. Merely combining two independently
feasible children would lose the shared occurrence.

**Reducing the factor test.** For $P=(2^{t+1}+1)q>2^{k+t}$,

$$
\frac q{2^k}>\frac{2^t}{2^{t+1}+1}\ge\frac13.
$$

For $t\ge3$ the right-hand fraction is at least $8/17>15/32$.
[C013](../research/claims/C013.md) and small-length integrality force
$q\ge2^{k-1}$. The upper bound on $P$ excludes $k=0$ and $q=2^k$.
If $q=2^{k-1}$ the excess is one bit. Otherwise $q=2^{k-1}+2^i$
with $i<k-1$. Expanding gives the excess
$2^{t+1+i}+2^{k-1}+2^i$. The two larger exponents sum to $m+i$.
If equal, they carry and the first bit test accepts. Conversely, three
distinct positions satisfying the equation factor as

$$
2^m+2^j+2^\ell+2^i=(2^{j-i}+1)(2^\ell+2^i).
$$

The two costs are $j-i+1$ and $\ell+1$, totaling $m+2$.
Only $t=0,1,2$ require actual division. At $P=M/4$, use 8 at cost
five and double as needed. For $n<5$ this boundary fails the envelope.

### The gap below one quarter

[ArithmeticBelow](../formal/FrontierResearch/ArithmeticBelow.lean) proves
that strictly between $63/256$ and $1/4$ only $255/1024$ survives.
Integrality already requires $n\ge9$ for an interior point.
A neutral combination with a zero-length side leaves the same price
and length. In any other neutral or erased split, a component of length
$n-1$ is too far below half by C013, even allowing two more units of
price. At length $n-2$ the component lies below its peak, hence at most
three quarters of that peak, with at most four units to add. If both
lengths are at most $n-3$, one is at most $n-4$.

For a used cut, remove equal-length doubling by induction. Otherwise
write $X=2^a$ and $p=R+A$. The remaining calculation is short once the
subterm lemmas are in place.

| $r-a$ | Reason |
| --- | --- |
| 1 | $2A+1$ is excluded by C013. If $p=3A$ then $21/64<A/X<1/3$, and the $5/16$ test leaves $A/X=85/256$. |
| 2 | For $63X<32p$ and $p<2X$, `two_near` forces $p=5A$. The $3/8$ test leaves $A/X=51/128$. |
| 3 | Here $63X/16<p<4X$. The two short tests on $R$, together with the upper prices for $A$, leave the putative pair $R/2^r=7/16$, $A/X=15/32$ after transferring the $15/32$ threshold. [`seven_used`](../formal/FrontierResearch/ArithmeticSeven.lean) excludes it. |
| At least 4 | The cap on $A$ and the first band leave $7/16$ or $15/32$ for the residual. Only distance four with both ratios $15/32$ survives. |

In `two_near` the argument length is at least six. For the left
application case, the stronger backward implication from a runner-up
excludes a substituted body of ratio $3/4$ starting below half.
For the right case and chains of two one-step inclusions, the other
sums are too small or too large by isolation of the maximum, C012 and
C013. In `seven_used`, subterms of a $7/16$ residual have length at
most four, ratio at least half, or ratio exactly $7/16$. The argument
in the distance-three case has length at least five.

The surviving interior ratio is attained by $255=3\cdot5\cdot17$ at
cost $2+3+5=10$. The left endpoint is attained by $63=3\cdot21$ at
cost $2+6=8$. Both may be doubled. Combining the cases proves
`product_region`, including the left endpoint.

## Initial intervals

[ArithmeticDense](../formal/FrontierResearch/ArithmeticDense.lean)
uses successors and doubling to cover $n<P\le2n$ when $n>0$. For
$P=n+1+x$, $0\le x<n$, take $x$ successors, double, then increment
$n-x-1$ times. Direct constructions extend the inclusive endpoint to
22 at six and 42 at seven. From eight onwards, doubling from length
$n-1$ gives even prices and doubling then incrementing from $n-2$
gives odd ones. The resulting endpoint is twice the one two lengths
earlier plus one. In particular $n<P$ and $\lfloor\log_2 P\rfloor
\le\lfloor n/2\rfloor$ suffice, including at zero.

The [affine construction](../formal/FrontierResearch/ArithmeticAffine.lean)
is stronger. Write $I^j t$ for $j$ nested identity applications.
For a witness $T$ of shifted price $A$ at length $a$, choose fresh
binders and a free variable $z$. Use the term

$$
(\lambda x.\ I^\ell ((\lambda y.z)\,(I^r x)))\,T.
$$

It has length $a+r+\ell+2$ and shifted price
$(2^{\ell+r}+1)A+2^\ell$. Indeed the inner identities double $r$
times, the erasing cut adds one, the outer identities double $\ell$
times and the used cut adds $A$. The body is typable for any type
of $T$. The closed existence result then applies.

This disproves the global product converse. At length eight, use
$(a,A,\ell,r)=(3,5,1,2)$ for 47 and $(2,3,3,1)$ for 59. Both are
prime, so after removing multiplication by 1 a product expression
would need its last operation to be increment. The length-seven
row excludes 46 and 58 as shifted prices. Lean proves all four claims
in `outside`.

The proof extends consecutive shifted prices through 70, 126 and
178 at lengths eight, nine and ten respectively. The finite seeds use
the earlier interval, a predecessor test, small factors and explicit
affine witnesses. Define $F(8)=70$, $F(9)=126$, $F(10)=178$ and
$F(n)=2F(n-2)+1$ thereafter. The same parity argument gives every
$n<P\le F(n)$. This suffices for $F$ to be increasing and at least
$3n$ in this range. No maximality is needed.

**Three units of length per ternary digit.** For $b\ge8$ and $k\ge0$
the following inclusion is proved by `ternary`.

$$
b+3k<P<(F(b)+1)3^k\quad\Longrightarrow\quad
P\text{ is feasible at length }b+3k.
$$

Induct on $k$, allowing $b$ to change. For low $P$ use the interval up
to three times the length. Otherwise divide by three. For last digits
1 and 2 use the affine construction with $(\ell,r)=(0,1)$ and $(1,0)$.
For digit 0 triple at cost two by using $(\lambda x.Ix)\,T$.
Start the shorter induction at $b+1$, permitted by $F(b+1)\ge F(b)$.
This accounts for the third unit even though tripling itself takes two.

The filter uses $3^{12}=531441>524288=2^{19}$. Set $n=b+36h$ with
$9\le b\le44$, and take $k=12h$. Replacing $3^k$ by $2^{19h}$
keeps the endpoint cheap to compute. Equivalently at $n\ge9$ put

$$
E(n)=c\,2^{\lfloor(n-9)/2\rfloor+\lfloor(n-9)/36\rfloor}-1,
\qquad c=\begin{cases}127&n\text{ odd},\\179&n\text{ even}.\end{cases}
$$

All $n<P\le E(n)$ occur. Only $n\ge10$, $E(n)\le W$ and
$256(W+1)<63\cdot2^n$ can defer. In particular a length-10 input
at $W=177$ is accepted and $W=178$ defers. The implication about
deferral is one-way. The stronger ternary theorem can prove more.
For example, at $n=12$, $E(12)=357$ so $W=357$ defers, yet $P=358$
satisfies $12<P<381$ by taking $b=9,k=1$.

## Cost of one arithmetic query

This is an ordinary proof about binary implementations. Let $B$ be
the total number of bits in $n,w$ including at least one bit per input.
The arithmetic filter returns yes, no or unknown in $O(B)$ bit
operations and $O(B)$ working bits on a fixed number of sequential
binary work tapes.

1. Compare $w$ to $n$ and form $P=w+1$. If $w<n$ reject. If
   $\lfloor\log_2 P\rfloor\le\lfloor n/2\rfloor$ accept by the initial
   interval. Neither step computes $2^n$. Bit length can be counted
   using a binary counter, whose total carries over $B$ increments
   are bounded by $B/2+B/4+\cdots$.
2. Every remaining query has $n<2\lfloor\log_2 P\rfloor$. Each power
   of two needed for the thresholds now occupies $O(B)$ bits. Writing
   it as a one followed by zeros takes linear time, including counting
   down the shift with amortized constant bit changes. Multiplication
   by a fixed constant uses a fixed number of shifts and additions.
   Division by a fixed positive constant scans once, retaining a
   bounded remainder. This covers 3, 5, 9, parity and division by 36.
3. Removing three highest set bits, testing for residual bits, adding
   positions and comparing them require a bounded number of scans.
   Each of the three quotient calls uses just the earlier tests, never
   another quotient call. Thus all intermediate integers have $O(B)$
   bits and there is a fixed bound on the number of linear operations.

There is a strict improvement over the concrete eager list algorithm
in [Spectrum.test](../formal/FrontierResearch/Spectrum.lean) on an
infinite family. Put $n=k+6$, $P=29\cdot2^k$ for $k\ge0$. The
excess over $3M/8$ is $5\cdot2^k$, so the filter rejects
(`scaled_gap`). These inputs lie in the envelope, below half and
below C013's open gap. They cannot occur in the old positive
construction list, since C014 is sound and the new exclusion is
proved. The old test therefore reaches `check (limit w) n w`.

With $b=9(w^2+2w)+1$, the type list built by `candidates` has length
$T_b$, where $T_0=1$ and $T_{j+1}=1+T_j^2$ by its definition.
Since $T_1=2$, induction gives $T_b\ge 2^{2^{b-1}}$ for $b\ge1$.
An eager construction producing that many list cells already takes
at least that many steps. Even a shared representation of the element
types leaves the explicit list length unchanged. This is a lower bound
for that specific enumeration, independent of the subsequent term
search. There is no corresponding lower bound here for the abstract
decision problem.

`Arithmetic.test` retains the C014 fallback. `row` still ranges over
$2^n$ candidate counts. The linear bound covers a single filter call.
It excludes decimal I/O, materializing witnesses, evaluating a whole
row and running the fallback. Lean establishes the answers and the
deferral region. There is no mechanized running-time claim for the
Lean or Python runtime, or reliance on the provisional [C015](spectrum-cost.md).

## Failed alternatives and related work

The addition chain $1,2,3,5,10,20,23$ uses six additions, each
including the previous value. It admits $P=23$ where the length-six
row excludes it. Freely selecting a previous summand loses the
subterm condition. A preliminary attempt to keep sets of possible
subterm prices also lost which occurrences can coexist. The proof
instead transfers constraints through actual applications and
substitution. Increment and multiplication alone fail globally by
`outside`. The affirmative part survives without a threshold.

There is a useful ordinary interpretation of $D(n,P)$. Order a rooted
forest by ancestry, with roots minimal. It has $n$ vertices and $P$
order ideals precisely for the pairs generated by $D$. The empty
forest has one ideal. Disjoint union multiplies counts, and adding
a new common root adds just the empty ideal to the choices that
include the root. Conversely decompose a forest into components and
remove the root of each tree. This proves both directions by induction.

General posets give a false extension. Take four minimal elements
$a,b,c,d$, and two more elements, one above exactly $a,b$ and one
above exactly $a,c,d$. Classifying ideals by the subset of the two
new elements that they contain gives $16+4+2+1=23$. This count is
excluded at length six. Compare Ragnarsson
and Tenner, [Obtainable Sizes of Topologies on Finite Sets](https://arxiv.org/abs/0802.2550),
especially Corollary 2.17 and Proposition 3.3 on ideals, doubling
and binary constructions. They minimize the number of points for
an ideal count. Dogra's [Minimal Representations of Natural Numbers
Under a Set of Operators](https://arxiv.org/abs/1801.01360), Definitions
1.3–1.4 and Example 1.1, counts all symbols in expressions with
successor and multiplication. Here only successors contribute and
the total is prescribed exactly.

The 14 December search combined “wrapper count”, “spectrum”,
“longest reduction”, Barenbaum, Sottile, “successor multiplication”,
“order ideals”, “rooted forests” and “obtainable sizes”. It did not
locate a previous correspondence for the original [FSCD 2023
measure](https://doi.org/10.4230/LIPIcs.FSCD.2023.11). The earlier
[source map](../sources/README.md) applies. This limited search
cannot establish priority. The new proofs import no literature results
on posets or integer representations.

## The next question is open

Can a fast test cover the remaining lower range? The first case deferred by the filter, $(n,P)=(10,179)$, has a [closed witness](../research/work/occurrence-arithmetic/README.md) with $(a,R,A)=(2,176,3)$.
The [bounded check](../experiments/records/E003.md) uses the exact
smaller rows. After stripping transparent layers and empty work from
neutral spines, neither a nontrivial neutral split nor erasure gives
this price. A used cut needs a residual of length nine and an argument
of length $a\le9$. Their shifted prices must add to 179. Equal lengths
and distance one are excluded. There are 57 triples $(a,R,A)$,
with 35 distinct price pairs. Of these triples, 34 have $a=7$.
The others have $a=2,4,5,6$. This necessary test leaves candidates,
so it does not decide the query.

In the length-seven group $A\le80$ by the exact rows. Two strict
one-step inclusions would give $2A+2$, $3A+1$, $3A+2$ or $5A$.
Only $3A+2$ could give 179, and $A=59$ is absent at length seven.
A single strict two-step inclusion through an application argument
would have $179>2A+3$. The helper `rightPrices` then gives $3A+1$,
$3A+2$ or $4A$, again impossible. In each calculation, equal-length
inclusions preserve price. Can a two-step increase through the
function side of an application realize one of the 34 triples?
The general lower range remains open for a fast arithmetic rule.

## Original investigation plan

Base `02abefe8507a1898d22293f997f02070dfcf3ccf`.

### Route

Set P = W + 1. Try to classify the band between 3/8 and 1/2 of 2^n.
Use the nearest subterm in a used cut. At equal lengths the two prices agree.
At distance one, try to show that a subterm of price p extends only to p+1
or 2p. At larger distances, use C012 and show that a runner-up has only
maximum or runner-up subterms. Combine these bounds by induction, then realize
each answer using doubling, tripling and increment. Cross-check C014, including
length six. Test the remaining cases against stricter arithmetic conditions.
Keep ordinary arguments, experiments and audited proofs separate.

### Extension route

Try to cover the entire next quarter. Above 2^m at length m+2, look for
a sum of the threshold and one or two powers, or a factor 2^d+1 with d
positive. The remaining factor would be above one third of its own
maximum and covered by the two earlier bands. Induct on actual evaluations.
Pass through doublings. For residuals above half use the normalized subterm
ratios. Otherwise classify distances one through four, and show that only
exactly half can survive at greater distances. At distance two, follow
the last application through the common head cuts. At distance three
track subterms of the 15/32 endpoint. Test the resulting arithmetic
criterion against the exact theorem and both independent witness checks.

### Route below one quarter

The quarter criterion and the affine construction leave (9,126) as the
first deferred query. For n ≥ 9 test the stronger conjecture that the only
shifted ratio strictly between 63/256 and 1/4 is 255/1024. The latter is
attainable from length ten by 3·5·17. At distance two try reflecting a
runner-up through arbitrary substitution to a price at least half. Bound
the final left application separately from a right argument. At distance
three check that ratio 7/16 cannot have a 15/32 subterm. Use the two
proved bands on the remaining arithmetic cases and recurse on doubling.
