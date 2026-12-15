# Arithmetic membership from 59/256 to one quarter

15 December 2026 · [Issue 18](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/18) · Base `a6c1890224f60a5bb327085a8398007b8f8dfdb9`

**Ordinary proof.** Let $n,w$ be natural numbers, $M=2^n$, $P=w+1$ and $\rho=P/M$. Feasibility means that one simply typed term has longest full β length $n$ and original wrapper count $w$. Types can vary. The [C014 equivalences](../../../research/claims/C014.md) allow open terms or closed witnesses. The new argument uses existing Lean lemmas but has not itself been formalized.

**Theorem.** For $59/256\le\rho<1/4$, the following tests are necessary and sufficient.

| Ratio | Accept exactly when |
| --- | --- |
| $59/256\le\rho\le15/64$ | $\rho\in\{59/256,119/512,15/64\}$ |
| $15/64<\rho<1/4$ | The odd part of $E=P-15M/64$ belongs to $\{1,3,5,15\}$ |

The domain implies $n\ge6$. The odd part removes all factors of two. These tests require only comparisons to fixed multiples of powers of two, subtraction and removing trailing zeros. With the early size guard of [C016](../../../notes/arithmetic.md#cost-of-one-arithmetic-query), adding them costs $O(B)$ bit operations and working bits for binary input length $B$. The theorem gives no negative answer below its lower endpoint.

## Constructions

Use [Product](../../../formal/FrontierResearch/Arithmetic.lean), with one at cost zero, successor at one additional unit, and multiplication adding costs. The theorem `product_sound` suffices. The factors $1,3,5,15$ have costs $0,2,3,5$ respectively. For $E=h2^i$ in the second row, $i<n-6$ and

$$
 P=h\big((15/h)2^{n-6-i}+1\big)2^i.
$$

The two odd factors $h,15/h$ use five units together, so the total is $n$. For $15/64$, take $15=3\cdot5$ at cost $2+4$ by making 5 with four successors. For $119/512$, take $119=7\cdot17$ at cost $4+5$, since $7=3\cdot2+1$. Double each seed to the required length. Integrality ensures enough length. At $59/256$ start with [ArithmeticAffine.lean](../../../formal/FrontierResearch/ArithmeticAffine.lean), `outside` and `Attains.double`. The seed 59 at length eight lies outside Product. Consequently the product converse extends **strictly above** this endpoint, by this theorem and C016.

## Facts used for necessity

We work with finite evaluations, including pending arguments. The [trace equations](../../../notes/arithmetic.md#why-these-rules-are-exact) use shifted prices throughout. A neutral split gives price $R+A-1$ at length $r+a$. An erased cut gives $R+A$ at $r+a+1$. A used cut gives $R+A$ at $r+1$, with its argument of price $A$ at length $a$ occurring in the residual of price $R$ at length $r$. This occurrence must be preserved in the proof.

We use the following statements about actual evaluations. For clarity, a normalized power means a number $2^j$ with *integer* exponent, possibly negative.

* [ArithmeticBounds.lean](../../../formal/FrontierResearch/ArithmeticBounds.lean), `cap`, bounds every ratio by one. [Upper.lean](../../../formal/FrontierResearch/Upper.lean), `Upper.band`, says that above $1/2$ the excess over $1/2$ is a normalized power. Thus a nonmaximum has ratio at most $3/4$. [Lower.lean](../../../formal/FrontierResearch/Lower.lean), `Lower.gap`, leaves no ratio strictly between $15/32$ and $1/2$.
* In $(3/8,1/2]$ the excess over $3/8$ is a normalized power times 1 or 3 by [ArithmeticBand.lean](../../../formal/FrontierResearch/ArithmeticBand.lean), `band`. In $(5/16,3/8]$ the excess over $5/16$ is a normalized power times 1 or 5 by [ArithmeticFive.lean](../../../formal/FrontierResearch/ArithmeticFive.lean), `five_band`. We use these rules only at lengths large enough for the respective thresholds to be integral. In particular the only ratio in $(7/16,1/2)$ is $15/32$.
* [Inverse.lean](../../../formal/FrontierResearch/Inverse.lean), `inverse_pair`, bounds the sum of the two component lengths of an application by the whole length. Each shifted price is at most that of the whole. For substitution of a used variable the resulting length bounds the sum of the original length and the length of the substituted argument. These consequences use budget zero for price and a stabilized budget for length.
* [Rigidity.lean](../../../formal/FrontierResearch/Rigidity.lean), `price_app` and `price_used`, give equality of prices at equal lengths. In [ArithmeticStep.lean](../../../formal/FrontierResearch/ArithmeticStep.lean), `one_app` and `one_step`, a unit increase in length increments or doubles the price, with only increment possible from the function side of an application. The theorem `through_used` transfers any reflexive transitive relation valid from both application children to their parent to the argument and residual of a used cut. Equivalently one may follow a chain of actual application inclusions, ignoring transparent abstractions and renamings. This accounts for the pending spine.
* [ArithmeticRatios.lean](../../../formal/FrontierResearch/ArithmeticRatios.lean), `appRel` and `ratios`, apply when the parent or residual ratio exceeds $1/2$. A child or used argument is maximal, has the same ratio, or has ratio $3/4$ below a $9/16$ parent. [ArithmeticSeven.lean](../../../formal/FrontierResearch/ArithmeticSeven.lean), `seven_used`, says that under a $7/16$ residual an argument of length at least five has ratio $7/16$ or at least $1/2$.

Some cited helpers are private. We use their mathematical statements at the linked revision.

## Three occurrence restrictions

The following table gives **necessary** alternatives for the argument of a used cut. A short alternative permits every feasible price at that length.

| Residual ratio | Argument ratio or short alternative |
| --- | --- |
| $15/32$ | $15/32,5/8,3/4,1$ |
| $27/64$ | $27/64,9/16,3/4,1$ or length at most 3 |
| $51/128$ | $51/128,17/32,9/16,3/4,1$, any alternative of the first row, or length at most 4 |

For each row show that membership in the right column passes from an application to each child. This gives the claim by `through_used`. Short alternatives pass by length. Ratios above half pass by `appRel`. We prove the rows in order so the first implication is available in the third. It remains to check a parent with exactly the ratio at left.

Write its length as $N=m+s$, where $s=5,6,7$ respectively, and let $D=2^m$. Its price is $15D,27D,51D$ respectively. A child of equal length preserves the price and leaves the other at length zero. Otherwise the function has length at most $N-2$. Indeed at length $N-1$ it would have the parent price minus one, strictly between three quarters and the maximum at that length. A nontrivial neutral or erased split is impossible by [ArithmeticHalf.lean](../../../formal/FrontierResearch/ArithmeticHalf.lean), `split_gap`, since each price exceeds $3\cdot2^{N-3}+1$ and is at most $2^{N-1}$.

The leading cut is therefore used. Denote its saved price by $K$ at length $k$ and residual price by $H$ at length $N-1$. This residual is below maximum, so $H\le3\cdot2^{N-3}$, $K\ge3D$ and $k\ge m+2$. Equality $k=N-1$ gives the parent ratio for the saved argument. At $k=N-2$ the case $H=K+1$ fails by parity unless $m=0$, where the required $K$ would be $7,13,25$ at lengths $3,4,5$ respectively, excluded by the upper-half rule. Thus $H=2K$ and $K=5D,9D,17D$ respectively.

For $k\le N-3$, only $k=m+2$, $K=3D$ survives in each row. Here are all cases, in units of $D$.

* For 15, $k=m+2$ gives $K/D=3$ or 4, and 4 would require the impossible $H/D=11$ at length $m+4$.
* For 27, $k=m+3$ gives $19\le H/D\le24$. The upper-half rule leaves 20 or 24. The former would need $K/D=7$ at length $m+3$, the latter an argument of ratio $3/8$ under a $3/4$ residual, contradicting `ratios`. At $k=m+2$ one has $23\le H/D\le24$, forcing 24.
* For 51, $k=m+4$ gives $35\le H/D\le48$, leaving 36, 40 or 48. The first two require $K/D=15$ or 11 at length $m+4$, both impossible. At $k=m+3$ or $m+2$ we have $43\le H/D\le48$, leaving 48. When $H/D=48$, the ratio is $3/4$ so `ratios` permits $K=3D$ only at $m+2$.

If the function is a lambda, the last argument is the saved argument just classified. The unsubstituted body has length at most $N-1-k$ by `inverse_pair`, at most 2, 3 or 4 respectively. All ratios at lengths at most two belong to the first row.

Otherwise the function and the whole application have the same leading cut by [Heads.lean](../../../formal/FrontierResearch/Heads.lean), `heads` and `split_redex`. Its earlier residual has price $Q$ and length $q$ with $k\le q\le N-3$, because it already contains the saved occurrence, and the function has length $q+1$. Thus $k=m+2$, $K=3D$. The last argument has length at most $N-1-k$ again. If $q=k$ then $Q=K$ so the function ratio is $3/4$. If $q>k$, we are in the second or third row, with $H$ of ratio $3/4$. The earlier residual is the left child of the application giving $H$. By `appRel` it has ratio 1 or $3/4$, and 1 is impossible by `ratios` since its saved argument has ratio $3/4$. For $q=m+3$ or $m+4$, the function ratio $(Q+K)/2^{q+1}$ is therefore $9/16$ or $15/32$ respectively. The latter case can only occur in the third row. This proves the table.

## Necessity

We argue by induction on the evaluation. At lengths through nine the only interior integer in $(59M/256,15M/64)$ is 119 at length nine, and every positive integer excess below $M/64$ in the upper interval passes except 7 at length nine. The latter gives $P=127$, excluded by [ArithmeticBelow.lean](../../../formal/FrontierResearch/ArithmeticBelow.lean), `below`. Thus suppose $n\ge10$. It suffices to consider the two open intervals in the theorem. Call them the lower and upper intervals, respectively.

Transparent nodes and neutral splits with a zero-length side pass the same price and length to a smaller evaluation. For any other neutral or erased split a side of length $n-1$ forces an increment. Its price is below half at its own length, hence at most $15M/64$, with equality or at most $7M/32$ by the first band above $3/8$. Only an increment of $15M/64$ reaches either open interval, giving $E=1$. A side of length $n-2$ must be below maximum and gives at most $3M/16+4$ after adding the other price. Otherwise both lengths are at most $n-3$ and one at most $n-4$. Neither case reaches the lower interval.

For a used cut put $d=r-a$, $X=2^a$, so $M=2^{d+1}X$ and $P=R+A$. At $d=0$ the price doubles by equality of the child prices. The induction hypothesis preserves the ratio and the odd part of any positive excess under doubling. Write $u=A/X$ below.

### Distance one

For $R=A+1$, the argument is below half. Either $u\le7/16$, too small even with the increment, or $u=15/32$, giving $E=1$. Otherwise $R=2A$.

In the upper interval $5/16<u<1/3$, so $E=3(A-5X/16)$ has odd part 3 or 15 by `five_band`. In the lower interval $59/192<u<5/16$, which is impossible by [ArithmeticBits.lean](../../../formal/FrontierResearch/ArithmeticBits.lean), `quarter_test`. For the argument evaluation apply [ArithmeticQuarter.lean](../../../formal/FrontierResearch/ArithmeticQuarter.lean), `quarter` with $m=a-2\ge6$, then `quarter_iff` from right to left to obtain the required `Spectrum.test` assertion. Both quarter inequalities hold since $1/4<u<1/2$. Now $u-1/4$ lies strictly between $11/192$ and $1/16$. Three or fewer set bits below $1/16$ sum to at most $7/128<11/192$. For the remaining divisor tests the necessary quotient ratios are as follows.

| Divisor | Quotient ratio | Open bounds | Reason for exclusion |
| --- | --- | --- | --- |
| 3 | $4u/3$ | $(59/144,5/12)$ | Between $13/32$ and $27/64$ by `band` |
| 5 | $8u/5$ | $(59/120,1/2)$ | `Lower.gap` |
| 9 | $16u/9$ | $(59/108,5/9)$ | Between $17/32$ and $9/16$ by `Upper.band` |

### Distance two

Now $X\ge128$ and $59X/32<P<2X$. The lower interval has $P<15X/8$ and the upper has $P>15X/8$. Monotonicity gives $A\le R$, so $A\le3X/4$.

Follow the occurrence by `through_used`. Equal-length links preserve price. Either there are two unit jumps or a single jump of size two. For two unit jumps apply `one_app` twice. For a single jump from the argument side use `rightPrices` in [ArithmeticExtension.lean](../../../formal/FrontierResearch/ArithmeticExtension.lean) when $P>2A+3$. Together these cases leave $P\le2A+3$, $3A\le P\le3A+2$, $P=4A$ or $P=5A$.

* The first is too small. For the second the upper-half rule forces $u=5/8$, so either $E=1,2$ or the price is outside the open intervals.
* For $4A$, we would need $7/16<u<1/2$, which leaves only $15/32$, a boundary.
* For $5A$ the lower interval requires $59/160<u<3/8$, excluded by `five_band` since the largest ratio strictly below $3/8$ in that band is $45/128$. In the upper interval $3/8<u<2/5$, so $E=5(A-3X/8)$ has odd part 5 or 15.

It remains to consider a single jump from $f$ to $f\,v$, at lengths $a$ and $a+2$, with prices $A$ and $R$. The function may be neutral, a lambda or already have a leading cut.

For a neutral function the argument has length two, so $P\le2A+3$. For a lambda the helper `lam` in [ArithmeticExtension.lean](../../../formal/FrontierResearch/ArithmeticExtension.lean) bounds the length of $v$ by one and the substituted body length by $a+1$. Write $c\in\{1,2\}$ for the price of $v$ and $B$ for the substituted body price. Then $P=A+B+c$ and $B>X$, forcing length $a+1$. If $B\ge3X/2$, [ArithmeticPeak.lean](../../../formal/FrontierResearch/ArithmeticPeak.lean), `runner_reflect`, gives $A\ge X/2$, impossible. Thus $B\le5X/4$. Since $29X/16+2<59X/32$, we must have $A>9X/16$, leaving only $5X/8$ and $3X/4$. If $A=5X/8$, the upper-half rule forces $B=5X/4$, as the next smaller choice is $9X/8$. If $A=3X/4$, the bound $P<2X$ excludes $B=5X/4$ and $B\le17X/16$ would be too small. Thus $B=9X/8$. Both cases give $E=c$.

For a common leading cut write $T,K$ for the residual and saved prices of $f$ at lengths $t,k$. Let $B$ be the residual price after appending $v$. The use bit and saved price stay the same, so the new residual has length $t+2$ and $P=T+B+2K$. Both $t,k\le a-1$. By `extension` in [ArithmeticExtension.lean](../../../formal/FrontierResearch/ArithmeticExtension.lean), $B\le2\cdot2^t+2$, improved to $B\le(3/2)2^t+2$ when $T<2^t$.

1. If $t\le a-2$, then $P\le7X/4+2$, too small. Hence $t=a-1$, so the new residual maximum is $2X$.
2. If $k=t$, the cut must be used by the length equation. Then $T=K\le3X/8$ and $B\le3X/4+2$. Hence $P\le15X/8+2$, giving $E\le2$ in the upper interval. In the lower interval $T$ must equal $3X/8$ since the next smaller possibility is $5X/16$. This forces $23/64<B/(2X)<3/8$, impossible by `five_band`.
3. If $k\le a-2$ and $T<X/2$, then $P\le13X/8+2$, too small. Thus $T=X/2$. When $K=X/4$ we have $P=X+B$ and $27/64<B/(2X)<1/2$. By `band` this leaves $7/16$ or $15/32$. The former gives the excluded boundary $15X/8$ and the latter gives $E=X/16$.
4. The remaining $K$ satisfy $K\le3X/16$, hence $P\le15X/8+2$. In the lower interval we must have $K=3X/16$, because $K\le5X/32$ would give $P\le29X/16+2$, too small. Now $31/64<B/(2X)<1/2$, excluded by `Lower.gap`.

### Distance three

Here $a\ge6$ and $59/16<P/X<4$. Put $z=R/X$. We have $43/16<z<4$. For $z\le3$, `five_band` gives $z=11/4,45/16$ or 3. If $u<1$ then $u\le3/4$, so only $z=3$ could reach the required range. This would force $u=3/4$ by the upper-half rule, a boundary sum. If $u=1$ only $z=45/16$ lies in an open interval, giving $E/X=1/16$.

For $z>3$ write $z=3+\delta$, where `band` gives a normalized power or three times one. The target sum $\delta+u$ lies in $(11/16,1)$, excluding $3/4$. In the table **lower** denotes $\delta+u=23/32$, giving $\rho=119/512$. All displayed positive $E/X$ have allowed odd part after multiplication by $X$.

| $\delta$ | Necessary values or restriction on $u$ | Outcome |
| --- | --- | --- |
| $3/4$ | $u<1/4$, contrary to the $15/32$ occurrence row | Impossible |
| $1/2$ | $u<1/2$, hence $7/16$ by `seven_used` | $E/X=3/16$ |
| $3/8$ | $5/16<u<5/8$, hence $27/64$ or $9/16$ by the $27/64$ row | $E/X=3/64$ or $3/16$ |
| $1/4$ | $7/16<u<3/4$. Below half only $15/32$, above half use `Upper.band` | Lower or $E/X=u-1/2$ |
| $3/16$ | $1/2<u<13/16$, hence $17/32,9/16,5/8,3/4$ by the $51/128$ row | Lower, boundary, $E/X=1/16$ or $3/16$ |
| $\le1/8$ | $9/16<u<1$, hence $5/8$ or $3/4$ | For $5/8$ need $\delta>1/16$, leaving $3/32$ (lower) or $1/8$ (boundary). For $3/4$ obtain $E/X=\delta$. |

### Distance four and beyond

At distance four $a\ge5$ and $59/8<P/X<8$. The residual obeys $51/8<R/X<8$. The rule `band` leaves $13/2,27/4,7,15/2$.

* At $13/2$ we need $u>7/8$, forcing 1 and a boundary. At $27/4$ we need $u>5/8$, giving $3/4$ or 1, a boundary or $E/X=1/4$.
* At 7, `seven_used` gives $u=7/16$ or $u\ge1/2$. The first gives $119/512$. The second gives a boundary or $E/X=u-1/2$ by the upper-half rule.
* At $15/2$, $u<1/2$, hence $15/32$ by the first occurrence row, so $E=A$ has odd part 15.

For $d\ge5$ the normalized residual lies strictly between $59/128-1/32=55/128$ and $1/2$. By `band` it is $7/16$ or $15/32$. At $7/16$ a distance of six or more is too far since $7/16+1/64<59/128$. At distance five we need $u>3/4$, forcing 1 and the boundary $15/64$. At $15/32$ we have $E=A$, which has allowed odd part by the first occurrence row. This completes necessity.

## Bounded check

Run the following from the repository root with Python 3.12.4. It checks 10,238 in-band inputs through length 18, comparing [E003](../../../results/E003.json) wherever available and the independent product recurrence strictly above the affine endpoint. The product comparison by itself cannot exclude other terms. There is no sampling or seed.

```sh
python3.12 -B - <<'PY'
import json
from pathlib import Path

exact = json.loads(Path("results/E003.json").read_text())["complete_W"]
products = [{1}]
count = 0
for n in range(1, 19):
    row = {p + 1 for p in products[-1]}
    for i in range(1, n):
        row.update(a * b for a in products[i] for b in products[n - i])
    products.append(row)
    if n < 6:
        continue
    M = 1 << n
    for p in range((59*M + 255)//256, M//4):
        E = p - 15*M//64
        if E > 0:
            answer = E//(E & -E) in (1, 3, 5, 15)
        else:
            answer = (256*p == 59*M or 512*p == 119*M or E == 0)
        if n <= 9:
            assert answer == (p - 1 in exact[n])
        if 256*p > 59*M:
            assert answer == (p in row)
        count += 1
print(count)
PY
```

**Internal review.** An independent AI reader checked both directions, the three occurrence restrictions and the distance cases against the cited declarations. The reader repeated the bounded check and requested an explicit bridge from an arbitrary evaluated argument to the executable quarter test. The distance-one proof now includes this implication. There is no external review or new Lean theorem.
