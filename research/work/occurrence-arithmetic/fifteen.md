# Exact membership at length fifteen

15 December 2026 · [Issue 18](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/18)

**Ordinary proof with finite computation.** At longest full β length 15 there are exactly **5,031** feasible original wrapper counts. The first missing shifted price $P=W+1$ above 15 is **2,783**. The new mask in [query.py](query.py) decides the row. Here is a proof that does not use the mask as an input. We extend the [two arithmetic bounds](rows.md), retaining their notation, assumptions and substitution inequalities.

## Constructing the row

Use [fifteen.py](fifteen.py). Take the earlier constructions at length fifteen without the affine seeds of cost fifteen. Add the images of every earlier row under every affine context of complementary cost $1,\ldots,14$. These rules only consult shorter tables. They give 5,026 shifted prices, including every integer from 16 to 2,782. The following single construction adds five.

Use a ground hole and an endomorphism variable $x$. Start with the hole $H$ and allow composition, the operation $S(C)=(\lambda y.C[y])\,[-]$ with fresh $y$, and $X(C)=x\,(C[-])$. Write $D=S(H)$ and $D^j$ for $j$ compositions, so $D^0=H$. Composition places the right context in the left hole. In the table juxtaposition denotes this composition. Use $F_j=S(X(D^j))$ and $J=S(D F_0)$.

With $x$ neutral, let the length increment and price multiplier be $a,s$. With $x=I$ let them be $b,t$. For each specialization separately, the multiplier and length laws hold on every ground input at that specialization. In a composition the inner context may itself contain $x$ and is specialized in the same way. The four parameters start at $(0,1,0,1)$. Composition adds lengths and multiplies factors on each side. Applying $S$ increases all four entries by one, since the single hole is used. Applying $X$ preserves $a,s$, increases $b$ by one and doubles $t$. These equations follow from the original head equations.

For any such $C$ take
$$
  \lambda z.(\lambda f.I^\ell(f\,I))(\lambda x.C[z]).
$$
The saved argument has length $a$ and price $s$. Applying it to $I$ gives length $b+1$ and price $t+1$. The outer identities and used cut give length $b+\ell+2$ and price $s+2^\ell(t+1)$. In particular the same context must realize both multipliers.

| $C$ | $a$ | $s$ | $b$ | $t$ | $\ell$ | $P$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $X^3(S(D F_1))$ | 4 | 7 | 8 | 88 | 5 | 2855 |
| $D^3 F_2 F_4$ | 11 | 680 | 13 | 2376 | 0 | 3057 |
| $X(S(D)\, S(X^2(D^2)))$ | 5 | 15 | 8 | 102 | 5 | 3311 |
| $X^4(J)$ | 3 | 5 | 8 | 112 | 5 | 3621 |
| $X^5(D^4 J)$ | 7 | 80 | 13 | 3584 | 0 | 3665 |

## Refining the upper bound

The following restrictions preserve the necessary direction of [the table proof](rows.md#necessary-direction). The implementation is in [bounds.py](bounds.py) and [projection.py](projection.py). All statements about occurrences here concern protected occurrences, meaning that no free name of the marked subterm is bound on the path to the root. A prefix follows only left application edges.

### Retain the marked occurrence in the same application

In the common-cut rule the residual is an application $G\,T$ and, in the used case, its function $G$ already contains the saved argument. We now require compatibility of that mark with the application. Write $d,g,t$ for the unshifted vectors of the whole, function and argument. Allow any mark in the prefix table of $g$, and allow the additive case $g+t=d$. Otherwise the actual function cannot be neutral. The test `survives` takes the union of two possibilities.

* If $G$ is a lambda, its body has vector $g$. Use the bare lambda rule for $(g,t)$ and require the mark in the residual too. The mark is a proper occurrence inside the body, independent of the binder, and survives instantiation.
* If $G$ already has a cut, let $U$ be its saved argument, $B$ its residual, and $e$ the bit. The residual of $G\,T$ is $B\,T$. Test the common decomposition, with $g=K(p(B),p(U),e)$ determining $p(B)$. The mark lies in $U$ or in $B$. Indeed outside the prefix it is in the saved argument, a pending argument or the head body, exactly as in the earlier occurrence rule. In particular it is in $U$ or in $B\,T$. Require both inclusions, and require $U$ in $B$ when used.

For example, without this test the only remaining top decomposition for shifted 2783 has residual $(14,2198)$ and argument $(11,585)$ in shifted coordinates. An application of the latter to $(1,2)$ could ostensibly give $(13,1099)$ and then double. The two common decompositions put marks $(4,9)$ or $(7,65)$ in functions $(10,576)$ or $(10,520)$ respectively. Neither mark is a prefix. In each case no surviving component of the required application can contain that mark. The calculation below checks all decompositions.

### Synchronize equal growth on an occurrence path

Let a substitution increase the lengths of a residual and its marked subterm by the same positive integer. Inequality (1) of [the substitution proof](rows.md#an-inequality-for-substitutions) forces every node on their path to gain that many steps. All siblings have zero length growth, hence zero W growth. As before, the same applications remain on the same sides with the same length differences, equal-length edges can be dropped, and W growth is nondecreasing towards the root. These arguments work for any common growth.

We also synchronize the operation on each edge of length difference one. Let $A$ be the path child of such an application. In shifted prices, either the parent increments $P(A)$ before and after substitution, or it doubles $P(A)$ before and after. Here is the proof.

* If $A$ is the function, [one_app](../../../formal/FrontierResearch/ArithmeticStep.lean) forces increment in both instances.
* If $A$ is the argument and the function is neutral, the function has length one and zero length growth. It is a nonempty neutral spine. Its substituted head must remain neutral. A positive length at the head or a normal lambda consuming the first argument would cause positive growth, since the other arguments cannot shrink. The function has shifted price two in both evaluations, giving increment.
* For a bare lambda the use bit is fixed after renaming fresh. At erasure the body has zero length in both instances, giving increment. At a used cut the residual has the argument's length, hence its price by rigidity, giving doubling.
* For a function with a leading cut the whole residual is $G\,A$. Its length is at least that of $A$, so the difference-one hypothesis forces equality and $L(G)=0$. The earlier saved argument has zero length by occurrence in $G$ when used or by the length equation when erased. Thus the residual has $A$'s price and the saved price is one. This reasoning applies before and after substitution.

The test `matches` enforces this disjunction on each unit edge. A price of one can satisfy both alternatives. For the new calculation, apply the path test at distances one through three, and up to eight when the old residual's ratio is at least $3/8$. The edge table stores all strict edges of gaps through eight. Skipping other distances is a relaxation. The older full calculation through fourteen keeps its original settings.

For instance a jump from prices $32$ to $33$ cannot become a jump from $264$ to $528$ on that same unit edge. At longer distances the saved pair $(2,3)$ growing to $(3,6)$ under a residual growing from $(6,48)$ to $(7,56)$ fails the matched path test. Permitting unequal operations or ignoring longer paths left spurious candidates, including 3309 and 3569.

### Compute only the required columns

Assume that the rows below $n$ are exact. Within the envelope $n<P\le 2^n$, let $m$ be the first integer above $n$ missing from the construction table, or $2^n+1$ if there is none. We already have witnesses below $m$. At or above $m$, take all neutral and erased sums and all used cuts whose residual price $R$ satisfies $2R\ge m$. This last restriction follows from the occurrence bound on the saved price. The function `upper_tail` implements this union, filtering its final prices at $m$.

For an individual vector its cut and neutral splits can be recovered from the shorter rows. For a used split of output W the saved unshifted cost is at most $\lfloor(W-1)/2\rfloor$. Application, prefix and occurrence tables are computed together when requested. They use only earlier lengths, as in the full recurrence.

The preimage and spine tables are computed one replacement vector $t$ at a time. A free occurrence replaced by a term of vector $t$ gives a protected copy after substitution. Hence a missing occurrence permits returning an empty column. Within [the substitution rule](bounds.py) all lookups contributing to the column use that same $t$. In particular, a nonadditive pair $(v,w)$ outside the common table contributes only to column $v$ via a bare replaced head. The two base entries, at $d$ and zero, remain available when their keys are requested. Filtering to one column and caching therefore preserve the coverage of every actual substitution. This is a finite recursion by the earlier dependency proof. The restrictions still only give necessary conditions.

## Verification

Run this from the root with Python 3.12.4, no sampling or seed.

~~~sh
python3.12 -B research/work/occurrence-arithmetic/verify.py --limit 15
python3.12 -B research/work/occurrence-arithmetic/certify.py
~~~

At each length from zero to fifteen [verify.py](verify.py) requires equality of the positive table with the constructed prefix and the necessary tail before using it at the next length. At fifteen there are 2,767 prices from 16 through 2,782 and 2,264 in the tail. The proof of equality uses the two inclusions. The mask and earlier filter are only compared after that calculation. The same run separately checks closed witnesses by typing, full β graphs and typed memory sweeps. The [interval certificate](interval.md) requires only the positive part of row fifteen.

An independent AI reader checked protection in the same application, diagonal cases and the one-column implementation. Another independently checked the unit-edge proof and flagged the need to store all gaps tested. The projected computation enables the larger edge table and the stronger path checks together. This is internal review of an ordinary proof, with no new Lean result. The calculation does not establish exactness at arbitrary lengths.
