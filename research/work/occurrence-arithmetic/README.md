# An occurrence realizing (10,178)

15 December 2026 · [Issue 18](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/18) · Base `a6c1890224f60a5bb327085a8398007b8f8dfdb9`

**Yes.** Use the original W, write P = W + 1 and use the [trace equations](../../../notes/arithmetic.md#why-these-rules-are-exact) for full β length L. Let all variables below have a single ground type, with fresh binders. Define

$$
 I=\lambda v.v,\qquad T=(\lambda a.I\,a)\,z,\qquad
 U(t)=(\lambda u.I\,((\lambda y.z)\,u))\,t.
$$

A closed witness of type ground to ground is

$$
 \lambda z.(\lambda x.I^4 U(x))\,T.
$$

Here the fourth power means four nested identity applications to the entire expression. For any ground input of pair $(L,P)=(a,A)$, the erasure in the residual of $U$ gives $(a+1,A+1)$. Identity doubles the shifted price in one step. The used cut with binder $u$ then adds the saved $A$ and one step, giving $(a+3,3A+2)$. The same calculation on $T$ gives $(2,3)$. Thus $U(T)$ has $(5,11)$, the four identities give $(9,176)$, and the used cut with binder $x$ gives $(10,176+3)$. Closing preserves both coordinates. The unshifted answer is $W=178$. This realizes one of the 57 necessary triples in [E003](../../../experiments/records/E003.md). No other split needs to be excluded.

**Independent check.** Run `python3.12 -B research/work/occurrence-arithmetic/witness.py` from the root. Python 3.12.4, deterministic, no seed. [E001](../../../experiments/check.py) checks typing, explores every contextual β successor with a 200,000-state guard and computes W by typed memory sweeps. Closing each intermediate over z and using separate memo tables gives the following results.

| Term body | L | W | Closed syntax nodes | β states |
| --- | ---: | ---: | ---: | ---: |
| T | 2 | 2 | 8 | 3 |
| U(T) | 5 | 10 | 17 | 17 |
| Four identities | 9 | 175 | 29 | 69 |
| Full body | 10 | 178 | 32 | 138 |

This is an ordinary proof with a bounded independent replay. E003's UNKNOWN still describes the earlier filter. No change to Lean or the historical report.

## Route for the extension

Retain a single distinguished ground input. Track contexts with price $sA+b$ and length $a+k$ under composition, increment, and adding the saved input. Compare these positive tables with independent necessary bounds obtained by following occurrences through applications and substitutions. Look for a common arithmetic description and try to falsify it against E003 and the known gaps. Missing constructions alone leave a query deferred.
