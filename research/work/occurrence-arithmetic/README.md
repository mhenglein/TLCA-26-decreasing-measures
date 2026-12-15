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

## Initial route for the extension

Retain a single distinguished ground input. Track contexts with price $sA+b$ and length $a+k$ under composition, increment, and adding the saved input. Compare these positive tables with independent necessary bounds obtained by following occurrences through applications and substitutions. Look for a common arithmetic description and try to falsify it against E003 and the known gaps. Missing constructions alone leave a query deferred.

## Research handoff

The closed witness above answers the first E003 deferral. The following extensions are ordinary proofs with finite checks and independent internal AI review. They use the original wrapper count throughout.

| Domain | Decision and evidence |
| --- | --- |
| $256P\ge59\cdot2^n$ | [Band proof](band.md) and [C016](../../../research/claims/C016.md). The product criterion holds strictly above the boundary. The boundary occurs whenever integral and already fails the product converse at length eight. |
| $0\le n\le15$ | [Arithmetic bounds](rows.md) and [projection to the required columns](fifteen.md) decide the complete rows. At length fifteen, 5,031 shifted prices occur. The first gap above 15 is 2,783. |
| $n\ge16$ and $P<4987\cdot2^{13(n-16)/20}$ | [Initial interval](interval.md). Accept exactly when $P>n$. A twenty-entry table gives a slightly larger exclusive endpoint by an integer shift. |

The [query implementation](query.py) uses a linear number of bit operations and working bits for one binary query. This cost excludes table certification, witness materialization, decimal conversion and the [C014 fallback](../../../research/claims/C014.md). It takes $n,W$ as arguments. For example, run the following from the repository root.

~~~sh
python3.12 -B research/work/occurrence-arithmetic/query.py 10 178    # YES
python3.12 -B research/work/occurrence-arithmetic/query.py 10 190    # NO
python3.12 -B research/work/occurrence-arithmetic/query.py 15 2782   # NO
python3.12 -B research/work/occurrence-arithmetic/query.py 16 4986   # UNKNOWN
~~~

The general fast criterion below $59/256$ outside these ranges remains open. The implementation also tries a single layer of increment, doubling or tripling. It reports UNKNOWN on unresolved inputs and leaves the general finite fallback separate. At length sixteen, shifted price 4,447 is realized by the ground construction despite falling outside a simpler progression cover. Price 4,987 is the first deferral of the final filter.

**Next decisive test.** Use [upper_tail](projection.py) with the sixteen exact rows from [extended](fifteen.py) and start 4987. If the tail omits 4987 this certifies the first length-sixteen gap. If the price survives, retain its head decompositions, then seek a synchronized construction on the permitted parameters or a proof that the protected occurrences cannot coexist. A missing recipe alone is inconclusive.

### Reproduction

All inputs are deterministic. Use Python 3.12.4 from a clean committed checkout. Supply a new output directory outside the checkout to the first command.

~~~sh
python3.12 -B scripts/reproduce.py --output "$OUTPUT"
python3.12 -B research/work/occurrence-arithmetic/witness.py
python3.12 -B research/work/occurrence-arithmetic/verify.py --limit 15
python3.12 -B research/work/occurrence-arithmetic/certify.py
~~~

The repository command checks infrastructure and the registered E001–E003 experiments. The other three commands are additional. At `af316223f155fe5c991970c152dd57d4e6e098c7` the clean receipt had SHA-256 `6b37007fdd664548aef7f5a3bc5b52e8a38e418ca1d3f03eb463302280962349`. All 172 source hashes agreed. The projected verification agreed with E003, the sharp gaps and every earlier nondeferred decision through fifteen. It replayed 11,552 typed closed terms, with a separate 200,000-state guard per term. The largest graph had 4,179 states. The slower full-table comparison through fourteen separately passed at `08f1ad1`.

The subsequent interval certificate checks 55,440 residues, 260 period inequalities, 3,055,040 seed prices, eleven additional closed witnesses and 10,238 band comparisons. It also checks the complete mask answers through fifteen and the first deferral. See [the interval proof](interval.md) for the role of each calculation. There are no changes to Lean, E003 or the historical filter. Formal replay was not run for these written extensions.
