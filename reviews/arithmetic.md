# Internal review of C016 and E003, 14 December 2026

[Claim](../research/claims/C016.md) · [Proof and cost argument](../notes/arithmetic.md) · [Bounded experiment](../experiments/records/E003.md) · [Issue 12](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12)

The work is local on `codex/tlca-26-20261214`, based on
`02abefe8507a1898d22293f997f02070dfcf3ccf`. The original proof sources,
approved problem, published paper, receipts and tool configuration are
unchanged. These are internal AI-assisted reviews. No external refereeing
or priority determination is claimed.

## What was read back

* At `d56bf6393e0dfacd6f55f77313e837b59dbb2a0d` the quarter test,
  finite examples and first affine witnesses were in place. A separate
  reader reviewed the subterm argument, ratio cases, both directions
  of the shape theorem, reduction to three divisors, and the counterexamples.
  The use hypothesis requires an actual occurrence. The normal-substitution
  result needs unchanged length. The proof of the shape converse uses
  $m\ge2$, unlike the product criterion. The guide gives both restrictions.
* At `f8f6e29f3bfe5bad7a7f25df8f14a6368049d30d` the same reader reviewed
  the added substitution and distance-two proofs, the $7/16$ subterm
  exception and all cases below the quarter. An independent search for
  an obstruction at $(9,126)$ had suggested the two extra reflection
  properties. Those suggestions were strengthened and proved before use.
  The reader verified the short-length exclusions, the strict bounds in
  `two_near` and the costs of $3\cdot21$ and $3\cdot5\cdot17$.
  The threshold $63/256$ is included. At length nine only that ratio
  is integral in the band just below a quarter.
* The final formal sources are at
  `f0cee594e63656b03f08e979a37c0f3215045533`. Another reader checked
  the seed intervals, ternary induction and its saved unit, parity in
  `reach`, the inputs to the quotient checks and the correspondence
  between the Python and Lean algorithms. For 47 the two implementations
  exercise distinct affine witnesses. The later E003 enumeration of
  candidate splits is a necessary test only. The `UNKNOWN` result is
  retained.
* In the final criterion `filter? n w` has unshifted inputs and an
  optional Boolean result. `filter_sound` proves exact agreement
  whenever it answers. `test_eq` holds for all pairs, including those
  requiring C014. `closed_iff` uses a single term and type valid in every
  context, empty support, longest full β length and the original relational
  wrapper count. No fixed result type is prescribed in advance.
* The bit bound is an ordinary algorithmic proof. The early guard before
  constructing large powers, strict quotient bound, bounded number of scans
  and concrete eager type enumeration all matter. No inference from a
  benchmark or C015 is needed. A fast rule for the full lower half
  remains **open**.

A further read of the exposition caught a distinction between the
ternary inclusion and the dyadic filter. The latter can defer a
provably positive query such as $(12,357)$. The notes now make this
explicit, distinguish 57 triples from 35 distinct price pairs at
$(10,178)$ and specify the two *feasible* prices at length ten in
the band below a quarter. The added count of distinct pairs was
checked against the smaller rows.

## Checks on the proof sources

Use Lean 4.33.1 with `LEAN_NUM_THREADS=1` and Python 3.12.4 on this run.
The earlier reproduction instructions name Python 3.12.5. No runtime
was replaced for this check.

| Check | Outcome |
| --- | --- |
| `python3.12 scripts/check_formal.py` | PASS on the final proof sources. Kernel replay of all 49 library modules, 318 audited public theorems and zero package dependencies. Of the 73 added theorems, one reports no axioms, nine use `propext` and `Quot.sound`, and 63 also use `Classical.choice`. |
| `lake env lean ArithmeticExamples.lean` and `lake env lean SpectrumExamples.lean` in `formal/` | PASS. All original rows 0–5 compared directly, plus 62 of the 65 queries $0\le W\le64$ at length six. The three inputs 29, 30 and 31 return true, false and true. |
| Raw C014 fallback on $(6,22),(6,26),(6,28)$ | NOT RUN. The explicit type lists are too large. `six` proves the full C014 list by replacing it with the equal filtered list and reducing in Lean. The three results are false, true and false. Theorems `seven`, `eight` and `nine` work the same way. |
| `python3.12 experiments/arithmetic.py` | PASS. The [report](../results/E003.json) covers 377 positive witnesses, 865 shared β states, 24,729 comparisons to the product recurrence and the specified boundary checks. |
| Manuscript build and public deployment | NOT RUN. No manuscript change or remote integration is part of this follow-up. |

The experiment is a separate implementation. The independent positive
checks use full reduction graphs and typed memory sweeps. Substituting
the Python decision rule alone for the kernel exclusion argument would
be circular. The existing [formal trust boundary](../formal/README.md#trust-boundary)
continues to apply.

## Clean reproduction

**PASS** on `b0d48b56c770ee60472a9142cebfd780eeb8a366` on 14 December
2026. Run `python3.12 scripts/reproduce.py --formal --output "$output"`
with a fresh output directory outside a clean source snapshot. The script
made its own fresh clone. All three subprocesses exited zero. The 36
infrastructure tests, E001–E003, the formal inventory, axiom audit and
kernel replay passed. The 157 source hashes in the receipt matched the
tracked files at that revision. The timestamped receipt has SHA-256
`c239cd01c18ebbce8e0b5fad94b09bb0be3a6e6693c2e8c188394e98fb23a873`.
The receipt itself is local. A new run has a different timestamp.

| Tested file | SHA-256 |
| --- | --- |
| `formal/FrontierResearch/ArithmeticFilter.lean` | `e2ab593b31202b1648e8d9b204cf65fd53f53ae8d88c2183565d838685dffd44` |
| `formal/FrontierResearch/ArithmeticBelow.lean` | `146b074486f046d162b39f84fb340e86488268f8a2be8096da941ef88c6c57f3` |
| `formal/FrontierResearch/ArithmeticAffine.lean` | `23fbcb764ac4d596680cfd14480a80e150ae9b43322213775905434f8ffe6c33` |
| `formal/audit.json` | `0332895ec293e31e816ff402ed7937b8aad074e656d98edf36dcc4794b5832a7` |
| `experiments/arithmetic.py` | `8b4fadf2a9347a5132c7cc4238dc7d7408ad022edbfd8f1741af84e5bc4ad879` |
| `results/E003.json` | `d1e67009290fd9e4fb761573736bd7270a3e810470b01d181e05b9c84932a32c` |

A separate direct implementation comparison passed on **34,131** calls.
This was a local check outside the registered replay. To reproduce the
input stream compare `Arithmetic.filter?` with `quick` in
[arithmetic.py](../experiments/arithmetic.py). Use ascending order and
retain repeated inputs.

1. One line for each $n=0,\ldots,14$, with $W=0,\ldots,2^n$ in order.
   This covers 32,782 queries, including both answer values and deferrals.
2. One line for each $n=0,\ldots,181$, using the six values
   $n-1,n,f-1,f,2^n-1,2^n$, with natural subtraction and $f=$ `reach n`.
   For this check the definition of `reach` is evaluated even outside
   its theorem range. Below eight it returns 126.
3. One line for the 257 scaled exclusions in order of increasing $k$.

Encode positive, negative and deferred results as `Y`, `N` and `?`
respectively, with no spaces and an LF after every line. Both 198-line
streams give SHA-256
`b4c2b2e3974f15c13b8ab4e1bc1061c71b0626e8d0989cc23eb07981331fda4b`.
These comparisons test agreement of the two implementations. The
general proof of agreement with C014 remains `test_eq` in Lean.
