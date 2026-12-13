# TLCA 26. How simple can a termination measure be?

**At length five, only five wrapper counts from 16 to 31 can occur.** They are 16, 17, 19, 23 and 31. All five occur even on closed terms of order one.

For every longest β path length N ≥ 1, the maximum is 2ᴺ − 1. The [upper half of the spectrum](research/claims/C012.md) contains exactly N values. Theorem 6 characterizes them all. For N ≥ 2 the second largest is 3 · 2ᴺ⁻² − 1.

$$
\{W(t) : L(t)=N,\ W(t)\ge 2^{N-1}\}
=\{2^{N-1}+2^i-1 : 0\le i<N\}.
$$

[Working paper (PDF)](paper/paper.pdf) · [Editable LaTeX](paper/paper.tex) · [Proof map](formal/README.md) · [Research state](STATE.md) · [Claims and questions](research/INDEX.md) · [Sources and priority](sources/README.md)

## What changes when you can see argument use?

Barenbaum and Sottile's [original measure W](https://doi.org/10.4230/LIPIcs.FSCD.2023.11) saves an extra copy even when the argument survives. Our trace prices Fₖ reveal whether a binder is used at the first k head contractions on each path. A visible use lets us skip that extra copy. Every price strictly decreases on **every** β step, including inside a lambda.

| Example with I = λx.x | Longest path L | W = F₀ | F₁ | F₂ | F₃ |
| --- | ---: | ---: | ---: | ---: | ---: |
| I⁴ x | 4 | 15 | 8 | 5 | 4 |
| (λa.I a)(I² x) | 4 | 11 | 8 | 5 | 4 |
| (λz.x)(I³ y) | 4 | 8 | 8 | 5 | 4 |
| f (I² x) (I² y) | 4 | 6 | 4 | 4 | 4 |

For precisely the pruned observations in the paper, Fₖ is pointwise least among all natural ranks using only that information. Its worst value at length n is **min(k,n) + 2^max(n−k,0) − 1**. The limit is L. Exact ranks already existed, including de Vrijer's and [Sottile's modified wrapper count](https://cristiansottile.ar/sottile_phd-thesis.pdf). The project isolates the price of hiding use. It also proves agreement between W and one specific non-exact higher-order algebra.

There is also a rule for **every attainable cost**. Fix the typing context and allow the result type to vary. At length n + k the possible Fₖ values are exactly k plus the possible W values at length n. For instance, at length five and budget one the highest two are 16 and 12. Corollary 1 proves this for [all later budgets at once](research/claims/C011.md).

## What remains hard?

The paper gives a reduction showing that comparing two input terms by any strict natural rank of elementary growth in size and L is **TOWER-hard**. The time scale involves exponential towers of increasing height. Each input can have a single initial redex, at the root. The theorem charges construction and comparison together. It leaves open arbitrary ordinal codes and unrestricted growth. The [trade-off notes](notes/tradeoffs.md) spell out the models.

A separate natural number counts all cuts and neutral argument positions. It decreases under both β and η contraction. The project makes no System T claim.

## Build the working paper

Run this command from the repository root with Tectonic 0.17.0. The [source](paper/paper.tex) includes the bibliography. See the [build notes](paper/README.md) for the timestamp and package requirements.

```sh
SOURCE_DATE_EPOCH=1797170097 tectonic --untrusted paper/paper.tex
```

## Verify from a clean checkout

Use Git, Python 3.12, Lean 4.33.1 and Lake. No extra Python or Lean packages are required.

```sh
output_root="$(mktemp -d)"
python3.12 scripts/reproduce.py --formal --output "$output_root/verification"
```

Read the receipt for the exact revision, source hashes, experiment outcomes and formal result. For individual checks see [experiments](experiments/README.md) and [formal verification](formal/README.md). The [audit](formal/audit.json) covers 225 public theorems in 25 library modules and records their exact standard axioms. [Rebuild the PDF](paper/README.md) separately.

This is AI-assisted working research. The [original question](https://tlca.di.unito.it/opltlca/opltlcasu33.html) leaves “easy” open. These model-specific results and internal reviews do not settle priority or every interpretation of that question. The [source map](sources/README.md) lists prior work, including the separate license for the included FSCD paper.
