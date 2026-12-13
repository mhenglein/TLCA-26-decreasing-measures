# Internal review for academic circulation

This record describes the previous typesetting. All page numbers below refer to the pinned PDFs. See the [current publication check](typesetting.md) for the revised presentation.

The initial reading concerned [the published copy at 71a6ba4](https://github.com/mhenglein/TLCA-26-decreasing-measures/blob/71a6ba493955c1325f175c3da22525cdc8aab41c/paper/paper.pdf). Two fresh AI readers worked independently. These are internal reviews. No external reviewer has been contacted.

## First reading from the paper alone

The mathematical reader saw only the original PDF. They reconstructed the chain from finite evaluation to maximum path length, wrapper count, the envelope, bounded witness, type trimming and a finite search. The reader found no numerical contradiction in the displayed spectra. They withheld a positive readiness verdict for that version. The main problems were the identification of the original measure and the compression proof. The following changes answer that reading.

| Point raised | Revision |
| --- | --- |
| The link from the zero-budget count to the published measure depended on external definitions. | Sections 1 and 4 now define the wrapper syntax, count and simultaneous sweep. The proof relates annotated passes to the formal relation and uses the unique reachable normal form in the converse direction. |
| The small-witness proof left key judgments implicit. | Theorem 6B gives inductive evaluation rules with bits on stack entries, specifies empty, stored and ready representations, and proves the occurrence, substitution and simulation properties by cases. The unmarked stack suffix contributes exactly once. |
| The enumeration and role of fuel were underspecified. | Theorem 6C gives the generator, the two arguments of the termination order and the exact fuel rule. Only the residual spends fuel. Success requires checking both coordinates. The fuel is not a cap on the total work done. |
| Moving between typing contexts needed justification. | The proof now distinguishes changing a typing from renaming raw syntax. It proves that lifting prevents capture and explains closure and weakening. Result type and size may change when closing a term. |
| The source of the comparison lower bound needed a precise interface. | Theorem 7 now isolates the imported Boolean decision problem, the empty-context witnesses and the reduction convention. This is separate from the complexity of finding attainable counts. |

## Independent reading of the formal statements

The formal reader inspected the definitions and statements before comparing them with the text. The reader followed trace totality, descent, attainment, the full memory endpoint, confluence, the sweep relation, both numerical bands, the demand and compression bounds, and the finite search. A second check covered the [direct statements at c670b36](https://github.com/mhenglein/TLCA-26-decreasing-measures/blob/c670b36ca9e0aff314ced235508169f96cb2a37a/formal/FrontierResearch/Spectrum.lean#L375) and their audit entries.

The reader confirmed the common witness and ordering of the quantifiers. The open size bound permits a new context. The construction can preserve a result type, while the closed existence theorem allows it to vary. The four direct theorems report only `Classical.choice`, `Quot.sound` and `propext`. The integrator separately ran the build and replay.

The key qualification is the [source translation](../notes/sweep-map.md). Lean checks a mathematical encoding of the sweep relation. Matching the notation in the published definition to that relation is an argument on paper. The cost estimates, the external complexity result, the one-redex translation and the incomparability argument are also outside the kernel replay. See the [proof map](../formal/README.md).

## Second reading and revisions

The mathematical reader reconstructed the revised proof from the PDF alone. They recovered the residual-fuel bound and the doubly exponential estimate for the explicit search. They considered the paper reviewable and asked for three steps to be spelled out. The formal reader also checked the scope of substitution and the size used in the cost estimate.

- Theorem 4 now states a two-way correspondence at a fixed typing for a single pass. Iteration with other valid typings gives the same count by confluence.
- Theorem 6B assigns each demanded copy a distinct item inside that copy. It accounts separately for the unchanged stack. The substitution proof chooses intervening binders fresh for both the argument representation and the free heads.
- At an unmarked application, a successful head computation must reach a variable without consuming the zero entry. The proof now lists the four seals. All four read as neutral, even if the merged payload is a lambda.
- The cost bound now counts the head and every stack position explicitly. It is an estimate for the concrete enumeration algorithm.

These local clarifications followed the second reading. They leave the formal statements and proofs unchanged.

## Final check of the changes

The paper-only reader checked [the revised PDF at 88a3319](https://github.com/mhenglein/TLCA-26-decreasing-measures/blob/88a33193f0d371509919cc5a5f9f684e71e4e117/paper/paper.pdf) at pages 6, 11, 13–14 and 16. They found the correspondence, the count of copies, the simulation and the explicit search bound resolved. They judged the core proof ready for external review. The typeset expression for the maximum call size was checked at enlarged scale. The formal sources are unchanged since the independent statement check.

## Evidence and limits

The [reproduction guide](../docs/review.md) separates the theorem audit, executable examples, bounded experiments and paper build. [Issue 15](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/15) records the exact integrated revision and verification. The [source search](../sources/README.md) is limited. Authorship, external review and [submission decisions](../docs/publication.md) remain separate.
