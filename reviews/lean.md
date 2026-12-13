# Lean review, 13 December 2026

Independent Codex review, read-only. The integrator wrote this record from the review report. This is an internal check. For the eventual integrated commit the separate clean-checkout result is recorded on [issue 6](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/6).

## Original proof and extension

The first review was commissioned at 3d1cfa1, then extended through 0161bab to Wrapper, Growth and Algebra and their imports. The reviewer ran module builds, kernel replay for those three modules and the combined checker (145 public theorems, 18 modules). They reported no custom axiom, proof hole or unsafe declaration. The audited sets used only Lean's standard logical axioms. They accepted the canonical wrapper witness, the numerical correspondence and the conditional comparison gap. Their objections changed the following claims and code.

1. Wrapper.Step.cut has pure bodies and arguments. It reaches a genuine normal form, but its rules alone cannot establish confluence of the full published system. The paper sets out the separate transfer from Definition 12. Counting contractions in any memory reduction was rejected.
2. At 0161bab the interpretive score is indexed by a typing derivation. Showing that each term has a derivation does not prove independence. At b442507 the added score_unique proves the stronger result across all contexts and result types, using the unique raw trace. No uniqueness of Curry types is assumed. score_decreases, raw_eval, raw_score and raw_decreases now give the direct step theorems.
3. Probe.compare_rank assumes a strict rank and an explicit numerical growth restriction. It compares two activated terms given a sufficient bound on the source. It contains no formal encoding, complexity class or hardness theorem. The paper supplies those separate arguments, including the type graph, sweep bound and normal-form Boolean problem.

## Integrator's recheck

After the amendments, 1f51599 includes an exact audit of 163 public theorems in 20 modules. Mixed.Step covers β and η in all contexts. The explicit shift in η prevents capture. Eval.isolated needs a realizable trace. Invoking just Tr.Good would have been a gap. The theorem price_used supplies the missing rigidity. These details were read against the actual definitions, including the zero-budget truncation and the observation that omits the argument of a visible used cut.

A passing kernel check establishes the Lean statements relative to the given syntax, definitions and standard environment. Source interpretation, literature priority and complexity classifications require their own checks.

## Full memory integration

The confluence worker's first attempt used a nested relation on memory lists. Its substitution induction did not compile. That attempt was left in its separate checkout and excluded from the project tree. The integrator reused the worker's unrestricted term operations and step constructors, then implemented contraction through the leading memory by recursion on the operator. The complete-development triangle, serialization and normal-form uniqueness are in Confluence.lean. The sweep proof in Sweep.lean uses bounds on redex degrees and proves preservation of the exposed-lambda test at high types. Both modules built at 7b8d129. The combined audit at 644409a passed for 210 public theorems in 22 library modules.

The formal sweep is relational. A single pass records typing choices and tests the original operator. At each later pass it can witness another compatible typing for the same external judgment. A fixed decorated derivation and its induced reduct typings are included. Confluence proves that all admitted complete sweeps have the same endpoint. The informal link to the published annotated presentation still requires this reading of its definitions. The source_length theorem takes a typing with a specified degree bound. The small typing graph argument remains outside Lean.

## Second independent reading

A fresh read-only Lean reviewer examined Rigidity, Mixed, the added algebra corollaries, Confluence and Sweep through 644409a. They reported a passing build and replay of the 210 public theorems, and accepted the rigidity, mixed-step and derivation-independence statements. The reviewer noted that runner_price gives the witness while Eval.isolated rules out all intervening prices. Mixed.all_steps transports trace existence to the reduct. Its term-level interpretation uses Eval.unique and total. It does not need an η subject reduction theorem to continue descent.

The reviewer isolated two boundaries. First, the published system is a text with annotated types, while WValue uses a relation on erased terms. The [constructor map](../notes/sweep-map.md) gives the external reading and explains why permitting extra compatible typings cannot change the answer. Second, the original source_length proof required a linearly bounded typing. Commit a997a70 supplies such a typing without constructing a unification graph. Equal types are trimmed uniformly, retaining only the arrow constructors forced by applications and lambdas. This discharges the bound in path_cap and Probe.compare_typed. The external computational complexity classification remains an ordinary argument.
