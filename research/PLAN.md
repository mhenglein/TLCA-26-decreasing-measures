# Research routes

2026-12-13. Issue #1. Base 4c76651. All claims below start as questions.

1. A001. Check the original sources and priority. Derive the head equations of W directly from wrapper normalization. For a head redex with argument u and contractum r including trailing arguments, test W = 1 + W(r) + W(u). The memory must cross the spine. Confirm with a separate evaluator.
2. A002. Prove the corresponding longest-path equations by a cost semantics. Charge erased arguments in full and vary the surcharge on used ones. The danger is an inner reduction deleting the last occurrence of a binder. Prove a strengthened erasure inequality or find a counterexample. Prove existence independently of beta termination, then derive all-step descent, tight bounds, equality cases and witnesses. Check the relationship with exact functionals before claiming novelty.
3. A003. Bound the cost of explicit representations and investigate how much comparison or composition can recover from a compact rank. Seek a theorem independent of normalization cost. Use precise encodings and challenge lower bounds with compressed ordinal codes.
4. Test against direct reduction and independent degree sweeps on small terms. Seek independent reviews and use Lean to check the general arguments at their actual semantic boundary. Rebuild in a clean clone. Leave extensions and priority explicitly open where appropriate.
