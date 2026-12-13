# 2026-12-13. Comparing two ranks

Issue #4. Try to refute the idea that a compact output always permits elementary comparison.

Start with Nguyen, LMCS 2024, Theorem 3.1. Test a closed B at Bool = o → o → o. Put M = B x y with two different atomic variables. Substitute two closed normal functions H and C for x and y, then supply a single closed normal argument D. Claim L(M[H,C] D) = L(M) + L(S D), where S is the function chosen by the normal form of B. Hidden computations in the discarded branch are the main risk. Prove passive substitution under every binder by induction on Eval. Only the selected variable can meet D, which stays on the outer stack. Swap H and C for the other input.

Use normal forms H = λg.g D_(h-2) ... D_0 I z, D = D_(h-1) and C = λg.z. Here z is a closed normal identity at a new ground carrier, I the identity on the carrier and each D_i the squaring combinator at the indicated level. Check the exact indexing. Activation of H exposes at least tower(h) identity steps. C D has length one. Bound L(M) independently by W through explicit degree-sweep size bounds. Choose h polynomial in the input syntax size (or elementary for annotated terms). This should separate the two outputs of *any* natural-valued rank bounded above by a fixed elementary function of input size and L. The complexity reduction is an ordinary proof. Audit precisely which semantic and arithmetic parts are formalized. Check literature on comparing derivation lengths.

## Outcome

The final indexing uses D_h as the supplied argument and D_(h−1) through D_0 inside the function. Activation yields at least T_(h+1). The typing argument was shortened by retaining only the arrow constructors required by the syntax. See [Compact](../formal/FrontierResearch/Compact.lean). This proves the numerical comparison under only the rank conditions and an atomic typing. The input complexity theorem and the packaging as a single redex remain ordinary proofs.
