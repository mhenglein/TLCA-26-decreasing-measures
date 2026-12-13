# 13 December 2026. How the published W enters the theorem

This is a mathematical reading of [Barenbaum and Sottile, FSCD 2023](../sources/FSCD2023-11.pdf), Definitions 1, 5, 12. The corresponding Lean files are [Wrapper](../formal/FrontierResearch/Wrapper.lean), [Confluence](../formal/FrontierResearch/Confluence.lean) and [Sweep](../formal/FrontierResearch/Sweep.lean).

**Syntax.** Use de Bruijn indices relative to the list of enclosing binders and a fixed indexing of free variables. Keep types in the typing judgment. Erase type annotations from the term. Multiple ground atoms may be sent to the same base, preserving arrow constructors and heights. Write a save as `M.save`. The innermost payload comes first in the list supplied to `memory`. A term whose head after removing outer saves is a lambda is exactly one for which `blocked` is false. Count includes both the saved term and its contents, adding one for the save itself.

**Reduction.** Under an abstraction, lift the simultaneous substitution by fixing the newest index and shifting older images. Saves bind nothing, so substitute in both children. This gives precisely the ordinary capture-avoiding substitution up to renaming of binders. In particular, after contracting an application the fresh save is inside the operator's previous list of saves. The five context constructors allow a step in every child. This is `FullStep`. The narrower `Step` only constructs an endpoint. Its inclusion is proved by `Step.full`.

**One sweep.** Fix the source typing. Suppose redex degrees are at most D = d+1. The judgment `Pass d Γ t A v` relates the input to the output. The index d is the remaining bound. Relate the result of the published degree-D simplification to this judgment by induction on the annotated tree.

| Original case | Constructor and reason |
| --- | --- |
| Variable | `Pass.var` |
| Abstraction | `Pass.lam` on the body with extended context |
| Save or memory entry | `Pass.save` on both children. Iteration preserves list order. |
| Application whose operator is blocked | `Pass.app` using its first guard, even if simplifying the operator exposes a lambda |
| Exposed operator of another degree | Its original degree is at most d, so use the second guard of `Pass.app`. |
| Exposed operator of degree D | Simplifying the operator preserves the outer lambda and list of saves by the lambda and save cases. `Pass.cut` substitutes the simplified argument in the simplified body and saves a copy before restoring the simplified list. |

These cases use the original operator, including its original type. No new redex is swept in that pass. The substitution lemma bounds both already-swept children by d and requires the argument type to have height at most d. The type of the contracted result also has height at most d. This gives the induction invariant of `Pass.bound` and the fixed induced reduct typing for the next pass, by the same constructor induction.

**Iteration.** Start at the maximum redex degree of the chosen derivation. Repeat the preceding correspondence with its induced typing at each lower degree, including degrees with no such redex. At degree zero use `Sweep.done`. The resulting endpoint therefore gives a witness to `WValue` with exactly the published count. The relational version admits other choices of compatible typings and larger starting bounds. Every such completed sweep is reachable and normal by `Sweep.normal`. Confluence forces the same endpoint by `unique_normal`. Thus including those choices cannot change the number. No claim of a one-to-one match between annotated derivations and Lean proof objects is required.

**Example.** For the two nested identities on base x there is just one positive degree. Simplifying the inner application saves x. The outer application substitutes the simplified inner result and saves it again. This yields three saves, even though there are only two steps if the inner redex is contracted first. The independently implemented structural sweep in E001 also checks the order with distinct payloads.

The kernel verifies the formal relations, their totality on typed inputs, their unique endpoint and their numerical consequences. Identifying the notation in the published paper with these constructors is an ordinary source check.
