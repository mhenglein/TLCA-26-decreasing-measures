# Standalone Lean 4 proofs

Run `python3.12 scripts/check_formal.py` from the repository root with Lean **4.33.1** and Lake on the path. The project has no package dependencies. The shorter command `cd formal && lake build` builds the library alone. For a clean replay use the [reproduction protocol](../docs/reproduction.md).

The code uses de Bruijn indices. A context maps indices to types. Every term uses only finitely many of them. Terms carry no types. In `Has Γ t A` the context and result are explicit. The relation `Beta` includes root contraction and closure under lambdas and both application positions. The active stack in `Eval t s d` contains pending arguments. The trace d is finite by construction. Its existence on all typable terms requires proof.

| Main declarations | Meaning |
| --- | --- |
| [Syntax](FrontierResearch/Syntax.lean), [Support](FrontierResearch/Support.lean), [Basis](FrontierResearch/Basis.lean) | `Eval.unique` and `total` make the trace single-valued and total on typed inputs. The type tests refer to finite evaluation, with no hypothesis of full β termination. |
| [Inverse](FrontierResearch/Inverse.lean), [Descent](FrontierResearch/Descent.lean), [Length](FrontierResearch/Length.lean) | `inverse_pair` gives application and substitution inequalities. `all_drop` pays for erased work. `Eval.attain` builds a path. `Eval.longest` bounds every path. `syntaxLaws` in Basis discharges the provisional syntax interface. |
| [Observation](FrontierResearch/Observation.lean), [Envelope](FrontierResearch/Envelope.lean), [Extrema](FrontierResearch/Extrema.lean) | `realize`, `typed_hierarchy`, `optimal` and `sharp` give the observation theorem, two-sided bounds, equality criteria and witnesses. A visible unary node is represented by a true tag with a zero right child. Every term may use a different typing. |
| [Rigidity](FrontierResearch/Rigidity.lean) | `price_used`, `Eval.isolated`, `runner_price` give the gap and its attaining family. The latter indexes length by m + 2. |
| [Wrapper](FrontierResearch/Wrapper.lean) | `Wrappers.normal_form` constructs an actual unrestricted normal endpoint by a restricted sequence. The body and supplied argument are pure at each contracted root. |
| [Algebra](FrontierResearch/Algebra.lean) | `Algebra.correspondence` identifies the star of the non-exact interpretation with cost zero-budget and the constructed endpoint. `score_unique`, `raw_score`, `score_decreases` and `raw_decreases` cover arbitrary typing derivations, contexts, types and β steps. The executable definition is `score` on derivations. The raw extension uses choice and has no claimed runtime. |
| [Comparison](FrontierResearch/Comparison.lean), [Amplify](FrontierResearch/Amplify.lean), [Growth](FrontierResearch/Growth.lean) | `Probe.selector`, `Probe.activated`, `Probe.gap` and `Probe.compare_rank` prove passive selection, tower amplification and numerical separation. The last accepts an explicit source size and length bound and a strict rank of specified growth. |
| [Mixed](FrontierResearch/Mixed.lean) | `Mixed.Step` adds η to full β. `Mixed.typed` starts a trace and `Mixed.all_steps` gives a strictly smaller one on every step, even without a further typing hypothesis on the reduct. |

## Trust boundary

The [checker](../scripts/check_formal.py) verifies the Lean version, local import graph, package manifest, declaration inventory, source guardrails and exact reported axioms. The [audit file](AxiomAudit.lean) asks Lean for transitive dependencies. The [inventory](audit.json) lists each public theorem and its own allowed set. Only `propext`, `Quot.sound` and `Classical.choice` occur. Private helper dependencies propagate through uses. Kernel replay covers every local library module with `leanchecker`. Source scanning follows the repository's declaration style. It is a guardrail, not a parser for arbitrary Lean programs. The kernel, standard environment and installed tools remain trusted.

The interpretation of published definitions, the typed degree-sweep proof and correspondence with the Haskell equations are ordinary arguments. So are the Boolean input hardness theorem, the source bound, the one-redex translation, the algorithmic complexity statements and the width result. The Lean separation lemma alone makes no claim about time or binary representations. See the [paper](../paper/paper.pdf).
