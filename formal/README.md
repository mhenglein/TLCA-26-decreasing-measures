# Standalone Lean 4 proofs

Run `python3.12 scripts/check_formal.py` from the repository root with Lean **4.33.1** and Lake on the path. The project has no package dependencies. The shorter command `cd formal && lake build` builds the library alone. For a clean replay use the [reproduction protocol](../docs/reproduction.md).

The code uses de Bruijn indices. A context maps indices to types. Every term uses only finitely many of them. Terms carry no types. In `Has Γ t A` the context and result are explicit. The relation `Beta` includes root contraction and closure under lambdas and both application positions. The active stack in `Eval t s d` contains pending arguments. The trace d is finite by construction. Its existence on all typable terms requires proof.

| Main declarations | Meaning |
| --- | --- |
| [Syntax](FrontierResearch/Syntax.lean), [Support](FrontierResearch/Support.lean), [Basis](FrontierResearch/Basis.lean) | `Eval.unique` and `total` make the trace single-valued and total on typed inputs. The type tests refer to finite evaluation, with no hypothesis of full β termination. |
| [Inverse](FrontierResearch/Inverse.lean), [Descent](FrontierResearch/Descent.lean), [Length](FrontierResearch/Length.lean) | `inverse_pair` gives application and substitution inequalities. `all_drop` pays for erased work. `Eval.attain` builds a path. `Eval.longest` bounds every path. `syntaxLaws` in Basis discharges the provisional syntax interface. |
| [Observation](FrontierResearch/Observation.lean), [Envelope](FrontierResearch/Envelope.lean), [Extrema](FrontierResearch/Extrema.lean) | `realize`, `typed_hierarchy`, `optimal` and `sharp` give the observation theorem, two-sided bounds, equality criteria and witnesses. A visible unary node is represented by a true tag with a zero right child. Every term may use a different typing. |
| [Rigidity](FrontierResearch/Rigidity.lean) | `price_used`, `Eval.isolated`, `runner_price` give the gap and its attaining family. The latter indexes length by m + 2. |
| [Profiles](FrontierResearch/Profiles.lean) | `remove` and `prefix_ids` construct witnesses for an entire sequence of later budgets. `tails_iff` and `spectrum_iff` give the exact translation in a fixed context with varying result types. `gap` and `top_two` transport the sharp gap and give both witnesses when at least two units of length remain. |
| [Upper](FrontierResearch/Upper.lean) | `peak_sub` transfers maximality to a substituted occurrence. `band` proves the upper-half restriction for every finite trace coming from a term. `witness` realizes each allowed value. `upper_iff` combines both directions with Profiles for arbitrary budgets. Its coordinate w means Fₖ + 1. |
| [Lower](FrontierResearch/Lower.lean) | `Below` compares the absolute shortfalls from the sharp maximum. `app`, `substituted` and `used` prove monotonicity. `gap` and `endpoints` give Theorem 6A for the shifted count W + 1. |
| [Paint](FrontierResearch/Paint.lean), [Demand](FrontierResearch/Demand.lean) | Bit-marked syntax and a two-number run. `Paint.mark` extracts at most W² + 2W demands from any finite evaluation. The pullback through substitution includes an extra use when necessary. |
| [Shrink](FrontierResearch/Shrink.lean) | `Paint.shrink` maps a marked run with M bits to a typed term of size at most 9M + 1, with the two costs and result type preserved. The free context may change. |
| [Finite](FrontierResearch/Finite.lean) | `evalFuel_of_eval` and `eval_of_evalFuel` prove completeness with enough fuel and unconditional soundness of successful runs. Fuel is spent on the residual child. The secondary measure counts the head and pending syntax. |
| [Spectrum](FrontierResearch/Spectrum.lean) | `small` supplies the cutoff. `check_iff` covers arbitrary size bounds. `test_iff` and `closed_iff` classify unrestricted inputs and closed terms. `spectrum_iff` and `budget_iff` characterize the full lists, including length zero. See the [executable checks](../notes/spectrum.md). |
| [Wrapper](FrontierResearch/Wrapper.lean) | `Wrappers.normal_form` constructs an actual unrestricted normal endpoint by a restricted sequence. The body and supplied argument are pure at each contracted root. |
| [Confluence](FrontierResearch/Confluence.lean) | `FullStep` permits wrappers throughout. Parallel reduction satisfies `Sim.triangle`. Serialization, `confluence` and `all_endpoints` make the count independent of the normalizing route. |
| [Sweep](FrontierResearch/Sweep.lean) | `Pass` tests the original redex and contracts the swept children. `sweep_exists`, `Sweep.normal`, `wrapper_value` and `wrapper_rank` connect the full relational simplification to the trace, bounds, gap and strict descent. `Pass.size` bounds one sweep and `source_length` uses an explicit degree bound on an input typing. |
| [Algebra](FrontierResearch/Algebra.lean) | `Algebra.correspondence` identifies the star of the non-exact interpretation with the zero-budget cost and the constructed endpoint. `score_unique`, `raw_score`, `score_decreases` and `raw_decreases` cover arbitrary typing derivations, contexts, types and β steps. The executable definition is `score` on derivations. The raw extension uses choice and has no claimed runtime. |
| [Comparison](FrontierResearch/Comparison.lean), [Amplify](FrontierResearch/Amplify.lean), [Growth](FrontierResearch/Growth.lean) | `Probe.selector`, `Probe.activated`, `Probe.gap` and `Probe.compare_rank` prove passive selection, tower amplification and numerical separation. The last accepts an explicit source size and length bound and a strict rank of specified growth. |
| [Compact](FrontierResearch/Compact.lean) | `constraints` and `compact` trim an existing typing. `path_cap` proves a tower bound from typability alone. `Probe.compare_typed` removes the separate source bound from the numerical separation theorem. |
| [Mixed](FrontierResearch/Mixed.lean) | `Mixed.Step` adds η to full β. `Mixed.typed` starts a trace and `Mixed.all_steps` gives a strictly smaller one on every step, even without a further typing hypothesis on the reduct. |

## Direct statements for the review copy

The end of [Spectrum.lean](FrontierResearch/Spectrum.lean#L375) uses the actual full-path and sweep predicates together. The result type is quantified inside the existence statement. The context is a function assigning types to free indices. The terms have finite support.

| Declaration | Exact scope |
| --- | --- |
| `Spectrum.coordinates` | For a given typed term and trace, `Longest t n ∧ WValue t w` holds exactly when the trace has length n and zero-budget cost w. |
| `Spectrum.attainable_iff` | Membership in `spectrum n` means there is a term with both coordinates in any specified context, allowing the result type to vary. |
| `Spectrum.small_iff` | A successful test is equivalent to an open witness of size at most $9w^2+18w+1$ in some context. The earlier `small` lemma also preserves the input result type. |
| `Spectrum.closed_pair_iff` | The test is equivalent to one witness of empty free support with a single type valid in every context. No size bound is asserted after closure. |

Run [SpectrumExamples.lean](SpectrumExamples.lean) separately after building the library. The [review guide](../docs/review.md) includes the expected outputs. The explicit search cost in Section 6 is an ordinary upper estimate for the algorithm described there.

## Arithmetic follow-up to C014

Open `FrontierResearch.Arithmetic`. These modules import the published
results unchanged. Let $P=W+1$ and take the maximum shifted price to
be $2^n$ at length $n$. The [research note](../notes/arithmetic.md)
states the algorithm, the cost model and the first unresolved case.

| Modules | What to check |
| --- | --- |
| [Step](FrontierResearch/ArithmeticStep.lean), [Band](FrontierResearch/ArithmeticBand.lean), [Arithmetic](FrontierResearch/Arithmetic.lean) | `through_used` propagates a relation to actual occurrences. `one_step` forces increment or doubling. `band_iff` decides $(3/8,1/2]$. `product_sound` constructs typed witnesses. |
| [Peak](FrontierResearch/ArithmeticPeak.lean), [Ratios](FrontierResearch/ArithmeticRatios.lean), [Two](FrontierResearch/ArithmeticTwo.lean), [Five](FrontierResearch/ArithmeticFive.lean) | `peak_reflect` and `runner_reflect` run backwards through substitution. `ratios` and `two_step` constrain used arguments. `five_iff` decides $(5/16,3/8]$. |
| [Dense](FrontierResearch/ArithmeticDense.lean), [Test](FrontierResearch/ArithmeticTest.lean) | `binary` avoids large shifts when length dominates bit length. `quick` combines the short rules. `residual` bounds where it can defer. |
| [Shape](FrontierResearch/ArithmeticShape.lean), [Half](FrontierResearch/ArithmeticHalf.lean), [Extension](FrontierResearch/ArithmeticExtension.lean), [Quarter](FrontierResearch/ArithmeticQuarter.lean) | `Shape.product`, `mid_used`, `distance_two` and `quarter_iff` give the three forms in the second quarter for $n\ge4$. `product_iff` covers every length strictly above a quarter. |
| [Bits](FrontierResearch/ArithmeticBits.lean), [Affine](FrontierResearch/ArithmeticAffine.lean) | `quarter_test` reduces the factor alternatives to three small divisors and a bit test. `outside` disproves global necessity of products. `ternary` and `reachable` give two constructive interval bounds. |
| [Seven](FrontierResearch/ArithmeticSeven.lean), [Below](FrontierResearch/ArithmeticBelow.lean) | `seven_used` treats ratio $7/16$. With `two_near` from Extension, `below_iff` classifies $[63/256,1/4)$. |
| [Filter](FrontierResearch/ArithmeticFilter.lean) | `product_region`, `filter_sound`, `undecided`, `scaled_gap`, `test_eq`, `closed_iff`, `row_eq` and `six` through `nine`. The input to `filter?` is the original $W$. Only `test` and `row` can enter the fallback. |

After `lake build`, run `lake env lean ArithmeticExamples.lean` from
`formal/`. The [examples](ArithmeticExamples.lean) include direct comparisons
with C014 and display the first ten row sizes. The library proofs of the
rows rewrite by `row_eq` and use kernel reduction. They cover even the
inputs excluded from practical direct comparison.

## Trust boundary

The [checker](../scripts/check_formal.py) verifies the Lean version, local import graph, package manifest, declaration inventory, source guardrails and exact reported axioms. The [audit file](AxiomAudit.lean) asks Lean for transitive dependencies. The [inventory](audit.json) lists each public theorem and its own allowed set. Only `propext`, `Quot.sound` and `Classical.choice` occur. Private helper dependencies propagate through uses. Kernel replay covers every local library module with `leanchecker`. Source scanning follows the repository's declaration style. It is a guardrail, not a parser for arbitrary Lean programs. The kernel, standard environment and installed tools remain trusted.

The [mapping of the published annotated definition](../notes/sweep-map.md) to the relational sweep and the correspondence with Haskell code are ordinary arguments. Lean proves the numerical source bound in `Wrappers.path_cap`. The Boolean input hardness theorem is an external result. The one-redex translation, the algorithmic complexity statements and the width result use ordinary proofs. The Lean separation lemma alone makes no claim about time or binary representations. See the [paper](../paper/paper.pdf).
