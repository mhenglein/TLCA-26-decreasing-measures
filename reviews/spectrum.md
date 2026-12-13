# Internal review of the full spectrum

The mathematical question was whether the same test covers every longest β length and every original wrapper count, including open terms of unrestricted source size. The new proofs are at `e911d1c14f48d973800729f93bd15a1ac590370b` relative to `c9a7e05`. The working paper uses Theorems 6A–6C so that the numbering of the earlier comparison results stays unchanged.

## Lean source reading

An independent read-only reviewer inspected [Paint](../formal/FrontierResearch/Paint.lean), [Demand](../formal/FrontierResearch/Demand.lean), [Shrink](../formal/FrontierResearch/Shrink.lean), [Lower](../formal/FrontierResearch/Lower.lean), [Finite](../formal/FrontierResearch/Finite.lean) and [Spectrum](../formal/FrontierResearch/Spectrum.lean). The reviewer found no soundness issue.

- `unrename`, the two lift identities and `pull` undo index shifts and preserve the demanded marks across substitution. `extract` keeps the length and unpruned cost separate. The use bit needs a surviving occurrence even when that copy carries no other demand.
- `R.replace` and `R.plug` implement substitution for compressed pieces. `lower`, `fill` and `compress` establish typing. `simulate` uses the initial marked segment of the stack and prices the other arguments independently. The open size bound is $9(w^2+2w)+1$. The term and free context can change. The result type can be retained at this step.
- The shortfall comparison, the numerical exclusion and the two endpoints use applicable length and subterm hypotheses. The fuel evaluator has unconditional soundness for successful results. Completeness assumes enough fuel, supplied by the proposed count.
- `cover` trims and renames a whole typing consistently. `close_all` produces a witness of empty support in every context. Its result type may change. The final arithmetic shortcuts, the membership test and the translation by budget have the intended quantifiers.

The source reader did not run a build. The integrator ran the Lean audit and kernel replay separately. See the [axiom inventory](../formal/audit.json), [independent small checks](../notes/spectrum.md) and [scope of the wrapper correspondence](../notes/sweep-map.md). These are internal checks. Priority and external peer review remain open.

## Mathematical reading and response

A second reviewer read the paper independently of Lean and of the code review. The first reading accepted the upper formula but found the lower gap and completeness argument too compressed to certify. We revised the paper before publication.

- The lower gap needs both directions of comparison between a residual and its used argument. Shortfall monotonicity alone does not imply that the residual costs at least as much. Theorem 6A now derives the latter separately from the application inequality and a shifted **syntax** copy. That copy need not itself be a trace child.
- Theorem 6B now states the demand invariant for every larger marking of the same head and stack. The proof handles stack transfer, binding a marked occurrence, multiple copies, the erased case and preservation of the last use. A copy carrying no demand can lose all its marks by the induction hypothesis on the whole residual. This makes no claim that the copy originally cost zero.
- The revised substitution and simulation lemmas specify which representations are ready for use and which arguments must be priced separately. The marked contraction rule requires both the head lambda and application bit. Thus an unmarked lambda can be entered only at an empty stack.
- Theorem 6C distinguishes the finite search context from the target context. The proof explains why a map identifying free names does not capture variables or change a use bit. After a successful search, closing the witness preserves both numbers.

The mathematical reader checked the revision at [4d21cc7](https://github.com/mhenglein/TLCA-26-decreasing-measures/commit/4d21cc742e7d73a2c30b9db3ffaa3f0452d32085). The gap argument and induction structure passed that reading. Two further clarifications followed.

- For the demand set itself, $Q\le M$ by assigning a distinct marked position to every item counted in $Q$. The size argument charges $M$ directly. Only a marked variable can pay for two retained nodes, its own occurrence and its binder.
- A map on free variables must avoid capture. The paper now specifies fresh binder names as well as the equivalent lifting rule used in Lean. Mapping a free $x$ to $z$ under a binder named $z$ without first renaming the binder would be unsound.

The reader rechecked these two changes in the final source and confirmed that they resolve both objections. The Lean proofs are unchanged.
