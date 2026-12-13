# Mathematical review and responses, 13 December 2026

An independent Codex reviewer read the working TeX through the version at 9f0cdf2 without consulting Lean or earlier reviews. The integrator recorded the review here. Verdict on that version was **major proof expansions needed**. No numerical counterexample was found. This was a request for stronger ordinary arguments, independent of the executable checks.

| Issue | Resolution in the revised paper |
| --- | --- |
| The substitution bonus lacked an explicit quantifier. The descent argument compressed away loss of the final occurrence. | Theorem 2 now quantifies separately over each variable. The mass induction distinguishes neutral syntax before substitution from the possibly non-neutral result. The residual argument tracks the erased term with its local binders and pays for both the erased label and newly charged argument. |
| The sweep proof needed a bound on the argument as well as the body. The parallel relation, triangle and pending saves were implicit. | Theorem 4 now gives the simultaneous invariant, specifies the parallel cases, explains the triangle, and adds the frame-count induction. Commit 7b8d129 also supplies an independent full kernel-checked development. |
| The higher-order relation was only sketched. | Theorem 4 specifies the full set carriers, star and arrow clauses, renaming closure, transport under expansion, and the two abstraction obligations. An order on all semantic functions is unnecessary for this equality proof. |
| The subterm statement lacked a context convention. | Theorem 6 now requires exactly one hole. The proof cannot discard the hole in the syntax of the context. The reviewer checked the second-largest example. |
| The Boolean activation lemma, decision model and membership argument needed detail. | Theorem 7 gives the typed trailing-stack invariant, distinguishes a reduction to a yes-set from a decision algorithm, and uses ordinary Curry syntax. The evaluator computes the length directly from both children. Its visited syntax, arithmetic cost and an elementary upper bound on mass are made explicit. |
| The reviewer tentatively counted two new nodes when packaging the only redex. | The count remains three. The original head N still occurs once as the operand. The new application, lambda and variable occurrence p are all additional nodes. E002 checks all three on the finite test family. |
| Common types for the Boolean vectors, the η rule and complexity of the mixed measure needed spelling out. | Proposition 8 names the selector and bit types. Proposition 9 uses explicit freshness and explains the residual cases. Theorem 7 bounds the mass. The reviewer accepted the width test and the one-root construction in substance. |
| Exactness is prior work. | The opening identifies the exact results and states only numerical agreement at the limit. The source inventory distinguishes the older exact functional, the later exact wrapper variant and the non-exact algebra. |

These checks address mathematical meaning and exposition. A finite experiment cannot discharge the universal claims. The [formal review](lean.md) and [other counterexample checks](reduction.md) have separate scopes.

## Second mathematical reading

A different Codex reviewer read the revised manuscript through 820876f without opening the Lean files. They accepted the type-trimming argument after its addition and found no conflict with the numerical claims in their small cases. They requested four further checks.

- **Theorem 2.** The new residual lemma separates copies of an argument step from a step in the body. The former gives a sum over all copies. The latter carries the lost variable into the erased label and gives the extra argument cost in the same inequality. Decrease at budget zero justifies applying induction at every intermediate copy.
- **Theorem 6.** Equality propagates along every edge from the hole to the root by contextual closure. We give the induction on application mass for all budgets, including why appending a trailing argument preserves the head charge and lowers the mass in the recursive call.
- **Theorem 7.** The identity translation changes the source size. We now explicitly reset the term, size and tower bound and reapply the trimming argument before choosing the amplification height. The increase by four in the constant covers only the final package. The new text checks every translated application has a variable head.
- **Proposition 8.** The reviewer proposed 5m + 2. Under the stated node convention each Church Boolean has exactly three nodes, two abstractions and one variable. One application per bit and two nodes for the outer abstraction and its head give 4m + 2. E002 checks this count on expanded terms. The proposition now spells out the count.

These are changes to the ordinary arguments. No Lean statement, code or experimental baseline changed.

The second reader then rechecked the modified arguments and found the material objections resolved. They agreed on the expanded Boolean count. I made their remaining suggested arithmetic step explicit, from s sweeps to height 2s + 5. I also recorded the linear size formula for the translated Boolean. A separate [issue 6](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/6) check covers 667 closed Boolean sources through ten nodes and both argument orders at height zero. It is a bounded check of the identity translation, outside the two acceptance experiments.
