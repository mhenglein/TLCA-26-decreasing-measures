# Two arithmetic bounds for the original spectrum

15 December 2026 · [Issue 18](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/18) · [Base](https://github.com/mhenglein/TLCA-26-decreasing-measures/tree/a6c1890224f60a5bb327085a8398007b8f8dfdb9)

**Ordinary proof and finite computation.** For each length $n$, let $R_n$ contain the shifted prices $P=W+1$ of all simply typed terms of longest full β length $n$, with varying types. We compute a lower set $D_n$ and an upper set $B_n$. The theorem is

$$
 D_n\subseteq R_n\subseteq B_n.
$$

Equality of the bounds is a certificate for a whole row. At any length, a member of $D_n$ is feasible and a price outside $B_n$ is impossible. A price in the difference is **deferred**. The theorem works without input rows from E003, C016 or the [band argument](band.md). [C014](../../../research/claims/C014.md) gives the same membership problem for closed terms.

The [length-fifteen extension](fifteen.md) refines the occurrence and path checks and uses the same lower rules with additional contexts. This note describes the original full-table calculation through fourteen.

## Constructive direction

[lower.py](lower.py) starts with a ground hole and a fresh ground variable $z$. Each context has one syntactic hole, takes a ground input, and adds $k$ to its length while taking its shifted price $A$ to $sA+b$. Use exactly the following operations, avoiding capture.

* At cost zero the hole has coefficients $(1,0)$.
* In one additional unit, $(\lambda x.C[x])\,[-]$ increments $s$ because the cut is used. Alternatively $(\lambda y.z)\,C[-]$ increments $b$ by erasure.
* Composition adds costs and composes the two affine maps. The cost-zero map is the identity, so only positive splits need to be generated.

These assertions follow directly from the head equations below. In particular the erasing construction still contains the hole in its argument. Inserting $z$ gives every $s+b$ in the first construction. We can close over $z$.

There is a second construction. Let $I$ be identity and use powers for nested applications. Choose $\ell,a,b\ge0$, $0\le i\le a$, $0\le j\le b$. Use $y,z$ of ground type and $x$ an endomorphism of that type. Put

$$
 U=\lambda x.I^j\big(x^{b-j}((\lambda y.I^i(x^{a-i}y))\,z)\big),\qquad
 M=\lambda z.(\lambda f.I^\ell(f\,I))\,U.
$$

With $x$ neutral, $U$ has length $i+j+1$ and price $(2^i+1)2^j$. After substituting $I$ for $x$, every formerly neutral application of $x$ doubles the argument price in one step. The body now has length $a+b+1$ and price $(2^a+1)2^b$. The application $U\,I$ adds one to each number whether or not $x$ occurs. The remaining identities and the outer used cut give

$$
 n=\ell+a+b+3,\qquad
 P=\big((2^a+1)2^b+1\big)2^\ell+(2^i+1)2^j.
$$

This proves sufficiency for every parameter choice.  At length twelve the second adds exactly five shifted prices to the first.

| $P$ | $\ell$ | $a$ | $b$ | $i$ | $j$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 551 | 0 | 4 | 5 | 1 | 1 |
| 557 | 0 | 4 | 5 | 1 | 2 |
| 659 | 4 | 2 | 3 | 1 | 0 |
| 689 | 0 | 2 | 7 | 1 | 4 |
| 737 | 0 | 2 | 7 | 1 | 5 |

Finally allow two variations.

* Replace $I^\ell$ on the outside by the tripling context $(\lambda v.I\,v)\,[-]$ at cost two. Thus replace $2^\ell$ by 3 in the price and $\ell$ by 2 in the length. At $(a,b,i,j)=(5,3,4,2)$ this gives shifted price $3(264+1)+68=863$ at length thirteen.
* For an affine context $C$ of cost $k$ and coefficients $(s,b)$ use $\lambda z.(\lambda f.I^\ell(f\,(I\,z)))\,(\lambda x.C[x])$. Its saved price is $s+b$. The argument $I\,z$ has price two and length one. The application of the saved function has price $2s+b+2$ at length $k+2$. Thus $P=2^\ell(2s+b+2)+s+b$ at length $k+\ell+3$. For $(k,s,b,\ell)=(5,12,3,5)$ this gives $943$. Take three times the result of erasing $I^2[-]$ with a constant ground body.

All the displayed constructions together define $D_n$.

### Further contexts for testing length fourteen

The following extensions preserve the inclusions. First allow a ground argument $I^m z$ for $m\ge1$ in place of $I\,z$ in the last variation. This replaces the price by $2^\ell((s+1)2^m+b)+s+b$ at length $k+\ell+m+2$. Also double or triple a constructed term at cost one or two.

For the remaining construction use ground contexts $C,B,D$ with coefficients $(a,0),(b,0),(g,0)$ at costs $k,l,d$. Choose $e\in\{0,1\}$ and $c,h\ge0$. Write $E_0[y]=y$ and $E_1[y]=(\lambda v.z)y$. Take

$$
 U=\lambda x.I^h\big((\lambda y.C[x(E_e[y])])\, B[x^c z]\big),\qquad
 M=\lambda z.(\lambda f.D[f\,I])\,U.
$$

Here $x$ has type ground to ground. Before substitution $x$ is neutral, so $B[x^c z]$ has shifted price $b$ and $E_e$ adds $e$. The $y$ cut always uses its argument. Thus $U$ has shifted price $S=2^h(a(b+e)+b)$. With $x=I$ the new inner argument price becomes $b'=2^c b$ and the identity around $E_e$ doubles its price. The instantiated body therefore gives $Q=2^h(2a(b'+e)+b')$. Its length is $h+1+k+1+e+l+c$. The application $U\,I$ and the outer used cut add two steps, so the final pair is

$$
 n=k+l+d+e+c+h+4,\qquad P=S+g(Q+1).
$$

For example, at length fourteen take $(k,l,d,a,b,g,e,c,h)=(0,5,2,1,32,3,1,0,2)$. Then $S=260$, $Q=392$ and $P=1439$. A previous construction list ended at 1438 before its first omission. This witness shows again why that omission could not certify a gap.

## An inequality for substitutions

In the necessary direction use **unshifted** vectors $p(T)=(L(T),W(T))$. They compare and add componentwise. Write $0=(0,0)$. Applications associate to the left. We use the following established facts.

1. Strip outer abstractions. A variable followed by arguments (a neutral term) has vector the sum over the arguments. A leading cut $(\lambda x.B)\,U\,\vec V$ has residual $B[U/x]\,\vec V$ of vector $r$, saved argument $U$ of vector $u$, and use bit $e=[x\in FV(B)]$. Its vector is
   $$
   K(r,u,e)=(1+r_L+(1-e)u_L,\ 1+r_W+u_W).
   $$
   These [trace equations](../../../formal/FrontierResearch/Syntax.lean) give the [full length](../../../formal/FrontierResearch/Length.lean) and [original wrapper count](../../../formal/FrontierResearch/Sweep.lean) by `wrapper_value`. The [head decomposition](../../../formal/FrontierResearch/Heads.lean) keeps the entire pending spine. With $e=1$ a renamed copy of $U$ occurs in that residual. Both children have strictly smaller length even in the used case.
2. By [inverse_pair](../../../formal/FrontierResearch/Inverse.lean) at budget zero and at stabilized budget, $p(FU)\ge p(F)+p(U)$ and substitution does not decrease vectors. A substitution for a variable that occurs increases each coordinate by at least the corresponding coordinate of its image. Thus $L((\lambda x.B)U)\ge 1+L(B)+L(U)$. If an application and one child have equal length, they have the same vector by [price_app](../../../formal/FrontierResearch/Rigidity.lean). A zero-length vector is zero by the envelope.

All substitutions are capture avoiding. We can work throughout with well-typed inputs and type-respecting substitutions, renaming binders fresh before opening them. All terms used in decompositions are then typed in the relevant contexts, so their finite evaluations exist. When a subterm is under extra binders, weaken the substitution to fix those names. Consistent fresh renamings preserve both coordinates.

For a substitution $\sigma$ put $\Delta(T)=p(\sigma T)-p(T)$. We need the following stronger form of monotonicity.

$$
\begin{aligned}
 \Delta(FU)&\ge\Delta(F)+\Delta(U), &&\text{(1)}\\
 \Delta(B[U/x])&\ge\Delta(B)+[x\in FV(B)]\Delta(U). &&\text{(2)}
\end{aligned}
$$

In (2), $x$ is fixed by $\sigma$ and fresh for its other relevant images and $U$. In particular (1) implies that under the same substitution the increase on any syntactic subterm is bounded by the increase on the whole.

**Proof.** Induct on the length after both transformations, meaning $L(\sigma(FU))$ in (1) and $L(\sigma(B[U/x]))$ in (2). First prove (1) for this length, then (2), with structural induction on $B$ in equal-length recursive calls to (2).

For (1), a neutral $F$ gives equality before substitution in the application bound, which suffices. If $F$ already has a leading cut, strip that same cut from $F$ and $FU$. The saved contribution and use bit coincide on the two sides before substitution, and again after substitution. The residuals differ by the last application to $U$, so (1) at smaller length gives the result. For $F=\lambda x.B$ with an erased binder, growth is additive. For a used binder apply (2) at the smaller residual length. The extra saved contribution in the W coordinate is nonnegative.

For (2), a variable or an abstraction is immediate or reduces to its body. A leading cut in $B$ remains a cut with the same bit in all four evaluations, by freshness. Apply (2) to the residual including its pending arguments and to the saved argument at strictly smaller transformed lengths. The residual and saved contributions combine by $K$. If $x$ occurs in the saved argument of a used cut, it occurs in the residual too. Thus even the length coordinate, which omits that saved argument, pays at least once for $\Delta(U)$ whenever required.

It remains to handle $B=y\,B_1\cdots B_m$. Write $C_j=B_j[U/x]$. When $y=x$, apply (1) repeatedly along $U\,C_1\cdots C_m$ to obtain at least $\Delta(U)+\sum_j\Delta(C_j)$. This suffices by induction since $\Delta(B)=\sum_j\Delta(B_j)$. When $y\ne x$, apply (1) with the **different substitution** $[\,\sigma U/x\,]$ along the spine $(\sigma y)(\sigma B_1)\cdots(\sigma B_m)$. This proves
$$
 p(\sigma(B[U/x]))-p(\sigma B)
 \ \ge\ \sum_j \big(p(\sigma C_j)-p(\sigma B_j)\big).
$$
Before $\sigma$ the corresponding difference is exactly $\sum_j(p(C_j)-p(B_j))$ by neutrality. Subtract to get $\Delta(B[U/x])-\Delta(B)\ge\sum_j(\Delta(C_j)-\Delta(B_j))$. Apply the induction hypothesis to each $B_j$. All prefixes and arguments have transformed length at most the current bound by the application inequality. This closes the induction.

## A substitution adding one step

Here is a further necessary condition. Write $P(T)=W(T)+1$. If $\Delta_L(T)=1$, then
$$
   P(\sigma T)\le 2P(T).
$$
In case of equality, **every subterm $V$ with $\Delta_L(V)>0$ also satisfies $P(\sigma V)=2P(V)$**. The positive-growth restriction is essential. Replacing a neutral head by $I$ in $x\,V$ can double the whole price with $V$ unchanged.

First, zero length growth implies zero price growth. Each occurring replacement then has length zero by the substitution bound. Fix variables outside the support, and use [normal_sub](../../../formal/FrontierResearch/ArithmeticStep.lean) on this normal substitution.

Prove the one-step bound by induction on transformed length, breaking ties by source size. Abstractions are transparent. For a head cut both child growths in length lie in $\{0,1\}$ by (1) on the occurrence when used, and by summation when erased. Shifted prices add across the cut. Induction gives the bound, and equality requires both children to grow and double by positivity of their prices. In particular equality is impossible for an erasure.

For a neutral application $F\,U$, if either immediate child grows, (1) forces exactly one to grow by one. The transformed length must equal the sum of transformed child lengths by the application inequality and the old neutral sum. In this case W also adds. Indeed a bare lambda costs a strict extra step, neutral applications add, and a common leading cut can be peeled from the application and function, preserving both differences. Thus the change in price is that of the growing child, at most its old shifted price and hence at most the whole old price. Equality forces that child to double.

Otherwise neither child grows, and the transformed application has one extra step beyond the sum. Its function cannot still be neutral. The old neutral prefix $F$ cannot have received any arguments. Otherwise a positive-length replacement of its head, or a normal lambda consuming the first argument, would already increase its length. Therefore $F$ is a single variable replaced by a normal lambda. The argument now has its original length and price. By [one_app](../../../formal/FrontierResearch/ArithmeticStep.lean) the new price is that argument price plus one or twice the argument price. Both meet the bound. A single variable of growth one has shifted price two by the envelope. This finishes the bound.

To propagate equality prove the statement for the two immediate children of an application by induction on transformed length. The neutral case was proved above. At a bare lambda cut the saved argument grows and doubles, so the function cannot grow by (1). For a common leading cut the whole has residual $G\,U$ and saved argument $K$, and its function has residual $G$ and the same saved argument $K$. The cut must be used and both $G\,U$ and $K$ grow and double. Since $K$ occurs in $G$, (1) implies that $G$ grows. Apply the immediate-child induction to $G\,U$ at smaller transformed length. It gives doubling of $G$ and of $U$ if the latter grows. The function then doubles by adding the prices of $G$ and $K$. This proves the application assertion. Descend to any growing subterm using (1) at each edge and transparency under abstractions.

The lemma is special to one unit of length growth. For instance put $D=\lambda x.I^3 x$, $V=I^3 z$. Replacing the neutral head $y$ by a suitably typed identity in $y\,D\,V$ increases the length by two but takes the price from $15$ to $80>4\cdot15$.

## Necessary direction

[bounds.py](bounds.py) operates only on vectors and finite sets. For an output vector $d$ the following are **inclusions**. A table may have additional entries.

| Table | Entries it must contain |
| --- | --- |
| heads | $(r,u,e)$ for every leading cut of vector $d$ |
| app | $(v,w)$ for any application of vector $d$ with children of vectors $v,w$ |
| common | such a pair whenever the function already has a leading cut |
| prefix | the vector of every prefix, as defined below |
| occ | the vector of every protected syntactic subterm of every term of vector $d$ |
| pre, indexed by $t$ | $p(B)$ whenever $x$ occurs free in $B$, $p(T)=t$ and $p(B[T/x])=d$ |
| spine, indexed by $t$ | the same obligation restricted to $B=x\,B_1\cdots B_m$, allowing $m=0$ |

Compute in increasing length. The row at $n$ is a set of vectors with first coordinate $n$. Add one to the second coordinates on return to give $B_n$. At each length proceed in the following order.

**Row and heads.** At zero, insert the zero vector. For positive lengths take all sums of pairs from strictly positive shorter lengths adding to $n$, retaining the ordered splits as neutral pairs. Include all $K(r,u,0)$ from lengths adding to $n-1$, and $K(r,u,1)$ for $r$ from length $n-1$ and $u$ in its occurrence table. Retain all these cut triples. The head equations and the surviving syntactic occurrence prove coverage. A neutral side of length zero or a transparent abstraction merely repeats the other vector, so one can descend through the source syntax until a listed case is reached.

**Applications and occurrences.** For $d$ insert the neutral pairs and $(0,d),(d,0)$. For each cut triple $(r,u,e)$:

* When $e=0$, add $(r,u)$ for the bare lambda case. When $e=1$, add $(f,u)$ for each $f$ in the pre table of $r$ at $u$. These include the unsubstituted body's vector.
* For each $(g,t)$ in the application table of $r$, insert $(K(g,u,e),t)$ in both app and common, requiring $u$ in the occurrence table of $g$ if $e=1$. Indeed, peeling the same leading cut from a function and its application leaves residuals $G$ and $G\,T$. The occurrence is already present in $G$ when used.

These are all head forms of a function. A subterm occurrence is **protected** when none of its free names is bound along the path from that occurrence to the root. In a used cut a copy of its saved argument is protected in the residual by capture avoidance. Protection is inherited on restricting the path to a smaller enclosing subterm.

A prefix is obtained by taking the function child of an application zero or more times. The prefix table starts with $d$ and includes each strictly shorter function child's prefix table. Equal-length left edges preserve the vector and are handled by induction on syntax, as are transparent outer abstractions for the occurrence table. Every prefix is protected. To cover other protected occurrences start with zero and the prefixes, and take the following unions over possible head forms.

* For a neutral split with both lengths positive include both occurrence tables. With a zero side, the other child retains the whole vector, so syntax induction covers it and the zero side contributes only zero. For a bare lambda cut include the saved argument's occurrences and the intersection of the function's occurrences with those in the residual. The function itself is already a prefix. Any proper protected occurrence within its body is independent of the binder and therefore survives, still protected, after instantiation. At an erasure the function and residual have the same vector.
* For a common cut, let $V$ be the function, $U$ its leading saved argument, $G$ its earlier residual, and $T$ the final argument. Include all occurrences of $T$ and the intersection of the occurrences of $V$ with the union for $G$ and $U$. Indeed a protected occurrence in $V$ which is not a prefix lies either inside $U$, inside a pending argument, or strictly inside the body of the head lambda. In the last two cases it survives in $G$. If $V$ has the whole vector, its occurrences are covered by the syntax induction, and $T$ has vector zero.

These unions justify the occurrence rule without assuming that arbitrary separately feasible children can coexist. In the code only the occurrence table, not the prefix table, is needed to form a subsequent used-cut triple.

**Preimages and spines.** Fix a replacement vector $t$. In the rules below, a child can either be unchanged with no occurrence or have a preimage at $t$. Require at least one occurrence overall. A spine prefix always carries an occurrence. The code iterates over available keys rather than over separate replacement terms. Different representatives of a key may be combined, giving an upper bound.

* Enter zero in the spine table at $t=d$, for the bare variable. Enter $d$ there at $t=0$, for an inert head on an argument. Copy every spine entry into pre.
* For a source neutral application whose head differs from $x$, the substituted application remains neutral. Thus for each $(v,w)$ in app with $v+w=d$, add to pre the sums of old child vectors according to the preceding rule.
* For a source spine ending in an application, let $(v,w)$ in app describe its substituted children. Take a prefix preimage $q$ from the spine table of $v$ at $t$ and an old last argument as above. Insert their sum in the spine table, subject to the following check. If $v+w\ne d$, require either $q=0,\ v=t$, or both $q_L<v_L$ and $(v,w)$ in common. Indeed the first alternative covers an empty argument list on the prefix. A nonempty prefix becomes an application and cannot remain neutral in the nonadditive case. Therefore its head is a cut shared with the whole. If $T$ has positive length it adds at least that length to the old prefix. If it has length zero it must then be a lambda, and consuming its first argument adds at least one step. Further applications cannot lose length relative to the sum of their children.
* For a source with a leading cut the same bit survives substitution. Given $(r,u,e)$ in heads take old vectors $r_0,u_0$ as above and enter $K(r_0,u_0,e)$ in pre. If used, require an occurrence in the residual, $u_0$ in its old occurrence table, and $u-u_0\le r-r_0$. The latter follows from (1) on the saved subterm, even inside binders. Moreover if the residual gains one step and doubles its shifted price, a growing saved argument must also double by the preceding lemma. An occurrence in the saved argument forces one in the residual when used. For an erasure it can be confined to the argument. Commutation of substitution with fresh instantiation identifies both old children.

In the application rules the implementation skips pairs containing $d$. Here is why. Induct on the original syntax inside the induction on transformed length. If the prefix has vector $d$, the final argument has vector zero even before substitution. Its removal preserves the source vector. The prefix either contains $x$ already, or the occurrence is confined to work of length zero, forcing $t=0$ and the unchanged answer $d$. If the last child has vector $d$, the same reasoning applies to a neutral head different from $x$. For an $x$-headed spine with this last child, the transformed prefix has length zero, so $T$ is normal. A lambda would already add a step when applied, either in the prefix or on the last application. Thus $T$ is normal neutral. Substituting such a term preserves both coordinates everywhere. This follows by induction through the head equations since neutral heads remain neutral with only additional normal arguments, and cuts keep their bits. Hence the entry $d$ at $t=0$ covers this case as well. Outer lambdas in pre simply pass to their bodies.

**Following the same occurrence.** The implementation makes one more necessary check in the used case. Suppose $r-r_0$ and $u-u_0$ both have first component one. By (1) every intermediate subterm on the old path to the protected copy of the argument also gains exactly one step. Substitution preserves the application and abstraction nodes on this path, and the argument appears in the new residual at that position, still protected. For an application on the path, the sibling has zero growth in length by (1) and hence zero growth in W. Both applications must therefore have the same child side, the same sibling vector, and the same difference of lengths between parent and path child. A zero difference on such an edge preserves both old and new vectors by rigidity and can be dropped. On every strict edge the W growth of the path child is between the growth at the marked occurrence and that at the parent, again by (1).

The functions `near_edges` and `matches` test for this path when the difference $r_{0,L}-u_{0,L}$ is one, two or three. They start at the old and new residuals, intersect the possible edge labels just described, and descend using the two application tables. They require membership of the old and new marked vectors in the respective occurrence tables at every stage. This is valid by protection. Each retained edge drops the length on both sides. At the marked length equality of both vectors is necessary. Thus exhausting the finite alternatives gives an exclusion when no such path exists. The depth bound of three is a choice to limit the cost. Omitting the test outside it is safe.

**Order and finiteness.** Even surplus entries have the following arithmetic invariants. A preimage $q$ for replacement $t$ satisfies $q+t\le d$, since a used cut charges the occurrence to the residual and an erasure charges it to at least one child. For an application pair $v+w\le d$, with equality of vectors whenever lengths add exactly. A bare lambda costs a strict extra step by the preimage invariant, and common cuts inherit the assertion from their residual pairs. These checks induct together in table order. Every generated component is in its row by the same sum and cut rules, including the occurrence check on every old used cut. Thus all children other than a diagonal copy have smaller length, and the lookups are defined. Computing the last row needs occurrences one level earlier and preimages two levels earlier, so the code omits unused final tables.

The procedure is polynomial in $2^n$ for tabulation through $n$. The upper rows obey $W+1\le2^n$ by induction, since a used argument has at most residual length and the other operations obey the envelope. All tables have fixed tuple arity over at most $\sum_{k=0}^n2^k$ vectors. There are only a fixed number of nested loops and set operations over these tuples. In the lower construction $s+b\le2^k$ by soundness, so the coefficient sets and their pair products also meet this bound on polynomial growth. This estimate excludes the optional semantic replay. It gives no polynomial bound in the **bit length** of a general query. The [linear test](band.md) uses no such tables of unbounded length.

## Checks and limits

Run `python3.12 -B research/work/occurrence-arithmetic/verify.py --limit 14` at the repository root with Python 3.12.4. No sampling, external data, or seed. The two recurrences are independent. [verify.py](verify.py) demands equality through length fourteen (through twelve in the default shorter run), compares all ten historical [E003](../../../results/E003.json) rows and every nondeferred [C016 mirror](../../../experiments/arithmetic.py) decision on $0\le W\le2^n$, and tests the sharp half-gap endpoints, its interior and shifted prices $29\cdot2^{n-6}$ for applicable lengths. The old filter still defers at $(10,178)$. The new tables include shifted 179 and exclude 191 at length ten.

| Length | Exact row size | First missing $P$ above $n$ |
| ---: | ---: | ---: |
| 9 | 169 | 127 |
| 10 | 296 | 191 |
| 11 | 517 | 311 |
| 12 | 907 | 559 |
| 13 | 1,596 | 941 |
| 14 | 2,828 | 1,511 |

The independent [E001](../../../experiments/check.py) type checker, full β graph and memory sweeps are run on all 6,521 closed witnesses through fourteen, with a fresh memo table and 200,000-state guard for each witness. Any guard failure would stop the check. The exclusions use the proved upper recurrence and a finite calculation. No new theorem has been checked by Lean.

Tracking only the price of the substituted body and hiding the replacement identity left eight surplus prices at length eleven. Tracking a replacement vector still left 311 and 317 until the common head requirement on a nonempty prefix was added. At twelve an earlier hypothesis that the first construction sufficed failed on the five examples above. These failures motivate the recurrence. Neither bound alone has been proved exact in general. At the earlier commit `6dc2b89`, the extension to thirteen left shifted prices 863, 941 and 943 deferred. The new constructions supply 863 and 943. Propagation of equality in the one-step doubling bound excludes 941. For instance the former arithmetic tables allowed a residual changing from $(L,P)=(6,34)$ to $(7,68)$ while its saved occurrence changed from $(4,16)$ to $(5,17)$. This is incompatible with the lemma. The full exclusion uses all the splits in the calculation.

The original length-fourteen run at `a88414a` left 14 differences between the constructions and upper bounds, with 2,817 and 2,831 entries respectively. Extending the constructions gave eleven more witnesses. Protected occurrences and matching short paths then removed 1511, 1711 and 1893 from the upper table. For instance, the old tables let a saved argument of pair $(4,7)$, in shifted coordinates, sit in a function of pair $(6,28)$ applied to $(1,2)$ to make $(8,47)$. The bare lambda would have to retain that protected occurrence in a residual of pair $(7,45)$, whose occurrence table excludes it. In the competing function-side extension, growing a subterm from $(7,128)$ to $(8,144)$ while the enclosing term grows from $(9,193)$ to $(10,290)$ fails the simultaneous path test. The complete exclusion uses the arithmetic recurrence.

**Internal review.** Two independent AI readers checked the substitution inequalities, propagation through a common head cut, diagonal omissions, table dependencies, coefficient formulas and the scope of the cost claim. They found no outstanding mathematical issue. They requested a direct link to the original wrapper theorem, the length-thirteen command and an explicit exclusion of semantic replay from the cost estimate. These clarifications are included here. The finite runs were checked separately. A further independent reader checked the protected occurrence rule, synchronized paths and marked formula. The unequal contributions of zero-sided neutral splits have been made explicit. This is internal review only.
