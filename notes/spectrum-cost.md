# C015: A proposed polynomial check for a given witness

13 December 2026 · [Issue 12](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12) · Separate follow-up to [C014](../research/claims/C014.md).

**Provisional.** This is an ordinary algorithmic argument and a bounded check. It is outside the [reviewed paper](../paper/paper.pdf) and the Lean verification. The existing Lean function still has its explicit type enumeration. The proposed search below would still enumerate syntax and could be very slow. No claim of priority.

## Question and consequences

Given a typed witness of size $b$ and a threshold $w$, can a verifier return $(L,W)$ when $W\le w$, and report overflow otherwise, in time polynomial in $b+w$? We measure syntax in nodes and use indices for names. The running time is in the **value** of $w$.

The proposed answer is yes. With the [small witness theorem](../formal/FrontierResearch/Spectrum.lean#L400) this would put spectrum membership in NP **for unary input**. Here the two integers are given as strings of that many tally marks. NP membership means that each yes instance admits a certificate checked in polynomial time. It would also give a deterministic search bound $2^{O(w^2\log(w+2))}$ when $n\le w$. Reject $n>w$ directly. The verifier concerns one candidate. An overflow only rejects that candidate. A completed check must still compare both answers with the requested values. These estimates imply no polynomial bound for binary input or for computing the exact rank of an arbitrary source.

## Certificate

Use $b=9w^2+18w+1$. Give raw syntax of size at most $b$, indexing the free names by at most $b$ positions. Injective relabelling of the finite support preserves both numbers. Share type expressions in an acyclic table with a base row and at most $b$ arrow rows. Each arrow points twice to earlier rows. Label the syntax nodes and binder domains by rows. Check the variable, abstraction and application rules directly, requiring consistent labels for repeated variables. One may require distinct rows for distinct types by disallowing repeated pairs of children.

Why does this suffice? In any typing, collect the arrow types used as the result of an abstraction or as the operator type of an application. There are at most $b$ of them. Keep these arrows recursively, collapsing every other type to the base. The rules survive because the arrow that each rule needs is retained. Sort the distinct remaining arrows by height. This is the type trimming argument of Theorem 6C, now storing only the needed types. The entire certificate uses $O(b\log(b+1))$ bits. Checking the local rules takes polynomial time. Thus trying all encodings gives the stated deterministic bound if the following verifier works.

## Keeping substitutions small

Use bound indices. Use disjoint kinds of free symbols for input variables, freshly opened binders and references to stored arguments. A **piece** is a raw term of at most $b$ nodes with no dangling bound indices. Start with the input as the only piece. Every stack element is a piece. Store arguments in a table in chronological order. A reference is one leaf and points only to an earlier piece when it occurs in a table row. Expansion replaces references recursively, without capturing any name.

At a call, consider the head applied to its pending stack. If its expansion is normal return $(0,0)$. For this test each table entry needs two flags for its expansion, whether the root is a lambda and whether the term is normal. Compute them from the syntax and earlier flags. An application is normal exactly when both children are normal and the operator does not expand to a lambda at the root. Fold the same rule over the stack.

Otherwise walk the left spine. Read a reference at the head by consulting its row. Push the argument of each application until reaching a variable or lambda.

1. At an ordinary variable visit each argument at empty stack and sum their pairs.
2. At a lambda without arguments, open its body with a new free symbol and visit that body.
3. At a lambda with a pending argument, count a cut **before** descending. Stop with overflow on cut $w+1$. Store the first argument in a new row. Open the lambda body with a reference to this row. Visit the resulting head with the remaining stack, then visit the argument on its own. With residual pair $(i,j)$ and argument pair $(i',j')$, return $(1+i+(1-e)i',\,1+j+j')$, where $e=1$ for a used binder and $e=0$ otherwise.

Every opening replaces a leaf by a leaf. At the top of a piece a split application has two children without dangling indices. The body of a top lambda is opened before it becomes a piece. Hence no stored argument can refer to a binder local to a piece in which its reference occurs. The use test inspects just the exposed body for occurrences of that binder. Free symbols introduced by earlier openings stay fixed even under copied lambdas. Expanding a body opened with the new reference gives exactly capture-avoiding substitution by the expanded argument. This proves the representation invariant at each rule.

After expansion these are the trace equations in the paper with the applications and all the arguments of a neutral head grouped together. The normality shortcut is sound since a normal term has both counts zero. By induction the number of cuts visited on a completed run is exactly $W$, including both children even at used binders. Distinct dynamic visits count separately even when they read the same row. The running cut counter is therefore a lower bound on $W$ at every prefix, even if the traversal stops before finishing a child. Typability ensures that the full trace exists independently of these limits. This is a global stop rule, different from the branch fuel in the Lean generator.

## Bounding the work

There are at most $w$ rows. Along any branch of one expanded piece the row index strictly decreases at reference edges. With $h=(w+1)b$, its height is at most $h$ even if its width is exponential. A spine walk reads at most $h$ code nodes, counting the reference leaves too. It pushes at most $h$ arguments. Only a residual call carries a pending stack into the next call. Thus a stack has at most $(w+1)h$ entries during a walk. All normality tests, spine walks, openings and use tests on the stored code take polynomial time.

Between cuts a call descends into the body of a lambda or a proper argument subterm of the folded, expanded input. The latter has height at most $h+(w+1)h$. Hence a path in the visited call tree has polynomial length, also on the prefix stopped by overflow.

For example, the depth in calls is at most $(w+1)(h+(w+1)h+2)$, by partitioning a path at cut edges. Depth alone does not bound the work. Every visited nonnormal call is an ancestor of a visited cut, counting a cut as its own ancestor. Indeed if the call completed then its nonnormal input required at least one cut. If it is unfinished it lies on the current depth-first path to the overflow cut. There are at most $w+1$ such cuts. The union of their paths has polynomial size. Normal calls stop immediately and are either the root or children of these calls. Their number is polynomial too, by the stack bound on branching. The computed lengths are bounded by the cut count. These bounds also keep the fresh symbol indices and all the arithmetic polynomial in bit cost.

## Bounded check

The following Python 3.12.5 prototype uses the single free name of [E001](../experiments/records/E001.md) and a distinct extra name for the stress examples. Its dictionary stores both code and flags. It reports the total number of stored arguments as $W$. It checks the proposed evaluator only. It does not implement certificate enumeration, prove the complexity bound or replace the kernel check.

From the repository root run the block with `python3.12 -` on standard input. The comparison uses the full reduction graph and the separate typed memory sweeps of E001. It tests every typable term in that corpus through size ten with the exact budget and one more. For positive counts it also tests one less. The two final families test a very wide normal result and early rejection of duplicated work.

```python
from experiments.check import A, L, V, build_cases, longest, memory_w, occurs_at, subst_top

def capped(term, limit):
    names, opened = {}, 0

    def flags(t):
        if t[0] == "v":
            if t[1] in names:
                return names[t[1]][1]
            return False, True
        if t[0] == "l":
            return True, flags(t[1])[1]
        lam, nf = flags(t[1])
        return False, nf and not lam and flags(t[2])[1]

    class Over(Exception):
        pass

    def visit(t, stack):
        nonlocal opened
        lam, nf = flags(t)
        if nf and (not stack or (not lam and all(flags(z)[1] for z in stack))):
            return 0
        while True:
            if t[0] == "a":
                stack.append(t[2])
                t = t[1]
            elif t[0] == "v" and t[1] in names:
                t = names[t[1]][0]
            else:
                break
        if t[0] == "v":
            return sum(visit(z, []) for z in reversed(stack))
        if not stack:
            opened += 1
            return visit(subst_top(t[1], V(("open", opened))), [])
        if len(names) == limit:
            raise Over
        z, key = stack.pop(), ("arg", len(names))
        names[key] = z, flags(z)
        used = occurs_at(t[1], 0)
        residual = visit(subst_top(t[1], V(key)), stack)
        arg = visit(z, [])
        return 1 + residual + (0 if used else arg)

    try:
        n = visit(term, [])
        return n, len(names)
    except Over:
        return None

terms = build_cases()
below = 0
for t, annotated, _ in terms:
    n, w = longest(t), memory_w(annotated)
    assert capped(t, w) == (n, w)
    assert capped(t, w + 1) == (n, w)
    if w:
        assert capped(t, w - 1) is None
        below += 1
print(len(terms), below)

# Iterated duplicators build a normal binary tree of exponential width.
x, f = V(0), V("F")
dup = L(A(A(f, x), x))
def chain(k):
    body = V("seed")
    for _ in range(k):
        body = A(dup, body)
    return body
def grow(k):
    body = x
    for _ in range(k):
        body = A(L(body), A(A(f, x), x))
    return A(L(body), V("seed"))
for k in [1, 5, 10, 20, 40]:
    assert capped(grow(k), k+1)==(k+1,k+1)
    assert capped(grow(k), k) is None
    if k > 1:
        assert capped(chain(k), k) is None
print('stress passed')
```

The output was `22560 16450` and `stress passed`. All 22,560 exact and higher budgets agreed with the independent calculations. All 16,450 lower budgets overflowed. The stress family `grow(40)` has a normal result with $2^{40}$ seed occurrences after 41 cuts. Its expanded result was never constructed. These deterministic tests ran under a 120-second limit without a random seed.

## Next check

Prove the simulation and the call bound for a concrete shared evaluator in Lean. The polynomial claim stays separate from the established membership theorem until checked further.
