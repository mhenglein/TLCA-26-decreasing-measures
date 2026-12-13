# 2026-12-13. What makes a rank simple?

We count raw term nodes. A normal argument list is a stack. L measures the longest β path. A rank is tight in the sense used for the computational lower bound if a fixed elementary function of size and L bounds its natural value. This allows much more than a constant factor.

| Criterion | Positive result | Limit |
| --- | --- | --- |
| Ordinal strength | Finite ordinals suffice for β and for the union with η. Any strict natural rank dominates path length, by induction along the path. | No fixed finite range suffices, already on iterated identities. A transfinite label can have infinitely many predecessors. Its notation need not contain a large integer. |
| Computing the value | One head computation suffices for all trace prices. The non-exact algebra also gives W by structural recursion on the typing derivation and types. | Semantic application can do large amounts of work. A structural fold with function values is not a fixed-cost fold over numbers. No elementary algorithm for any explicit binary natural rank is possible. |
| Storage | A DAG can store the trace of n nested identities with n cut vertices and one leaf. Count shared edges with multiplicity. | Counting each distinct vertex once changes the number. There is no uniform claim that the entire trace has a small DAG. For height h, hot activation has O(h) nodes but forces at least T_(h+1) steps. Even its rank's binary length is at least T_h+1. |
| Comparing | Given two binary values, comparing lengths and digits takes linear time. A symbolic code can also just retain the input term. | For elementary growth in size and L, constructing codes and comparing them together is TOWER-hard from two terms. With source codes the comparison absorbs this cost. Hardness is for arbitrary order, even with one initial redex per term. |
| Information | V_k reveals use at the first k cuts on each path. F_k is the least rank factoring through V_k. | A decoder with additional source information is outside the theorem. The observation is a mathematical restriction, not a bound on time or the number of bit queries. |
| Composition | Typed higher-order values retain the effect of applying a function. | For a rank of the specified growth, no total comparison that implies numerical order can be preserved by applying common arguments. The paper exhibits exponentially many incomparable normal forms. Equal compositional codes would imply equal results in every such test. This requires at least m bits in the worst case for the m-bit examples. |
| History | All the displayed functions use only their input. The trace is a fixed calculation from that input. | A rank assigned to a term together with its past need not factor through the term. A permissible history-dependent assignment can evade some of these questions. |
| Proof burden | Trace existence uses type-indexed tests. The β proof needs credit for the lost last use. The mixed rank needs only mass. The implementation audits imports, public theorems and axioms. | These are explicit proof dependencies. Neither source line counts nor the size of Lean terms prove any general proof-complexity lower bound. |

## Three failed shortcuts

1. The number of wrappers need not be the length of the chosen memory reduction. Reduce the inner identity of I(I x) first. The outer step copies the stored wrapper. Two steps leave three wrappers.
2. A fixed additive local toll fails. Suppose a rank prices any application by the sum of its two components plus a fixed constant. Apply the fixed duplicator λx.f x x to Iⁿy at base type. The source has one copy of the unbounded argument price plus a constant. Its one-step reduct has two copies plus a constant. For large n descent fails. This remains true with fixed type-dependent tolls on these particular applications.
3. Exactness at the limit is insufficient to justify any intermediate depth. An inner erasure in (λx.(λy.f)x)(I f) removes the last occurrence of x. The new argument branch must be paid for. The β proof transports the erased argument through substitution and gets exactly the missing credit.

## Scope

No upper bound for ranks growing arbitrarily fast in size and L is assumed automatically. TOWER hardness is unconditional for L, W and the fixed trace prices because their bounds are proved. The source reduction uses unannotated terms. Its normal functions can have types whose fully expanded trees are exponentially large. System T also includes recursor contractions and base constants. Adding a clause that treats every constant as a neutral head would miss those contractions. A separate recursor invariant is required.
