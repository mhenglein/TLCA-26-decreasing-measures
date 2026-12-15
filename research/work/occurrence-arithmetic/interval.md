# An initial interval from a finite residue cover

15 December 2026 · [Issue 18](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/18)

**Ordinary theorem with finite certificates.** Use $P=W+1$ for the original measure. For $n\ge16$, write $n-16=20h+r$ with $0\le r<20$, and put
$$
 c_r=\left\lceil4987\cdot2^{13r/20}\right\rceil,\qquad T(n)=c_r2^{13h}.
$$
For **every** $P<T(n)$, membership at length $n$ is equivalent to $P>n$. In particular this covers $P<4987\cdot2^{13(n-16)/20}$. The twenty fixed coefficients give the full stated test by a shift and comparison. There is no conclusion here at or above $T(n)$. At fifteen the [exact row](fifteen.md) has initial interval $15<P<2783$.

## Proof

Necessity is the envelope $W\ge L$. For sufficiency we use the affine contexts of [the constructive table](rows.md#constructive-direction). A tuple $(k,a,b)$ denotes a context of cost $k$ taking an input of shifted price $q$ to $aq+b$. Its output length is exactly the input length plus $k$. A witness $V$ of any type $A$ can fill a ground hole by using $f\,V$ for a fresh neutral $f:A\to o$ with $o$ the ground type. The neutral head preserves both coordinates.

The finite part is checked by [certify.py](certify.py), using only positive constructions. Thus the exclusion tables are unnecessary for this interval.

1. Through length fifteen use the first shifted price above $n$ missing from the constructive table as an exclusive endpoint. In particular [the positive rules](fifteen.md#constructing-the-row) give every $15<P<2783$. For instance in the earlier [marked construction](rows.md#further-contexts-for-testing-length-fourteen) at $(k,l,d,a,b,g,e,c,h)=(0,3,2,1,8,3,1,3,2)$ we have $S=68$, $Q=776$ and $P=68+3(776+1)=2399$.
2. For each $n=16,\ldots,28$ in increasing order set the new exclusive endpoint to $T(n)$. For each affine context with $1\le k\le13$, mark the progression $aq+b$ as $q$ ranges from $n-k+1$ up to but excluding the previous endpoint at $n-k$. Clip at the new endpoint. Supplement these progressions as follows. At sixteen take the positive constructions up to that length with the affine tables of costs 15 and 16 omitted, and also apply all affine contexts of costs 1 through 14 to constructed shorter rows. For instance the ground rule with $(\ell,m,s,b)=(2,1,386,193)$ supplies shifted 4447. At seventeen add 7423, 7583 and 7589, and at eighteen add 11519, 12227 and 12239, again from the constructive rules omitting all affine tables above cost fourteen. At nineteen use the affine images $5\cdot3566+1$, $3\cdot6195+2$, $5\cdot3782+1$ and $11\cdot1741$ of costs 4, 4, 4 and 5. All four inputs occur in the corresponding constructed rows. Every integer strictly between $n$ and the new endpoint is then marked. This checks 3,055,040 prices in all. At length sixteen the earlier filter deferred at shifted 4399. One of the progressions gives $289\cdot15+64=4399$ with $k=11$.
3. For **each residue modulo 55,440** there is an affine tuple satisfying
   $$
    1\le k\le13,\quad 1\le a\le385,\quad a\mid 55440,\quad
    0\le b\le8192,\qquad a^{20}\ge 2^{13k}
   $$
   with that residue congruent to $b$ modulo $a$. The script marks positions starting at $b\bmod a$ with stride $a$. The actual constant in the context remains $b$, which can exceed $a$.
4. For each $k=1,\ldots,13$ take the least positive $a_k$ satisfying $a_k^{20}\ge 2^{13k}$. The twenty coefficients are checked by integer powers. In addition, direct integer comparison for each $j=0,\ldots,19$ gives
   $$
   a_k T(16+j)\ \ge\ T(16+j+k).
   $$
   This extra check accounts for the ceilings, including across the end of a period. Since $T(m+20)=2^{13}T(m)$, every admissible tuple satisfies $aT(m)\ge T(m+k)$ at every $m\ge16$.

Now let $n\ge29$ and assume the theorem for shorter lengths down to sixteen. If $n<P<385n+8192$, the existing [initial interval](../../../notes/arithmetic.md#initial-intervals) suffices. Its exclusive endpoint, even before the extra blocks of 36, is $179\cdot 2^8$ at 26 and $127\cdot 2^9$ at 27. These exceed $385n+8192$, and the old endpoints double every two lengths while the linear expression grows by 770.

For $385n+8192\le P<T(n)$ choose the tuple for the residue of $P$. Divisibility by $a$ is guaranteed because $a$ divides the modulus. The integer $q=(P-b)/a$ satisfies
$$
 n-k<n\le q\le P/a<T(n)/a\le T(n-k).
$$
Induction supplies a term at length $n-k$, and the context takes it to the required price at length $n$. Closure over free variables preserves the result. This completes both directions.

The cover uses different multipliers and costs. Trying just a single radix at each cost left the weaker example $252^{1/13}$ at cost thirteen. The earlier version at `af31622` proved coverage for $n\ge15$ and $P<2783\cdot 2^{13(n-15)/20}$ but rounded down in its fast test. The new theorem contains that interval, since $4987^{20}>2783^{20}2^{13}$. The period comparisons remove the earlier rounding loss.

## The fast query

[query.py](query.py) takes $n,W$ in that order. It first calls the unchanged C016 mirror. That handles the envelope, small lengths, an earlier initial interval and the whole range down to $63/256$. In particular it checks $\lfloor\log_2P\rfloor\le\lfloor n/2\rfloor$ before constructing powers of two. The remaining branches are as follows.

* At $256P\ge59\cdot2^n$ apply the [proved band criterion](band.md).
* At lengths ten through fifteen below that band read a fixed gap mask. Bit $i$ starting from bit zero records impossibility at shifted price $\mathrm{start}+i$. There are respectively 7, 40, 141, 417, 1,095 and 2,692 set bits. The masks are compared against the constructed rows, independently bounded by [verify.py](verify.py).
* For $n\ge16$ accept if $P<T(n)$ using the shift above. The finite period check guarantees coverage up to this exact exclusive endpoint.

Finally, on a deferral, check for a positive direct answer at length $n-1$ for shifted price $P-1$ or $P/2$, or at length $n-2$ for $P/3$. Skip nonintegral quotients. These suffice by increment, doubling and tripling, respectively. None of their negative answers can exclude the original price. This check makes at most three calls and does not iterate. The first deferral is $(n,W)=(16,4986)$, or shifted price $4987$. The prior version at `0e31544` deferred at $(15,2782)$. The new row proof excludes that pair.

Every other unresolved input is UNKNOWN. To obtain an unconditional Boolean answer one may use the existing [C014 procedure](../../../research/claims/C014.md) there. The Python query does not invoke it.

With $B$ the combined binary input size, the extra tests cost $O(B)$ bit operations and working bits on the [C016 model](../../../notes/arithmetic.md#cost-of-one-arithmetic-query). After the early guard $n<2\lfloor\log_2P\rfloor$. Division by 20, multiplication by fixed integers, comparisons, shifts and removing trailing zeros take a bounded number of linear scans, and the tables have fixed size. The claim concerns the mathematical algorithm including the earlier filter. It excludes decimal I/O, offline table verification, term construction and the exact fallback.

## Replay

Run the following from the root with Python 3.12.4.

```sh
python3.12 -B research/work/occurrence-arithmetic/certify.py
```

This checks the masks, all bounded inputs through fifteen, the 55,440 residues, the seed progressions, the 10,238 band comparisons through eighteen, all 260 period comparisons, eleven closed seed witnesses, interval boundaries and scaled gaps at lengths 16–2000, and the early guard with a 10,001-bit length. The checks are deterministic. The residue and seed exhaustions, coefficient ceilings and period comparisons are used in the proof. The other tests are cross-checks.

**Internal review.** An independent AI reader checked the induction domain, strict rounding, and bit cost and repeated the finite certificates for the original constant 1439. A further review checked the length-fourteen seed and the same argument with constant 1511. An independent AI check repeated the certificate with constant 2783, verified the length-fifteen seed and all twelve ceilings, and confirmed the first deferral at `0e31544`. The subsequent mask for fifteen moves this deferral to sixteen. A further independent check repeated the 4987 certificate, verified its ceilings, all 260 period comparisons and the first deferral. The smallest slack in the period inequalities is 356. No external or Lean verification of this new theorem is claimed.
