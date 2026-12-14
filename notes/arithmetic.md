# 14 December 2026. Arithmetic tests below half

Issue [12](https://github.com/mhenglein/TLCA-26-decreasing-measures/issues/12), base `02abefe8507a1898d22293f997f02070dfcf3ccf`.

## Route

Set P = W + 1. Try to classify the band between 3/8 and 1/2 of 2^n.
Use the nearest subterm in a used cut. At equal lengths the two prices agree.
At distance one, try to show that a subterm of price p extends only to p+1
or 2p. At larger distances, use C012 and show that a runner-up has only
maximum or runner-up subterms. Combine these bounds by induction, then realize
each answer using doubling, tripling and increment. Cross-check C014, including
length six. Test the remaining cases against stricter arithmetic conditions.
Keep ordinary arguments, experiments and audited proofs separate.

## Extension route

Try to cover the entire next quarter. Above 2^m at length m+2, look for
a sum of the threshold and one or two powers, or a factor 2^d+1 with d
positive. The remaining factor would be above one third of its own
maximum and covered by the two earlier bands. Induct on actual evaluations.
Pass through doublings. For residuals above half use the normalized subterm
ratios. Otherwise classify distances one through four, and show that only
exactly half can survive at greater distances. At distance two, follow
the last application through the common head cuts. At distance three
track subterms of the 15/32 endpoint. Test the resulting arithmetic
criterion against the exact theorem and both independent witness checks.

## Route below one quarter

The quarter criterion and the affine construction leave (9,126) as the
first deferred query. For n ≥ 9 test the stronger conjecture that the only
shifted ratio strictly between 63/256 and 1/4 is 255/1024. The latter is
attainable from length ten by 3·5·17. At distance two try reflecting a
runner-up through arbitrary substitution to a price at least half. Bound
the final left application separately from a right argument. At distance
three check that ratio 7/16 cannot have a 15/32 subterm. Use the two
proved bands on the remaining arithmetic cases and recurse on doubling.
