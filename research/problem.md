# TLCA 26. How simple can a termination measure be?

[The question](https://tlca.di.unito.it/opltlca/opltlcasu33.html) is attributed to Gödel and was submitted by Henk Barendregt in 2014. It leaves “easy” open.

For every finite, possibly open simply typed lambda term M, seek a history-independent ordinal rank strictly decreasing along **every** single beta contraction. Allow reduction under lambdas and on either side of application. Substitution avoids capture. Types are generated from atoms by arrows. Determine what simplicity can mean and prove significant constructions, sharp bounds or obstructions. A proof of termination must construct its rank without assuming termination.

L(M) is the maximum number of full beta steps from M, once existence is proved. W(M) is the final number of wrappers from Barenbaum and Sottile, FSCD 2023, Definition 12. Test L ≤ W ≤ 2^L - 1, both equalities and the family Iⁿx. Compare precise notions of evaluation cost, output size, comparison, proof, ordinal strength, composition and history. Distinguish extensions to beta-eta or System T from the core problem.

Keep literature, independent reconstructions, candidate original results, formal statements and open questions separate. A bounded search is evidence only.
