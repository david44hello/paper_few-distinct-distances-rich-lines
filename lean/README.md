# Lean proofs: Planar Sets with Few Distinct Distances Have Number-Field Structure, Rich Lines and Sharp Line Covers

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_few-distinct-distances-rich-lines).

This folder proves in Lean 4, with Lean's mathematical library, selected results of the paper: Theorem 4.10
(Theorem A) in all three parts from Propositions 3.9 and 4.5 (the fixed-constant forms of Price's Assertions B and C);
Lemma 4.9 (the rich-line lemma); Lemmas 4.8, 5.3 and 5.4; the field containment in Theorem 5.2 from Theorem 4.10 (1);
Corollary 5.7 and Theorem 5.8 from the projection bounds of Theorem 5.6; the deduction in Remark 6.2 from the
projection tail bound and the denominator and height hypotheses; the size of the boxes in Theorem 7.1; the field,
rotation and intersection bounds of Example 7.5; and Remark 7.6. Every theorem uses only Lean's three standard axioms,
and its hypotheses are exactly those in its statement; some deductions take results of the paper that are not
formalized as explicit hypotheses. Propositions 3.9 and 4.5 (Parts I–II), Theorems 5.5 and 5.6, the bound on
`Q(z)H(z)` in Theorem 5.2, the distance bound of Theorem 7.1 and the distance count of Example 7.5 are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and
   compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 27 distinct declarations across 27 mapped rows (21 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
