# Lean proofs: Planar Sets with Few Distinct Distances Have Number-Field Structure, Rich Lines and Sharp Line Covers

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_few-distinct-distances-rich-lines).

This folder proves in Lean 4, with Lean's mathematical library Mathlib (`v4.37.1`) and the Apache-2.0 library
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) (`v4.37.0`, `8da081f3`, see [NOTICE](NOTICE); Lean `4.37.1`
compatibility patch contributed by Dr. Alon Amit), selected results of the paper:
Theorem 4.10 (Theorem A) in all three parts from Propositions 3.9 and 4.5 (the fixed-constant forms of Price's Assertions
B and C); Lemma 4.9 (the rich-line lemma); Lemmas 4.8, 5.3 and 5.4; Theorem 5.2 (both the field containment from Theorem
4.10 (1) and the denominator-height bound `Q(z) H(z) ≤ J √(log 2n)`); Theorem 5.6 (both the `O_C(√n)` coordinate projection
bounds and the dyadic tail bound `(5.13)`, in single-field and full uniform `ThmA1` forms); Corollary 5.7, Theorem 5.8 and
Theorem 6.1 (via Remark 6.2) both conditionally from the projection bounds and directly from Theorem 4.10 (1) (explicit `ThmA1` hypothesis); the
size of the boxes in Theorem 7.1; the field, rotation and intersection bounds of Example 7.5; and Remark 7.6. Every theorem
uses only Lean's three standard axioms, and its hypotheses are exactly those in its statement; some deductions take results
of the paper that are not formalized as explicit hypotheses. Propositions 3.9 and 4.5 (Parts I–II), Theorem 5.5, the
distance bound of Theorem 7.1, the distance count of Example 7.5, and Example 7.7 are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and
   compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 34 distinct declarations across 34 mapped rows (19 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
