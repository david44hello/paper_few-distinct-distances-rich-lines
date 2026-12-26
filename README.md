# Planar Sets with Few Distinct Distances Have Number-Field Structure, Rich Lines and Sharp Line Covers

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v5  
**Permanent record:** https://mathpreprints.org/DAEYL.XFKGA  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25564138  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25383256  
**Hexagon:** https://hexagonmath.org/2612.04101  

## Abstract

Erdős showed in 1946 that n points of the square grid determine O(n/√(log n)) distinct distances, and conjectured that no set of n points in the plane does better by more than a constant factor; this was recently proved by Price. Erdős asked in 1986 whether the optimal sets have lattice structure, contain of order √n points on a line, and can be covered by few lines, and Sheffer posed the first two questions for all near-optimal sets. We answer the second and third questions, and the first up to a small exceptional set that cannot be removed, with number-field structure in place of lattice structure. Fix C ≥ 1 and let P be a set of n points determining at most Cn/√(log n) distances, with n large. For every fixed ε > 0 and n large in terms of C and ε, after a similarity all but εn points of P lie in a box of algebraic integers of a single nonreal number field K from a finite list depending on C, with all conjugates O_{C,ε}(n^{1/[K:ℚ]}), and some line contains at least c(C)√n points of P. Moreover P is covered by O_C(√n) parallel lines in each of two directions, and every real algebraic curve of degree k contains O_C(k√n) points of P, which answers a question of Sheffer without the ε loss. Thus the largest number of collinear points and the least number of lines covering P are both of order √n. In these normalized coordinates every point of P lies in the field of a positive proportion of the set, and the product of its denominator and height is at most (log n)^{log 2 − 1/2 + o(1)}; this exponent is sharp. Conversely, every bounded arithmetic box determines O(n/√(log n)) distances; for example, a bounded window of ℤ[ζ₅] is near-optimal although every translate of a planar lattice contains only O(√n) of its points.

## Files

- `paper/few_distinct_distances_rich_lines_v5.pdf` — Frozen `v5` manuscript PDF (32 pages; unchanged since `v5`).
- `paper/few_distinct_distances_rich_lines_v5.tex` — Standalone public LaTeX source for `v5`.
- `lean/` — Partial Lean 4 formalization on `main` (Lean and Mathlib `v4.37.1` and Apache-2.0 [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `v4.37.0`; updated beyond `v5` to add Theorem 5.2's height bound, Theorem 5.6, and the direct `ThmA1` forms of Corollary 5.7, Theorem 5.8, and Theorem 6.1; Lean `4.35.0 -> 4.37.1` compatibility patch contributed by Dr. Alon Amit with zero changes to statements or definitions).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v1), [`v2`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v2), [`v3`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v3), [`v4`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v4), and [`v5`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v5).

## Lean 4 Verification (Partial Formalization)

**Status on `main` (partial formalization — Lean-only update ahead of the next manuscript revision):** [`lean/`](lean/) proves **34 of 53** rows of [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) in Lean 4 (`v4.37.1`, Mathlib `v4.37.1`, and Apache-2.0 `TauCeti@8da081f3` [`v4.37.0`], see [`NOTICE`](NOTICE); Lean `4.37.1` compatibility patch by Dr. Alon Amit) using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms, independently checked at `v4.37.1` with `scripts/check.sh`, `leanchecker`, and standalone `nanoda 0.4.32` (all 34 mapped declarations plus the non-vacuity check `thm_5_6_nonvacuous`, with byte-identical frozen statement/definition files verified by `FROZEN_STATEMENTS_SHA256SUMS`):

- **22 declarations proved unconditionally** (19 from `v4`/`v5` — Lemma 4.8, Lemma 4.9, single-field rich-line extraction in Theorem 4.10, finite field capture in Theorem 5.2, Lemmas 5.3 and 5.4, cardinality bounds of Theorem 7.1, structural bounds of Example 7.5, and Remark 7.6 — plus 3 new single-field theorems: the denominator-height bound of Theorem 5.2 (`thm_5_2_height`), the dyadic tail bound `(5.13)` of Theorem 5.6 (`thm_5_6_tail`), and the `O_C(√n)` projection bound of Theorem 5.6 (`thm_5_6_proj`)).
- **12 declarations proved from unformalized paper results passed as explicit theorem hypotheses** (8 original conditional reductions plus 4 new uniform `ThmA1` forms: Theorem 5.6 (`thm_5_6`), Corollary 5.7 (`cor_5_7_full`), Theorem 5.8 (`thm_5_8_full`), and Theorem 6.1 via Remark 6.2 (`thm_6_1_full`, fixed-ε signature)).
- **Not formalized (19 rows of `CLAIM_MAP.tsv`):** Propositions 3.9 and 4.5 (Parts I–II), Theorem 5.5, Theorem 7.1's distance bound (Lemmas 7.2–7.3, Proposition 7.4), Example 7.5's distance bound, and Example 7.7 remain unformalized as stated. Because Propositions 3.9 and 4.5 are not yet formalized, Theorems 4.10, 5.2, 5.6, 5.8, and 6.1 and Corollary 5.7 are not formalized unconditionally as full end-to-end theorems from the distance hypothesis alone.

See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions. The frozen `v5` manuscript PDF and its earlier 27-statement Lean snapshot and comparator harness remain archived at tag [`v5`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v5).

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/blob/main/timestamps/v4/SHA256SUMS.txt) (37 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:08:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:48:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
