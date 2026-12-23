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

- `paper/few_distinct_distances_rich_lines_v5.pdf` — Frozen `v5` manuscript PDF (32 pages).
- `paper/few_distinct_distances_rich_lines_v5.tex` — Standalone public LaTeX source for `v5`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v4`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v4/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v1), [`v2`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v2), [`v3`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v3), and [`v4`](https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v4).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v4/lean (checked with `lake comparator` using `nanoda` 0.4.32). 19 of 27 checked statements are proved unconditionally (finiteness and box normalization in Lemma 4.8, parallel-line and point-count bounds in Lemma 4.9, collinear distance lower bounds and single-field rich-line extraction in Theorem 4.10, the finite field capture step of Theorem 5.2, box counting and unit balancing in Lemmas 5.3 and 5.4, the cardinality bounds of Theorem 7.1, the field, rotation, subspace, rank-two subgroup, line, and lattice-cover bounds of Example 7.5, and the line bound of Remark 7.6), and 8 (the bounded-box deduction of Proposition 4.7, the three implication forms of Theorem 4.10, the field-capture implication of Theorem 5.2, the line-covering and curve-intersection deductions of Corollary 5.7 and Theorem 5.8, and the almost-all-points deduction of Remark 6.2) are proved from unformalized results proved in the paper's own text: Propositions 3.9 and 4.5 for Proposition 4.7 and Theorem 4.10, Proposition 4.7 and Theorem 4.10 part 1 for the remaining Theorem 4.10 and Theorem 5.2 implications, and the coordinate-projection bounds of Theorem 5.6 together with the denominator-height bounds of Theorem 5.2 for Corollary 5.7, Theorem 5.8, and Remark 6.2, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Propositions 3.4, 3.8, 3.9, 4.5, 4.7, and 7.4, Lemmas 3.1–3.3, 3.5–3.7, 4.1–4.4, 7.2, and 7.3, Theorems 4.10, 5.2 height bound, 5.5, 5.6, 6.1, and 7.1 distance bound, Corollary 5.7, Theorem 5.8, and Examples 7.5 distance bound and 7.7 are not formalized as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (37 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:08:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:48:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
