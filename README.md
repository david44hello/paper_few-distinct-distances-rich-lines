# Planar Sets with Few Distinct Distances Have Number-Field Structure, Rich Lines and Sharp Line Covers

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (First version: December 18, 2026 UTC; This version: December 20, 2026 UTC; Lean scope wording clarified, mathematics unchanged)  
**Preprint:** [Zenodo (`v4`): 10.5281/zenodo.25452177](https://doi.org/10.5281/zenodo.25452177) · [Zenodo (`v3`): 10.5281/zenodo.25388274](https://doi.org/10.5281/zenodo.25388274) · [Zenodo (`v2`): 10.5281/zenodo.25385698](https://doi.org/10.5281/zenodo.25385698) · [Zenodo (`v1`): 10.5281/zenodo.25383257](https://doi.org/10.5281/zenodo.25383257) · [latest version: 10.5281/zenodo.25383256](https://doi.org/10.5281/zenodo.25383256)  
**Lean 4 formalization (`v3` / `v4`):** https://github.com/david44hello/paper_few-distinct-distances-rich-lines/tree/v3/lean

[Read the v4 paper](paper/few_distinct_distances_rich_lines_v4.pdf) · [v4 LaTeX source](paper/few_distinct_distances_rich_lines_v4.tex)

## Abstract

Erdős showed in 1946 that n points of the square grid determine O(n/√(log n)) distinct distances, and conjectured that no set of n points in the plane does better by more than a constant factor; this was recently proved by Price. Erdős asked in 1986 whether the optimal sets have lattice structure, contain of order √n points on a line, and can be covered by few lines, and Sheffer posed the first two questions for all near-optimal sets. We answer the second and third questions, and the first up to a small exceptional set that cannot be removed, with number-field structure in place of lattice structure. Fix C ≥ 1 and let P be a set of n points determining at most Cn/√(log n) distances, with n large. For every fixed ε > 0 and n large in terms of C and ε, after a similarity all but εn points of P lie in a box of algebraic integers of a single nonreal number field K from a finite list depending on C, with all conjugates O_{C,ε}(n^{1/[K:ℚ]}), and some line contains at least c(C)√n points of P. Moreover P is covered by O_C(√n) parallel lines in each of two directions, and every real algebraic curve of degree k contains O_C(k√n) points of P, which answers a question of Sheffer without the ε loss. Thus the largest number of collinear points and the least number of lines covering P are both of order √n. In these normalized coordinates every point of P lies in the field of a positive proportion of the set, and the product of its denominator and height is at most (log n)^{log 2 − 1/2 + o(1)}; this exponent is sharp. Conversely, every bounded arithmetic box determines O(n/√(log n)) distances; for example, a bounded window of ℤ[ζ₅] is near-optimal although every translate of a planar lattice contains only O(√n) of its points. Key deductions and supporting results are verified in Lean.

## Lean 4 Formalization

Selected number-field lemmas and conditional reductions linking the rich-line, projection, and almost-all-points results are verified in [`lean/`](lean/) in Lean 4, while the main structural, projection, and distance-bound theorems remain outside the formalization (27 proved targets, zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`): Theorem 4.10 is proved from Propositions 3.9 and 4.5; Corollary 5.7 and Theorem 5.8 follow from the projection bounds of Theorem 5.6, and Remark 6.2 from those tail bounds and denominator/height hypotheses; Lemmas 4.8, 4.9, 5.3, 5.4, the field step of Theorem 5.2, the box size of Theorem 7.1, the structural bounds of Example 7.5, and Remark 7.6 are proved directly. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (37 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:08:27 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
