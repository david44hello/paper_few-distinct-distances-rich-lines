# What to read

This folder formalizes in Lean 4, with Lean's mathematical library Mathlib (`v4.37.1`) and the Apache-2.0 library
Tau Ceti (`v4.37.0`, `8da081f3`, see `NOTICE`; Lean `4.37.1` compatibility patch contributed by Dr. Alon Amit), selected results of the paper
*Planar Sets with Few Distinct Distances Have Number-Field Structure, Rich Lines and Sharp Line Covers*:
Theorem 4.10 (Theorem A) in all three parts, deduced from Propositions 3.9 and 4.5 (the fixed-constant forms of
Price's Assertions B and C) through Proposition 4.7 and Lemma 4.8 (2); the rich-line lemma (Lemma 4.9); Theorem 5.2
(both the field containment from Theorem 4.10 (1) and the denominator-height bound `Q(z) H(z) ≤ J √(log 2n)`);
Theorem 5.6 (coordinate projection bounds and dyadic tail bound `(5.13)`, in single-field and uniform `ThmA1` forms);
Corollary 5.7, Theorem 5.8 and (by the route of Remark 6.2) Theorem 6.1, both from the coordinate projection bounds
and directly from Theorem 4.10 (1); the lattice lemmas 5.3 and 5.4; the finiteness in Lemma 4.8 (1); the size of the
arithmetic boxes in Theorem 7.1; parts of Example 7.5; and Remark 7.6. Every theorem uses only Lean's three standard
axioms; there are no custom axioms. Some deductions use explicit hypotheses from parts of the paper outside this
formalization.

## The setting in Lean

Definitions are in `PlanarDistinctDistances/Defs/` (and Section 5.1 coordinate, denominator, and height definitions
`realSubfield`, `coord₁`, `coord₂`, `phiCoords`, `HasIntCoords`, `denomIdealOf`, `denomQ`, `heightH`, `coreIntSet` in
`PlanarDistinctDistances/Proofs/Thm52Bound.lean`); statements in `PlanarDistinctDistances/Paper/Statements.lean` and
`PlanarDistinctDistances/Paper/Theorem56Statements.lean`.

- The plane is `ℂ` and a planar set is a `Finset ℂ`. `distSet P` is the set of distances `|p − q|`, `p ≠ q`, and
  `D P` its size. `DistBound C P` is the hypothesis `D(P) ≤ C n / √(log 2n)`, `n = |P|`.
- A number field `K ⊂ ℂ` is an `IntermediateField ℚ ℂ` of finite dimension. `ConjStable K`: complex conjugation maps
  `K` into itself. `Nonreal K`: `K ⊄ ℝ`. The embeddings `σ : K → ℂ` are the ring maps `K →+* ℂ`.
- `BoxPt K R z`: `z` is an algebraic integer of `K` and `|σ z| ≤ R` for every embedding `σ`. `boxSet K N M` is the
  box `𝓑_K(N, M)`: the points `BoxPt K (M N^{1/d})`, `d = [K : ℚ]`.
- `line a θ = {a + tθ : t ∈ ℝ}`; `simil γ β` is the direct similarity `z ↦ γz + β`.
- `ThmA1 C c₁ M 𝒦` is the conclusion of Theorem 4.10 (1) for the distance constant `C`, with constants `c₁, M` and a
  finite list `𝒦` of nonreal conjugation-stable number fields. `ThmA23 c P` is the conclusion of Theorem 4.10 (2)
  and (3) for the set `P` with constant `c`.
- `zeta5 = e^{2πi/5}` and `K5 = ℚ(ζ₅)`.
- `PriceBoxIn V T K γ β` is Price's Definition 1.2 (L. Price, *A proof of the planar Erdős distinct distances
  conjecture*, Definition 1.2): after the direct similarity `z ↦ γz + β`, the set `V` admits a box of parameter `T`
  with the conjugation-stable field `K` (degree `[K : ℚ]`), a nonzero fractional ideal `𝔞` and radii `R_σ`.
  For the distance constant `C`: `Prop39 C δ` is Proposition 3.9 (with `c_B = 1/5`); `Prop45 C` is the improvement
  step of Proposition 4.5, with existential thresholds and without its last two clauses (the subfield and the form of
  the coordinate change); `Prop47 C` is the bounded-box existence conclusion of Proposition 4.7, with some positive
  proportion `c_*` and some parameter `T_*` (no formula for `T_*`).
- For a number field `F`, the infinite places `w` stand for the embeddings `ρ` up to conjugation, with `w x = |ρ x|`
  and weight `w.mult` (`e_ρ`). `placeNorm w v = max(|ρ v₁|, |ρ v₂|)` and `sizeR F v = R(v)` for `v ∈ F²`.

## What is proved

Proved with no hypothesis beyond the statement:

- Lemma 4.8 (1): for each `T` the conjugation-stable number fields with `log |disc K| ≤ T` are finitely many
  (`lem_4_8_finite`).
- Lemma 4.8 (2): for each `T` there is `M(T)` such that a set `V`, `|V| = m ≥ 2`, admitting a box of parameter `T`
  with field `K` is mapped by a direct similarity into `𝒪_K` with all conjugates at most `M m^{1/d}`
  (`lem_4_8_norm`).
- Lemma 4.9: the lines parallel to `θ` that meet `V` number at most `(1 + 4√d s |θ|_K)^{d/2}`, and each holds at
  most that many points of `V`, at most `(1 + 4√d s)^{d/2}` for `θ = 1` (`lem_4_9_count`, `lem_4_9_line`,
  `lem_4_9_line_one`). Here `|θ|_K` may be any upper bound for the conjugates of `θ`.
- Proof of Theorem 4.10, "the field is nonreal": points on one line determine at least `|P| − 1` distances
  (`thm_4_10_collinear`).
- Proof of Theorem 4.10, parts (2) and (3), from the arithmetic core: for a nonreal conjugation-stable number field
  `K` and `c₁ > 0`, if, after a direct similarity, at least
  `c₁ |P|` points of `P` lie in `𝒪_K` with all conjugates at most `M |P|^{1/d}`, then `P` has the rich lines of parts
  (2) and (3), with a constant depending only on `K`, `c₁` and `M` (`thm_4_10_rich_lines`). No distance hypothesis
  is needed.
- Proof of Theorem 5.2, Steps 1 and 2, in finite form: if `K ⊂ ℂ` is conjugation-stable and more than `2 D(P)`
  points of `P` lie in `K`, then every point of `P` lies in `K` (`thm_5_2_field`).
- Theorem 5.2, denominator-height bound (`thm_5_2_height`): for fixed `(C, K, ω, c₁, M)`, every `z ∈ P` lies in `K`
  and satisfies `Q(z) H(z) ≤ J √(log 2n)` once `n ≥ n₁` and at least `c₁ n` core points lie in `coreIntSet K ω M P`.
- Theorem 5.6, single-field forms (`thm_5_6_tail`, `thm_5_6_proj`): under the same hypotheses, each coordinate takes
  at most `√n / X²` values on `{z ∈ P : X ≤ Q(z) H(z) < 2 X}` for all `X ≥ X₀`, and at most `A₀ √n` values on `P`.
  `thm_5_6_nonvacuous` instantiates the field and generator hypotheses concretely on `K = ℚ(i)` with `ω = i`.
- Lemma 5.3 (Counting in a box) and Lemma 5.4 (Balancing by units), for every number field `F` (`lem_5_3`,
  `lem_5_4`).
- Theorem 7.1, size of the box: for `M ≥ 1`, `𝓑_K(N, M)` is finite and `|𝓑_K(N, M)| ≍_{K,M} N` for `N ≥ 2`, for
  every number field `K ⊂ ℂ` (`thm_7_1_card_upper`, `thm_7_1_card_lower`).
- Example 7.5, for `K = ℚ(ζ₅)` and `𝓑 = 𝓑_K(N, 1)`: `K` is conjugation-stable, nonreal and of degree 4
  (`ex_7_5_field`); multiplication by `ζ₅` maps `𝓑` to itself (`ex_7_5_rotation`); (a) an affine `ℚ`-subspace of `K`
  of dimension `k` meets `𝓑` in `O(N^{k/4})` points, uniformly (`ex_7_5_a`); (b) a translate of a subgroup of `ℂ` of
  rank at most two meets `𝓑` in `O(√N)` points (`ex_7_5_b`); (c) a line meets `𝓑` in `O(√N)` points (`ex_7_5_c`);
  `𝓑` is not a union of fewer than `c √N` such translates (`ex_7_5_pieces`).
- Remark 7.6: for a nonreal conjugation-stable `K`, every line contains `O_{K,M}(√N)` points of `𝓑_K(N, M)`
  (`rem_7_6`).

Proved as implications from results of the paper that are not formalized (the hypothesis is part of the statement):

- Theorem 4.10 (Theorem A), all three parts, from Propositions 3.9 and 4.5 (the fixed-constant forms of Price's
  Assertions B and C, Parts I and II): the bounded-box conclusion of Proposition 4.7 follows from Proposition 3.9 for every `0 < δ < 0.01` and
  Proposition 4.5 for the constant `10C` (`prop_4_7_of_props`), and all three parts of Theorem 4.10 follow from the
  bounded-box conclusion of Proposition 4.7 (`thm_4_10_of_prop_4_7`); together (`thm_4_10_of_props`).
- Theorem 4.10 (2) and (3) from Theorem 4.10 (1): if part (1) holds for the constant `C` (`ThmA1`), then parts (2) and
  (3) hold for every `P` with `D(P) ≤ C n / √(log 2n)` (`thm_4_10_parts23`).
- Theorem 5.2, first assertion, from Theorem 4.10 (1): for `n` large there is a normalization of part (1) that puts
  every point of `P` in the field `K` (`thm_5_2_field_of_thmA1`).
- Theorem 5.6, full uniform form from Theorem 4.10 (1) (`thm_5_6`): for a fixed choice of integral nonreal generators
  `ω K` on the finite list `𝒦` of `ThmA1`, after a direct similarity placing `P'` in some `K ∈ 𝒦`, both the `O_C(√n)`
  coordinate bounds and the dyadic tail bound `(5.13)` hold for all `X ≥ X₀`.
- Corollary 5.7, Theorem 5.8, and Theorem 6.1 directly from Theorem 4.10 (1) (`cor_5_7_full`, `thm_5_8_full`,
  `thm_6_1_full`), composing `thm_5_6` with `cor_5_7`, `thm_5_8`, and `rem_6_2`.
- Corollary 5.7 and Theorem 5.8 from the coordinate projection bounds of Theorem 5.6: if, writing `z = s + tω`
  (`s, t` real, `ω ∉ ℝ`), each coordinate takes at most `A` values on `P`, then `P` is covered by at most `A` lines in
  each of the two directions (`cor_5_7`), and a nonzero real polynomial of degree at most `k` vanishes at most at
  `2kA` points of `P` (`thm_5_8`; lines are the case `k = 1`).
- Theorem 6.1 from Theorem 5.6, the route of Remark 6.2, with a weight `W(z)` in place of `Q(z) H(z)`: if every point
  of `P` is determined by its two coordinates, every point has a positive integer `q ≤ W(z)` with `q z ∈ 𝒪_K` and all
  conjugates of `q z` at most `q B W(z) n^{1/d}`, and the tail bound in Theorem 5.6 holds for `X ≥ X₀`, then for each `ε > 0` a
  single homothety `z ↦ m z`, with `m` and `M` depending only on `X₀`, `B` and `ε`, puts at least `(1 − ε) n` points
  of `P` into `𝒪_K` with all conjugates at most `M n^{1/d}` (`rem_6_2`; the proof takes a factorial as the common
  multiple of the denominators).

## Not formalized

Parts I and II (Sections 3 and 4 up to Proposition 4.5), which run Price's proof of the distinct distances bound at a
fixed constant; in particular Propositions 3.9 and 4.5, on which Theorem 4.10 rests here. Theorem 5.5, Theorem 6.1's
printed direct proof from Proposition 4.5 (its route via Theorem 5.6 and Remark 6.2 is formalized as `thm_6_1_full`),
the distance bound of Theorem 7.1 with Lemmas 7.2, 7.3 and Proposition 7.4 (Mertens' first and second theorems for
number fields and the split-prime asymptotic are proved in `Proofs/MertensNumberField.lean` on top of Tau Ceti), the
distance count in Example 7.5, and Example 7.7.

## Where the Lean proofs differ from the printed ones

- Lemma 4.9: instead of packing Euclidean balls in the Minkowski space, the proof reduces the bounded algebraic
  integers of the `±1` eigenspaces of conjugation modulo an integer: a nonzero algebraic integer has a conjugate of
  modulus at least 1, and the integral elements of each eigenspace form a group of rank at most `d/2`. This gives the bound without the factor `√d`,
  which is then weakened to the printed one.
- Lemma 4.8 (2): one application of Minkowski's theorem to the inverse ideal gives a single multiplier that clears the
  ideal and balances the radii, so no ideal-class representatives or units are needed; the factorial of `⌊e^T⌋` clears
  the denominators, and Hermite's bound makes the constant uniform over all fields.
- Lemma 5.3: as for Lemma 4.9, by reduction modulo a multiple of the ideal: a nonzero element of `𝔞` has norm at least
  `N𝔞`, which separates the counted elements.
- Theorem 5.2, Step 2: three points of `U` at equal distance from `z` give two linear equations for `z` and `z̄` over
  `K`, solved directly.
- Theorem 5.8: after the invertible real change of variables `(s, t) ↦ s + tω`, the zeros lie on a grid of at most
  `2A` values per coordinate, and Mathlib's Schwartz–Zippel lemma bounds them by `k · 2A`.

## How the release was checked

`scripts/check.sh` (see [README.md](README.md)) builds every proof, checks the hashes of the frozen statement files,
scans the sources and compares the axioms Lean reports for every theorem in `CLAIM_MAP.tsv` with [AUDIT.md](AUDIT.md).
With Lean 4.37.1 (updated from 4.35.0 via an 8-line proof compatibility patch contributed by Dr. Alon Amit, with zero
changes to statements or definitions) the clean build, frozen-statement hash check, and axiom audit passed for all 34
mapped declarations (plus `thm_5_6_nonvacuous`), each using only `propext`, `Classical.choice` and `Quot.sound`;
[PrintAxioms.lean](PrintAxioms.lean) prints the same.

All 34 mapped declarations (including the 7 statements in `Paper/Theorem56Statements.lean`) are verified at Lean 4.37.1
by `scripts/check.sh`, native `leanchecker`, and standalone NanoDa 0.4.32 kernel replay (the earlier 27-statement `v5`
`lake comparator` harness remains archived at tag `v5`). The comparison checks agreement with the Lean
statements. The claim map explains which paper results those statements represent.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.
