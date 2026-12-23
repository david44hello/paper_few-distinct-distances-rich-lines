-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import PlanarDistinctDistances.Defs.Box
public import PlanarDistinctDistances.Defs.Lattice
public import PlanarDistinctDistances.Paper.Statements
public import PlanarDistinctDistances.Proofs.Thm52Bound
public import PlanarDistinctDistances.Proofs.Thm56Main
public import PlanarDistinctDistances.Proofs.Thm56Corollaries
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Section 5–6 statements: Theorems 5.2 (height bound), 5.6, Corollary 5.7, Theorems 5.8 and 6.1

Clean public statements for the newly formalized Section 5–6 results, extending
`PlanarDistinctDistances.Paper.Statements` without modifying any of the seven frozen v5 files.
The Section 5.1 definitions (`realSubfield`, `coord₁`, `coord₂`, `phiCoords`, `HasIntCoords`,
`denomIdealOf`, `denomQ`, `heightH`, `coreIntSet`) live in `PlanarDistinctDistances.Proofs.Thm52Bound`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors
open NumberField

namespace PlanarDistinctDistances

/-! ## Theorem 5.2: Denominator and height bound -/

/-- Theorem 5.2, denominator-height bound `Q(z) H(z) ≤ J √(log 2n)`: for `C ≥ 1`, a conjugation-stable
number field `K ⊂ ℂ`, an algebraic integer `ω ∈ K` with `ω.im ≠ 0`, and core constants `c₁ > 0`, `M`,
there exist `J` and `n₁` such that for every `P : Finset ℂ` with `n₁ ≤ |P|`, `DistBound C P`, and at
least `c₁ |P|` core points in `coreIntSet K ω M P`, every `z ∈ P` lies in `K` and satisfies
`Q(z) H(z) ≤ J √(log(2 |P|))`. -/
theorem thm_5_2_height
    (C : ℝ) (hC : 1 ≤ C)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (c₁ M : ℝ) (hc₁ : 0 < c₁) :
    ∃ (J : ℝ) (n₁ : ℕ), ∀ P : Finset ℂ, n₁ ≤ P.card → DistBound C P →
      c₁ * P.card ≤ (coreIntSet K ω M P).ncard →
      ∀ z ∈ P, z ∈ K ∧
        (denomQ K ω z : ℝ) * heightH K ω P.card z ≤ J * Real.sqrt (Real.log (2 * P.card)) :=
  thm_5_2_bound C hC K hconj ω hωK hωint hωim c₁ M hc₁

/-! ## Theorem 5.6: Coordinate projections -/

/-- Theorem 5.6, single-field dyadic tail bound `(5.13)`: for fixed `(C, K, ω, c₁, M)`, there exist
`X₀ ≥ 2` and `n₁ ≥ 2` such that for every `P` with `n₁ ≤ |P|`, `DistBound C P`, and at least `c₁ |P|`
core points in `coreIntSet K ω M P`, and every `X ≥ X₀`, each coordinate `coord₁ ω` and `coord₂ ω`
takes at most `√|P| / X²` distinct values on `{z ∈ P : X ≤ Q(z) H(z) < 2 X}`. -/
theorem thm_5_6_tail
    (C : ℝ) (hC : 1 ≤ C)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (c₁ M : ℝ) (hc₁ : 0 < c₁) :
    ∃ (X₀ : ℝ) (n₁ : ℕ), 2 ≤ X₀ ∧ 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        c₁ * P.card ≤ (coreIntSet K ω M P).ncard →
        ∀ (X : ℝ), X₀ ≤ X →
          (((P.filter (fun z => X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z ∧
            (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X)).image (coord₁ ω)).card : ℝ) ≤
            Real.sqrt (P.card : ℝ) / X ^ 2 ∧
          (((P.filter (fun z => X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z ∧
            (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X)).image (coord₂ ω)).card : ℝ) ≤
            Real.sqrt (P.card : ℝ) / X ^ 2 :=
  thm_5_6_single_field_tail C hC K hconj ω hωK hωint hωim c₁ M hc₁

/-- Theorem 5.6, single-field `O(√n)` total coordinate bound: under the hypotheses of `thm_5_6_tail`,
each coordinate `coord₁ ω` and `coord₂ ω` takes at most `A₀ √|P|` distinct values on `P`. -/
theorem thm_5_6_proj
    (C : ℝ) (hC : 1 ≤ C)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (c₁ M : ℝ) (hc₁ : 0 < c₁) :
    ∃ (A₀ : ℝ) (n₁ : ℕ), 0 < A₀ ∧ 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        c₁ * P.card ≤ (coreIntSet K ω M P).ncard →
        ((P.image (coord₁ ω)).card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) ∧
        ((P.image (coord₂ ω)).card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) :=
  thm_5_6_single_field_proj C hC K hconj ω hωK hωint hωim c₁ M hc₁

/-- Theorem 5.6 (Coordinate projections), full uniform statement from `ThmA1`: for a fixed choice of
integral nonreal generators `ω K` on the finite list `𝒦` of Theorem 4.10 (1), there exist `A₀ > 0`,
`X₀ ≥ 2`, `n₁ ≥ 2` such that for every `P` with `n₁ ≤ |P|` and `DistBound C P`, some direct similarity
`P' = P.image (simil γ β)` places `P'` inside some `K ∈ 𝒦` with both the `A₀ √n` coordinate count
bounds and the dyadic tail bounds `(5.13)` for all `X ≥ X₀`. -/
theorem thm_5_6
    (C c₁ M : ℝ) (hC : 1 ≤ C) (hc₁ : 0 < c₁) (𝒦 : Finset (IntermediateField ℚ ℂ))
    (h1 : ThmA1 C c₁ M 𝒦)
    (ω : IntermediateField ℚ ℂ → ℂ)
    (hω : ∀ K ∈ 𝒦, ω K ∈ K ∧ IsIntegral ℤ (ω K) ∧ (ω K).im ≠ 0) :
    ∃ (A₀ X₀ : ℝ) (n₁ : ℕ), 0 < A₀ ∧ 2 ≤ X₀ ∧ 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        ∃ K ∈ 𝒦, ∃ _ : FiniteDimensional ℚ K, ∃ γ β : ℂ, γ ≠ 0 ∧
          let P' := P.image (simil γ β)
          (∀ z ∈ P', z ∈ K) ∧
          ((P'.image (coord₁ (ω K))).card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) ∧
          ((P'.image (coord₂ (ω K))).card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) ∧
          ∀ (X : ℝ), X₀ ≤ X →
            (((P'.filter (fun z => X ≤ (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z ∧
              (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z < 2 * X)).image
                (coord₁ (ω K))).card : ℝ) ≤ Real.sqrt (P.card : ℝ) / X ^ 2 ∧
            (((P'.filter (fun z => X ≤ (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z ∧
              (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z < 2 * X)).image
                (coord₂ (ω K))).card : ℝ) ≤ Real.sqrt (P.card : ℝ) / X ^ 2 :=
  thm_5_6_of_thmA1 C c₁ M hC hc₁ 𝒦 h1 ω hω

/-! ## Corollaries from `ThmA1` via Theorem 5.6 -/

/-- Corollary 5.7 (Covering by lines) directly from `ThmA1` via Theorem 5.6: for `n ≥ n₁`, after a
direct similarity `P'` is covered by at most `A₀ √n` lines parallel to `1` and by at most `A₀ √n`
lines parallel to `ω K`. -/
theorem cor_5_7_full
    (C c₁ M : ℝ) (hC : 1 ≤ C) (hc₁ : 0 < c₁) (𝒦 : Finset (IntermediateField ℚ ℂ))
    (h1 : ThmA1 C c₁ M 𝒦)
    (ω : IntermediateField ℚ ℂ → ℂ)
    (hω : ∀ K ∈ 𝒦, ω K ∈ K ∧ IsIntegral ℤ (ω K) ∧ (ω K).im ≠ 0) :
    ∃ (A₀ : ℝ) (n₁ : ℕ), 0 < A₀ ∧ 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        ∃ K ∈ 𝒦, ∃ γ β : ℂ, γ ≠ 0 ∧
          let P' := P.image (simil γ β)
          (∃ S : Finset ℂ, (S.card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) ∧
            ∀ z ∈ P', ∃ a ∈ S, z ∈ line a 1) ∧
          (∃ S : Finset ℂ, (S.card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) ∧
            ∀ z ∈ P', ∃ a ∈ S, z ∈ line a (ω K)) :=
  cor_5_7_of_thmA1 C c₁ M hC hc₁ 𝒦 h1 ω hω

/-- Theorem 5.8 (Curves) directly from `ThmA1` via Theorem 5.6: for `n ≥ n₁`, after a direct
similarity every nonzero real polynomial of degree `≤ k` vanishes at at most `2 k A₀ √n` points
of `P'`. -/
theorem thm_5_8_full
    (C c₁ M : ℝ) (hC : 1 ≤ C) (hc₁ : 0 < c₁) (𝒦 : Finset (IntermediateField ℚ ℂ))
    (h1 : ThmA1 C c₁ M 𝒦)
    (ω : IntermediateField ℚ ℂ → ℂ)
    (hω : ∀ K ∈ 𝒦, ω K ∈ K ∧ IsIntegral ℤ (ω K) ∧ (ω K).im ≠ 0) :
    ∃ (A₀ : ℝ) (n₁ : ℕ), 0 < A₀ ∧ 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        ∃ γ β : ℂ, γ ≠ 0 ∧
          let P' := P.image (simil γ β)
          ∀ (k : ℕ) (p : MvPolynomial (Fin 2) ℝ), p ≠ 0 → p.totalDegree ≤ k →
            (({z | z ∈ P' ∧ MvPolynomial.eval ![z.re, z.im] p = 0} : Set ℂ).ncard : ℝ) ≤
              2 * k * (A₀ * Real.sqrt (P.card : ℝ)) :=
  thm_5_8_of_thmA1 C c₁ M hC hc₁ 𝒦 h1 ω hω

/-- Theorem 6.1 (Almost all points) directly from `ThmA1` via Theorem 5.6 and Remark 6.2: for every
`ε > 0`, there exist `M₁` and `n₁` such that for every `P` with `n₁ ≤ |P|` and `DistBound C P`, some
direct similarity places at least `(1 - ε) |P|` points in a box of `𝒪_K` of radius `M₁ |P|^{1/d}` for
some `K ∈ 𝒦`. -/
theorem thm_6_1_full
    (C c₁ M ε : ℝ) (hC : 1 ≤ C) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (𝒦 : Finset (IntermediateField ℚ ℂ)) (h1 : ThmA1 C c₁ M 𝒦)
    (ω : IntermediateField ℚ ℂ → ℂ)
    (hω : ∀ K ∈ 𝒦, ω K ∈ K ∧ IsIntegral ℤ (ω K) ∧ (ω K).im ≠ 0) :
    ∃ (M₁ : ℝ) (n₁ : ℕ), 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        ∃ K ∈ 𝒦, ∃ γ β : ℂ, γ ≠ 0 ∧
          (1 - ε) * P.card ≤ ({z | z ∈ P ∧
            BoxPt K (M₁ * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard :=
  thm_6_1_of_thmA1 C c₁ M ε hC hc₁ hε 𝒦 h1 ω hω

/-- Non-vacuity sanity check: `K = ℚ(i)` with `ω = i` satisfies all field and generator hypotheses
of `thm_5_2_height`, `thm_5_6_tail`, and `thm_5_6_proj`, and recovers Cartesian coordinates. -/
theorem thm_5_6_nonvacuous :
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
    FiniteDimensional ℚ K ∧ ConjStable K ∧
      Complex.I ∈ K ∧ IsIntegral ℤ Complex.I ∧ Complex.I.im ≠ 0 ∧
      (∀ a b : ℝ, coord₁ Complex.I ((a : ℂ) + (b : ℂ) * Complex.I) = a ∧
                  coord₂ Complex.I ((a : ℂ) + (b : ℂ) * Complex.I) = b) :=
  thm_5_6_nonvacuous_gaussian

end PlanarDistinctDistances
