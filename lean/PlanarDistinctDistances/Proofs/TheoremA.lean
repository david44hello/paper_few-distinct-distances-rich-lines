-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Large lines in two directions, from the number-field structure

Assume every set `P` with few distinct distances has, after a direct similarity `φ`, a positive
proportion of its points in a box of algebraic integers of one of finitely many nonreal
conjugation-stable number fields `K`. Given the two counting bounds for such boxes (the number of
lines in a fixed direction `θ ∈ 𝒪_K` meeting the box, and the number of box points on one such
line), a pigeonhole argument produces `≳ √n` lines in each of the directions `1` and `θ_K`
(with `θ_K ∈ 𝒪_K` nonreal), each containing `≳ √n` points; pulling back by `φ` gives the
corresponding lines for `P`, in two non-parallel directions.
-/

@[expose] public section

namespace PlanarDistinctDistances

open Finset

/-- A line contains its base point. -/
theorem h5_mem_line_self (a θ : ℂ) : a ∈ line a θ := ⟨0, by simp⟩

/-- The preimage of the line through `φ z` with direction `θ` under `φ(w) = γ w + β` is the line
through `z` with direction `θ / γ`. -/
theorem h5_preimage_line {γ : ℂ} (hγ : γ ≠ 0) (β z θ : ℂ) :
    simil γ β ⁻¹' line (simil γ β z) θ = line z (θ / γ) := by
  ext w
  simp only [Set.mem_preimage, line, simil, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    field_simp
    linear_combination ht
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [ht]
    field_simp
    ring

/-- Box membership is monotone in the radius. -/
theorem h5_boxPt_mono {K : IntermediateField ℚ ℂ} {R R' : ℝ} {z : ℂ} (h : BoxPt K R z)
    (hR : R ≤ R') : BoxPt K R' z := by
  obtain ⟨hz, hint, hσ⟩ := h
  exact ⟨hz, hint, fun σ => (hσ σ).trans hR⟩

/-- The element `1` lies in every box of radius at least `1`. -/
theorem h5_boxPt_one {K : IntermediateField ℚ ℂ} {R : ℝ} (hR : 1 ≤ R) : BoxPt K R 1 := by
  refine ⟨K.one_mem, ?_, fun σ => ?_⟩
  · exact isIntegral_one
  · have : σ (⟨1, K.one_mem⟩ : K) = 1 := map_one σ
    rw [this, norm_one]
    exact hR

/-- A nonreal number field contains a nonreal algebraic integer, which lies in a box of some
radius `R ≥ 1`. -/
theorem h5_exists_dir (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hnr : Nonreal K) :
    ∃ θ : ℂ, ∃ R : ℝ, θ.im ≠ 0 ∧ 1 ≤ R ∧ BoxPt K R θ := by
  obtain ⟨z, hzK, hzim⟩ := hnr
  have halg : IsAlgebraic ℤ (⟨z, hzK⟩ : K) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsAlgebraic.of_finite ℚ _)
  obtain ⟨y, hy0, hyint⟩ := halg.exists_integral_multiple
  have hfin : Finite (K →+* ℂ) := Finite.of_equiv _ (RingHom.equivRatAlgHom K ℂ).symm
  obtain ⟨R0, hR0⟩ := (Set.finite_range fun σ : K →+* ℂ => ‖σ (y • (⟨z, hzK⟩ : K))‖).bddAbove
  have hcoe : ((y • (⟨z, hzK⟩ : K) : K) : ℂ) = (y : ℂ) * z := by
    rw [IntermediateField.coe_smul]
    simp [zsmul_eq_mul]
  refine ⟨((y • (⟨z, hzK⟩ : K) : K) : ℂ), max 1 R0, ?_, le_max_left _ _,
    (y • (⟨z, hzK⟩ : K)).2, hyint, fun σ => ?_⟩
  · rw [hcoe]
    simp [hy0, hzim]
  · exact (hR0 ⟨σ, rfl⟩).trans (le_max_right _ _)

/-- Pigeonhole: if `W` is split into at most `B` fibres of `f`, each of size at most `B`, and
`|W| ≥ m`, then at least `m / (2B)` fibres have at least `m / (2B)` elements each. -/
theorem h5_pigeonhole {α β : Type*} [DecidableEq β] (W : Finset α) (f : α → β) (B m : ℝ)
    (hB : 0 < B) (hL : ((W.image f).card : ℝ) ≤ B)
    (hfib : ∀ b ∈ W.image f, ((W.filter (fun x => f x = b)).card : ℝ) ≤ B)
    (hm : m ≤ W.card) :
    ∃ S ⊆ W.image f, m / (2 * B) ≤ S.card ∧
      ∀ b ∈ S, m / (2 * B) ≤ (W.filter (fun x => f x = b)).card := by
  classical
  set τ : ℝ := m / (2 * B) with hτ_def
  set g : β → ℝ := fun b => ((W.filter (fun x => f x = b)).card : ℝ) with hg_def
  set L := W.image f with hL_def
  set S := L.filter (fun b => τ ≤ g b) with hS_def
  refine ⟨S, filter_subset _ _, ?_, fun b hb => (mem_filter.1 hb).2⟩
  rcases le_or_gt τ 0 with hτ | hτ
  · exact hτ.trans (Nat.cast_nonneg _)
  have hsum : (W.card : ℝ) = ∑ b ∈ L, g b := by
    rw [card_eq_sum_card_image f W]
    push_cast
    rfl
  rw [← sum_filter_add_sum_filter_not L (fun b => τ ≤ g b)] at hsum
  have h1 : ∑ b ∈ S, g b ≤ S.card * B := by
    calc ∑ b ∈ S, g b ≤ ∑ _b ∈ S, B :=
          sum_le_sum (fun b hb => hfib b (mem_filter.1 hb).1)
      _ = S.card * B := by rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ b ∈ L.filter (fun b => ¬ τ ≤ g b), g b ≤ B * τ := by
    calc ∑ b ∈ L.filter (fun b => ¬ τ ≤ g b), g b
        ≤ ∑ _b ∈ L.filter (fun b => ¬ τ ≤ g b), τ :=
          sum_le_sum (fun b hb => le_of_lt (not_le.1 (mem_filter.1 hb).2))
      _ = (L.filter (fun b => ¬ τ ≤ g b)).card * τ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ L.card * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hτ.le
      _ ≤ B * τ := mul_le_mul_of_nonneg_right hL hτ.le
  have hBτ : B * τ = m / 2 := by
    rw [hτ_def]
    field_simp
  rw [hτ_def, div_le_iff₀ (by positivity)]
  nlinarith

/-- The pigeonhole step in one direction, pulled back to `P`: if `φ(W) ⊆ φ(P)` meets at most `B`
lines parallel to `θ`, each containing at most `B` points of `φ(W)`, and `|W| ≥ m`, then there
are at least `m / (2B)` lines parallel to `θ / γ`, each containing at least `m / (2B)` points
of `P`. -/
theorem h5_direction (P W : Finset ℂ) (hWP : W ⊆ P) (γ β θ : ℂ) (hγ : γ ≠ 0) (B m : ℝ)
    (hB : 0 < B) (hm : m ≤ W.card)
    (hcount : ({ℓ : Set ℂ | ∃ a ∈ W.image (simil γ β), ℓ = line a θ}.ncard : ℝ) ≤ B)
    (hline : ∀ a ∈ W.image (simil γ β),
      (({z | z ∈ W.image (simil γ β) ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤ B) :
    ∃ S : Set (Set ℂ), S.Finite ∧ (∀ ℓ ∈ S, ∃ a : ℂ, ℓ = line a (θ / γ)) ∧
      m / (2 * B) ≤ S.ncard ∧
      ∀ ℓ ∈ S, m / (2 * B) ≤ ({z | z ∈ P ∧ z ∈ ℓ} : Set ℂ).ncard := by
  classical
  have hφinj : Function.Injective (simil γ β) := by
    intro x y h
    simp only [simil, add_left_inj] at h
    exact mul_left_cancel₀ hγ h
  have hφsurj : Function.Surjective (simil γ β) := by
    intro w
    refine ⟨(w - β) / γ, ?_⟩
    simp only [simil]
    field_simp
    ring
  set f : ℂ → Set ℂ := fun z => line (simil γ β z) θ with hf_def
  have hLset : (↑(W.image f) : Set (Set ℂ)) =
      {ℓ : Set ℂ | ∃ a ∈ W.image (simil γ β), ℓ = line a θ} := by
    ext ℓ
    simp only [coe_image, Set.mem_image, mem_coe, Set.mem_ofPred_eq, mem_image, hf_def]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨simil γ β z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  have hL : ((W.image f).card : ℝ) ≤ B := by
    rw [← Set.ncard_coe_finset, hLset]
    exact hcount
  have hfib : ∀ b ∈ W.image f, ((W.filter (fun x => f x = b)).card : ℝ) ≤ B := by
    intro b hb
    obtain ⟨a, haW, rfl⟩ := mem_image.1 hb
    refine le_trans ?_ (hline (simil γ β a) (mem_image_of_mem _ haW))
    rw [← card_image_of_injective _ hφinj]
    have hfin : ({z | z ∈ W.image (simil γ β) ∧ z ∈ line (simil γ β a) θ} : Set ℂ).Finite :=
      (W.image (simil γ β)).finite_toSet.subset (fun z hz => hz.1)
    have hsub : (↑((W.filter (fun x => f x = f a)).image (simil γ β)) : Set ℂ) ⊆
        {z | z ∈ W.image (simil γ β) ∧ z ∈ line (simil γ β a) θ} := by
      intro z hz
      rw [mem_coe, mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨hxW, hfx⟩ := mem_filter.1 hx
      refine ⟨mem_image_of_mem _ hxW, ?_⟩
      have hmem : simil γ β x ∈ f x := h5_mem_line_self _ _
      rw [hfx] at hmem
      exact hmem
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at hle
    exact_mod_cast hle
  obtain ⟨S, hSL, hScard, hSfib⟩ := h5_pigeonhole W f B m hB hL hfib hm
  refine ⟨↑(S.image (Set.preimage (simil γ β))), finite_toSet _, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    simp only [coe_image, Set.mem_image, mem_coe] at hℓ
    obtain ⟨b, hbS, rfl⟩ := hℓ
    obtain ⟨z, _, rfl⟩ := mem_image.1 (hSL hbS)
    exact ⟨z, h5_preimage_line hγ β z θ⟩
  · rw [Set.ncard_coe_finset, card_image_of_injective _ (Set.preimage_injective.2 hφsurj)]
    exact hScard
  · intro ℓ hℓ
    simp only [coe_image, Set.mem_image, mem_coe] at hℓ
    obtain ⟨b, hbS, rfl⟩ := hℓ
    refine (hSfib b hbS).trans ?_
    have hfin : ({z | z ∈ P ∧ z ∈ simil γ β ⁻¹' b} : Set ℂ).Finite :=
      P.finite_toSet.subset (fun z hz => hz.1)
    have hsub : (↑(W.filter (fun x => f x = b)) : Set ℂ) ⊆ {z | z ∈ P ∧ z ∈ simil γ β ⁻¹' b} := by
      intro x hx
      rw [mem_coe] at hx
      obtain ⟨hxW, hfx⟩ := mem_filter.1 hx
      refine ⟨hWP hxW, ?_⟩
      have hmem : simil γ β x ∈ f x := h5_mem_line_self _ _
      rw [hfx] at hmem
      exact hmem
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset] at hle
    exact_mod_cast hle

/-- The line-count bound at scale `s = mM n^{1/d}` is at most `A √n`, where `A` is the bound at
scale `mM`. -/
theorem h5_bound (d : ℕ) (hd : 1 ≤ d) (n mM R : ℝ) (hn : 1 ≤ n) (hmM : 1 ≤ mM) (hR : 0 ≤ R) :
    (1 + 4 * Real.sqrt d * (mM * n ^ ((1 : ℝ) / d)) * R) ^ ((d : ℝ) / 2) ≤
      (1 + 4 * Real.sqrt d * mM * R) ^ ((d : ℝ) / 2) * Real.sqrt n := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hu : 1 ≤ n ^ ((1 : ℝ) / d) := Real.one_le_rpow hn (by positivity)
  have hX : 0 ≤ 4 * Real.sqrt d * mM * R := by positivity
  have h1 : 1 + 4 * Real.sqrt d * (mM * n ^ ((1 : ℝ) / d)) * R ≤
      (1 + 4 * Real.sqrt d * mM * R) * n ^ ((1 : ℝ) / d) := by
    have : 4 * Real.sqrt d * (mM * n ^ ((1 : ℝ) / d)) * R =
        (4 * Real.sqrt d * mM * R) * n ^ ((1 : ℝ) / d) := by ring
    rw [this]
    nlinarith
  have h2 : (n ^ ((1 : ℝ) / d)) ^ ((d : ℝ) / 2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    congr 1
    field_simp
  calc (1 + 4 * Real.sqrt d * (mM * n ^ ((1 : ℝ) / d)) * R) ^ ((d : ℝ) / 2)
      ≤ ((1 + 4 * Real.sqrt d * mM * R) * n ^ ((1 : ℝ) / d)) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (1 + 4 * Real.sqrt d * mM * R) ^ ((d : ℝ) / 2) *
          (n ^ ((1 : ℝ) / d)) ^ ((d : ℝ) / 2) :=
        Real.mul_rpow (by positivity) (by linarith)
    _ = _ := by rw [h2]

/-- Comparison of thresholds: `c₁ / (2A) · √n ≤ c₁ n / (2B)` when `0 < B ≤ A √n`. -/
theorem h5_const (c₁ A B n : ℝ) (hc₁ : 0 < c₁) (hA : 0 < A) (hB : 0 < B) (hn : 0 ≤ n)
    (hBA : B ≤ A * Real.sqrt n) : c₁ / (2 * A) * Real.sqrt n ≤ c₁ * n / (2 * B) := by
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod := mul_nonneg (mul_nonneg hc₁.le (Real.sqrt_nonneg n)) (sub_nonneg.2 hBA)
  calc c₁ * Real.sqrt n * (2 * B) ≤ c₁ * (Real.sqrt n * Real.sqrt n) * (2 * A) := by nlinarith
    _ = c₁ * n * (2 * A) := by rw [hsq]

/-- The conclusions of parts (2), (3) are monotone in the constant. -/
theorem h5_thmA23_mono {c c' : ℝ} (hc : c' ≤ c) {P : Finset ℂ} (h : ThmA23 c P) :
    ThmA23 c' P := by
  have hle : c' * Real.sqrt P.card ≤ c * Real.sqrt P.card :=
    mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  obtain ⟨⟨a, θ, hθ, h2⟩, θ₁, θ₂, h1, h2', h3, h4⟩ := h
  refine ⟨⟨a, θ, hθ, hle.trans h2⟩, θ₁, θ₂, h1, h2', h3, fun θ hθ => ?_⟩
  obtain ⟨S, hSf, hSl, hSc, hSp⟩ := h4 θ hθ
  exact ⟨S, hSf, hSl, hle.trans hSc, fun ℓ hℓ => hle.trans (hSp ℓ hℓ)⟩

/-- The empty set satisfies parts (2), (3) for every constant. -/
theorem h5_thmA23_empty (c : ℝ) : ThmA23 c ∅ := by
  refine ⟨⟨0, 1, one_ne_zero, by simp⟩, 1, Complex.I, one_ne_zero, Complex.I_ne_zero,
    by simp, fun θ _ => ⟨∅, Set.finite_empty, by simp, by simp, by simp⟩⟩

/-- A uniform positive constant over a finite index set, for a property monotone in the
constant. -/
theorem h5_uniform {ι : Type*} (s : Finset ι) (Q : ι → ℝ → Prop)
    (hmono : ∀ i c c', c' ≤ c → Q i c → Q i c') (h : ∀ i ∈ s, ∃ c, 0 < c ∧ Q i c) :
    ∃ c, 0 < c ∧ ∀ i ∈ s, Q i c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c₀, hc₀, hQ₀⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨ca, hca, hQa⟩ := h a (mem_insert_self a s)
    refine ⟨min c₀ ca, lt_min hc₀ hca, fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact hmono _ _ _ (min_le_right _ _) hQa
    · exact hmono _ _ _ (min_le_left _ _) (hQ₀ i hi)

/-- For one field `K`: a constant `c > 0` such that every nonempty `P` with a positive proportion
`c₁` of its points (after a direct similarity) in the box of `K` at scale `M n^{1/d}` satisfies
parts (2) and (3) with constant `c`. -/
theorem h5_perK
    (hcount : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K → Nonreal K →
      ∀ (θ : ℂ) (Rθ : ℝ), θ ≠ 0 → BoxPt K Rθ θ → ∀ (s : ℝ), 1 ≤ s → ∀ (V : Finset ℂ),
      (∀ z ∈ V, BoxPt K s z) →
      ({ℓ : Set ℂ | ∃ a ∈ V, ℓ = line a θ}.ncard : ℝ) ≤
        (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2))
    (hline : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K → Nonreal K →
      ∀ (θ : ℂ) (Rθ : ℝ), θ ≠ 0 → BoxPt K Rθ θ → ∀ (s : ℝ), 1 ≤ s → ∀ (V : Finset ℂ),
      (∀ z ∈ V, BoxPt K s z) → ∀ a ∈ V,
      (({z | z ∈ V ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤
        (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2))
    (c₁ M : ℝ) (hc₁ : 0 < c₁) (K : IntermediateField ℚ ℂ) (hfd : FiniteDimensional ℚ K)
    (hconj : ConjStable K) (hnr : Nonreal K) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, P.Nonempty →
      (∃ γ β : ℂ, γ ≠ 0 ∧ c₁ * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard) →
      ThmA23 c P := by
  classical
  obtain ⟨θK, R, hθKim, hR1, hθK⟩ := h5_exists_dir K hnr
  have hθK0 : θK ≠ 0 := fun h => hθKim (by simp [h])
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hA : 0 < (1 + 4 * Real.sqrt (Module.finrank ℚ K) * max 1 M * R) ^
      ((Module.finrank ℚ K : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c₁ / (2 * (1 + 4 * Real.sqrt (Module.finrank ℚ K) * max 1 M * R) ^
      ((Module.finrank ℚ K : ℝ) / 2)), by positivity, ?_⟩
  rintro P hPne ⟨γ, β, hγ, hcnt⟩
  have hn : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos.2 hPne
  have hu : 1 ≤ (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
    Real.one_le_rpow hn (by positivity)
  have hs : 1 ≤ max 1 M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) hu
  set W := P.filter
    (fun z => BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z))
    with hW_def
  have hm : c₁ * P.card ≤ W.card := by
    have hset : ({z | z ∈ P ∧ BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))
        (simil γ β z)} : Set ℂ) = ↑W := by
      ext z
      simp [hW_def]
    rw [hset, Set.ncard_coe_finset] at hcnt
    exact hcnt
  have hV : ∀ z ∈ W.image (simil γ β),
      BoxPt K (max 1 M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact h5_boxPt_mono (mem_filter.1 hx).2
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hB : 0 < (1 + 4 * Real.sqrt (Module.finrank ℚ K) *
      (max 1 M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) * R) ^
      ((Module.finrank ℚ K : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hBA := h5_bound (Module.finrank ℚ K) hd P.card (max 1 M) R hn (le_max_left _ _)
    (by linarith)
  have hτ := h5_const c₁ _ _ P.card hc₁ hA hB (by positivity) hBA
  have hdir : ∀ θ : ℂ, θ ≠ 0 → BoxPt K R θ → ∃ S : Set (Set ℂ), S.Finite ∧
      (∀ ℓ ∈ S, ∃ a : ℂ, ℓ = line a (θ / γ)) ∧
      c₁ / (2 * (1 + 4 * Real.sqrt (Module.finrank ℚ K) * max 1 M * R) ^
        ((Module.finrank ℚ K : ℝ) / 2)) * Real.sqrt P.card ≤ S.ncard ∧
      ∀ ℓ ∈ S, c₁ / (2 * (1 + 4 * Real.sqrt (Module.finrank ℚ K) * max 1 M * R) ^
        ((Module.finrank ℚ K : ℝ) / 2)) * Real.sqrt P.card ≤
        ({z | z ∈ P ∧ z ∈ ℓ} : Set ℂ).ncard := by
    intro θ hθ0 hθR
    obtain ⟨S, hSf, hSl, hSc, hSp⟩ := h5_direction P W (filter_subset _ _) γ β θ hγ _ _ hB hm
      (hcount K hconj hnr θ R hθ0 hθR _ hs _ hV)
      (fun a ha => hline K hconj hnr θ R hθ0 hθR _ hs _ hV a ha)
    exact ⟨S, hSf, hSl, hτ.trans hSc, fun ℓ hℓ => hτ.trans (hSp ℓ hℓ)⟩
  have hpos : 0 < c₁ / (2 * (1 + 4 * Real.sqrt (Module.finrank ℚ K) * max 1 M * R) ^
      ((Module.finrank ℚ K : ℝ) / 2)) * Real.sqrt P.card := by
    have : 0 < Real.sqrt P.card := Real.sqrt_pos.2 (by linarith)
    positivity
  obtain ⟨S₁, hS₁f, hS₁l, hS₁c, hS₁p⟩ := hdir 1 one_ne_zero (h5_boxPt_one hR1)
  refine ⟨?_, 1 / γ, θK / γ, one_div_ne_zero hγ, div_ne_zero hθK0 hγ, ?_, ?_⟩
  · have hne : S₁.Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero (fun h => ?_)
      rw [h, Nat.cast_zero] at hS₁c
      linarith
    obtain ⟨ℓ, hℓ⟩ := hne
    obtain ⟨a, rfl⟩ := hS₁l ℓ hℓ
    exact ⟨a, 1 / γ, one_div_ne_zero hγ, hS₁p _ hℓ⟩
  · have : θK / γ / (1 / γ) = θK := by field_simp
    rw [this]
    exact hθKim
  · intro θ hθ
    rcases hθ with rfl | hθ
    · exact ⟨S₁, hS₁f, hS₁l, hS₁c, hS₁p⟩
    · rw [Set.mem_singleton_iff] at hθ
      subst hθ
      exact hdir θK hθK0 hθK

/-- Parts (2) and (3) from part (1), given the two counting bounds for boxes of algebraic
integers. -/
theorem thm_4_10_parts23_of_lines
    (hcount : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K → Nonreal K →
      ∀ (θ : ℂ) (Rθ : ℝ), θ ≠ 0 → BoxPt K Rθ θ → ∀ (s : ℝ), 1 ≤ s → ∀ (V : Finset ℂ),
      (∀ z ∈ V, BoxPt K s z) →
      ({ℓ : Set ℂ | ∃ a ∈ V, ℓ = line a θ}.ncard : ℝ) ≤
        (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2))
    (hline : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K → Nonreal K →
      ∀ (θ : ℂ) (Rθ : ℝ), θ ≠ 0 → BoxPt K Rθ θ → ∀ (s : ℝ), 1 ≤ s → ∀ (V : Finset ℂ),
      (∀ z ∈ V, BoxPt K s z) → ∀ a ∈ V,
      (({z | z ∈ V ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤
        (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2))
    (C c₁ M : ℝ) (hc₁ : 0 < c₁) (𝒦 : Finset (IntermediateField ℚ ℂ))
    (h1 : ThmA1 C c₁ M 𝒦) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, DistBound C P → ThmA23 c P := by
  obtain ⟨hK, hP⟩ := h1
  obtain ⟨c, hc, hQ⟩ := h5_uniform 𝒦
    (fun K c => ∀ P : Finset ℂ, P.Nonempty →
      (∃ γ β : ℂ, γ ≠ 0 ∧ c₁ * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard) →
      ThmA23 c P)
    (fun _ _ _ hcc' hQ P hPne hex => h5_thmA23_mono hcc' (hQ P hPne hex))
    (fun K hK𝒦 => h5_perK hcount hline c₁ M hc₁ K (hK K hK𝒦).1 (hK K hK𝒦).2.1 (hK K hK𝒦).2.2)
  refine ⟨c, hc, fun P hDB => ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact h5_thmA23_empty c
  · obtain ⟨K, hK𝒦, γ, β, hγ, hcnt⟩ := hP P hDB
    exact hQ K hK𝒦 P hPne ⟨γ, β, hγ, hcnt⟩

/-- Rich lines from the arithmetic core for one field, with the two line estimates as hypotheses. -/
theorem thm_4_10_rich_lines_of_lines
    (hcount : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K → Nonreal K →
      ∀ (θ : ℂ) (Rθ : ℝ), θ ≠ 0 → BoxPt K Rθ θ → ∀ (s : ℝ), 1 ≤ s → ∀ (V : Finset ℂ),
      (∀ z ∈ V, BoxPt K s z) →
      ({ℓ : Set ℂ | ∃ a ∈ V, ℓ = line a θ}.ncard : ℝ) ≤
        (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2))
    (hline : ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K], ConjStable K → Nonreal K →
      ∀ (θ : ℂ) (Rθ : ℝ), θ ≠ 0 → BoxPt K Rθ θ → ∀ (s : ℝ), 1 ≤ s → ∀ (V : Finset ℂ),
      (∀ z ∈ V, BoxPt K s z) → ∀ a ∈ V,
      (({z | z ∈ V ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤
        (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2))
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K) (c₁ M : ℝ) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ,
      (∃ γ β : ℂ, γ ≠ 0 ∧ c₁ * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard) →
      ThmA23 c P := by
  obtain ⟨c, hc, h⟩ := h5_perK hcount hline c₁ M hc₁ K inferInstance hconj hnr
  refine ⟨c, hc, fun P hP => ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact h5_thmA23_empty c
  · exact h P hPne hP

end PlanarDistinctDistances
