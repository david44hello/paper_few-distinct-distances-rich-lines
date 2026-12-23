-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Proofs.Thm56Main
public import PlanarDistinctDistances.Paper.Statements
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 5–6 Corollaries from Theorem 5.6 + Non-Vacuity Check

1. `cor_5_7_of_thmA1`: Corollary 5.7 (sharp line covers by `O_C(√n)` parallel lines in two
   non-parallel directions) directly from `ThmA1` via `thm_5_6_of_thmA1` and `cor_5_7`.
2. `thm_5_8_of_thmA1`: Theorem 5.8 (curves of degree `≤ k` meet `P` in `O_C(k √n)` points)
   directly from `ThmA1` via `thm_5_6_of_thmA1` and `thm_5_8`.
3. `thm_6_1_of_thmA1`: Theorem 6.1 (almost all `(1 - ε) n` points lie in a single box of `𝒪_K`
   after a direct similarity) directly from `ThmA1` via `thm_5_6_of_thmA1` and `rem_6_2`.
4. `thm_5_6_nonvacuous_gaussian`: concrete non-vacuity sanity check instantiating
   `thm_5_6_single_field_tail` on `K = ℚ(i)` with `ω = i`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors Classical
open NumberField

namespace PlanarDistinctDistances

noncomputable section

private lemma coord_decomp (ω z : ℂ) (hω : ω.im ≠ 0) :
    z = (coord₁ ω z : ℂ) + (coord₂ ω z : ℂ) * ω := by
  apply Complex.ext
  · simp [coord₁, coord₂]
  · simp [coord₁, coord₂, div_mul_cancel₀ _ hω]

private lemma coord_unique (ω z : ℂ) (hω : ω.im ≠ 0) (s t : ℝ)
    (h : z = (s : ℂ) + (t : ℂ) * ω) :
    s = coord₁ ω z ∧ t = coord₂ ω z := by
  have him : z.im = t * ω.im := by
    have := congrArg Complex.im h
    simpa using this
  have hre : z.re = s + t * ω.re := by
    have := congrArg Complex.re h
    simpa using this
  have ht : t = coord₂ ω z := by
    simp only [coord₂, him, mul_div_cancel_right₀ _ hω]
  refine ⟨?_, ht⟩
  simp only [coord₁, ← ht, hre]
  ring

private lemma set_coord₁_eq_image (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) :
    ({s : ℝ | ∃ z ∈ P, ∃ t : ℝ, z = (s : ℂ) + (t : ℂ) * ω} : Set ℝ) =
      ↑(P.image (coord₁ ω)) := by
  ext s
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, t, h⟩
    exact ⟨z, hz, (coord_unique ω z hω s t h).1.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, coord₂ ω z, coord_decomp ω z hω⟩

private lemma set_coord₂_eq_image (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) :
    ({t : ℝ | ∃ z ∈ P, ∃ s : ℝ, z = (s : ℂ) + (t : ℂ) * ω} : Set ℝ) =
      ↑(P.image (coord₂ ω)) := by
  ext t
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, s, h⟩
    exact ⟨z, hz, (coord_unique ω z hω s t h).2.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, coord₁ ω z, coord_decomp ω z hω⟩

/-- Corollary 5.7 directly from `ThmA1`: for `n ≥ n₁`, after a direct similarity `P'` is covered
by at most `A₀ √n` lines parallel to `1` and by at most `A₀ √n` lines parallel to `ω K`. -/
theorem cor_5_7_of_thmA1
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
            ∀ z ∈ P', ∃ a ∈ S, z ∈ line a (ω K)) := by
  obtain ⟨A₀, X₀, n₁, hA₀, _, hn₁, hmain⟩ := thm_5_6_of_thmA1 C c₁ M hC hc₁ 𝒦 h1 ω hω
  refine ⟨A₀, n₁, hA₀, hn₁, fun P hPn hDP => ?_⟩
  obtain ⟨K, hK, _, γ, β, hγ, _, hc1, hc2, _⟩ := hmain P hPn hDP
  have hωim : (ω K).im ≠ 0 := (hω K hK).2.2
  refine ⟨K, hK, γ, β, hγ, ?_⟩
  refine cor_5_7 (P.image (simil γ β)) (ω K) hωim (A₀ * Real.sqrt (P.card : ℝ)) ?_ ?_
  · rw [set_coord₁_eq_image _ _ hωim, Set.ncard_coe_finset]
    exact hc1
  · rw [set_coord₂_eq_image _ _ hωim, Set.ncard_coe_finset]
    exact hc2

/-- Theorem 5.8 directly from `ThmA1`: for `n ≥ n₁`, after a direct similarity every nonzero real
polynomial of degree `≤ k` vanishes at at most `2 k A₀ √n` points of `P'`. -/
theorem thm_5_8_of_thmA1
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
              2 * k * (A₀ * Real.sqrt (P.card : ℝ)) := by
  obtain ⟨A₀, X₀, n₁, hA₀, _, hn₁, hmain⟩ := thm_5_6_of_thmA1 C c₁ M hC hc₁ 𝒦 h1 ω hω
  refine ⟨A₀, n₁, hA₀, hn₁, fun P hPn hDP => ?_⟩
  obtain ⟨K, hK, _, γ, β, hγ, _, hc1, hc2, _⟩ := hmain P hPn hDP
  have hωim : (ω K).im ≠ 0 := (hω K hK).2.2
  refine ⟨γ, β, hγ, fun k p hp hk => ?_⟩
  refine thm_5_8 (P.image (simil γ β)) (ω K) hωim (A₀ * Real.sqrt (P.card : ℝ)) ?_ ?_ k p hp hk
  · rw [set_coord₁_eq_image _ _ hωim, Set.ncard_coe_finset]
    exact hc1
  · rw [set_coord₂_eq_image _ _ hωim, Set.ncard_coe_finset]
    exact hc2

private lemma denomQ_pos_of_mem (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω z : ℂ) : 0 < denomQ K ω z := by
  unfold denomQ
  refine Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ?_)
  intro hbot
  let x₁ : realSubfield K := (phiCoords K ω z).1
  let x₂ : realSubfield K := (phiCoords K ω z).2
  obtain ⟨d₁, hd₁⟩ := IsLocalization.exist_integer_multiples_of_finset
    (M := (𝓞 (realSubfield K))⁰) (S := realSubfield K) ({x₁, x₂} : Finset (realSubfield K))
  have hmem : (d₁ : 𝓞 (realSubfield K)) ∈ denomIdealOf K ω z := by
    constructor
    · obtain ⟨a₁, ha₁⟩ := hd₁ x₁ (by simp)
      have h1 : ((d₁ : 𝓞 (realSubfield K)) : realSubfield K) * x₁ = (a₁ : realSubfield K) := by
        simpa [Algebra.smul_def] using ha₁.symm
      have hcast : (((d₁ : 𝓞 (realSubfield K)) : realSubfield K) : ℂ) * (x₁ : ℂ) = ((a₁ : realSubfield K) : ℂ) :=
        congrArg (fun y : realSubfield K => (y : ℂ)) h1
      rw [hcast]
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := ℂ)).2 a₁.2
    · obtain ⟨a₂, ha₂⟩ := hd₁ x₂ (by simp)
      have h2 : ((d₁ : 𝓞 (realSubfield K)) : realSubfield K) * x₂ = (a₂ : realSubfield K) := by
        simpa [Algebra.smul_def] using ha₂.symm
      have hcast : (((d₁ : 𝓞 (realSubfield K)) : realSubfield K) : ℂ) * (x₂ : ℂ) = ((a₂ : realSubfield K) : ℂ) :=
        congrArg (fun y : realSubfield K => (y : ℂ)) h2
      rw [hcast]
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := ℂ)).2 a₂.2
  rw [hbot] at hmem
  exact nonZeroDivisors.ne_zero d₁.2 (by simp at hmem)

private lemma one_le_heightH (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (n : ℕ) (z : ℂ) : 1 ≤ heightH K ω n z := by
  unfold heightH
  exact Finset.one_le_prod₀ fun w _ => one_le_pow₀ (le_max_left _ _)

private lemma coords_mem_realSubfield (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {z : ℂ} (hz : z ∈ K) :
    (coord₁ ω z : ℂ) ∈ realSubfield K ∧ (coord₂ ω z : ℂ) ∈ realSubfield K := by
  have hωc : conj ω ∈ K := hconj ω hωK
  have hzc : conj z ∈ K := hconj z hz
  have hdiff_ne : ω - conj ω ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hωim (by linarith)
  have h2eq : (coord₂ ω z : ℂ) = (z - conj z) / (ω - conj ω) := by
    apply eq_div_of_mul_eq hdiff_ne
    apply Complex.ext
    · simp [coord₂]
    · simp [coord₂]; field_simp [hωim]
  have h2K : (coord₂ ω z : ℂ) ∈ K := by
    rw [h2eq]
    exact K.div_mem (K.sub_mem hz hzc) (K.sub_mem hωK hωc)
  have h1eq : (coord₁ ω z : ℂ) = z - (coord₂ ω z : ℂ) * ω := by
    have := coord_decomp ω z hωim
    linear_combination -this
  have h1K : (coord₁ ω z : ℂ) ∈ K := by
    rw [h1eq]
    exact K.sub_mem hz (K.mul_mem h2K hωK)
  exact ⟨⟨h1K, Complex.ofReal_im _⟩, ⟨h2K, Complex.ofReal_im _⟩⟩

private def omegaNormSum (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (hω : ω ∈ K) : ℝ :=
  1 + ∑ σ : K →+* ℂ, ‖σ ⟨ω, hω⟩‖

private lemma omegaNormSum_nonneg (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (hω : ω ∈ K) : 0 ≤ omegaNormSum K ω hω := by
  unfold omegaNormSum
  have : 0 ≤ ∑ σ : K →+* ℂ, ‖σ ⟨ω, hω⟩‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private lemma boxPt_denomQ_mul (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ K) :
    let q := denomQ K ω z
    let W := (q : ℝ) * heightH K ω n z
    let B_c : ℝ := omegaNormSum K ω hωK
    BoxPt K ((q : ℝ) * B_c * W * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ((q : ℂ) * z) := by
  intro q W B_c
  have hcoords := coords_mem_realSubfield K hconj ω hωK hωim hz
  have hphi1 : ((phiCoords K ω z).1 : ℂ) = (coord₁ ω z : ℂ) := by
    simp [phiCoords, hcoords]
  have hphi2 : ((phiCoords K ω z).2 : ℂ) = (coord₂ ω z : ℂ) := by
    simp [phiCoords, hcoords]
  have hqmem : (q : 𝓞 (realSubfield K)) ∈ denomIdealOf K ω z := Ideal.absNorm_mem _
  have hqz_mem : (q : ℂ) * z ∈ K := K.mul_mem (K.natCast_mem q) hz
  have hq1_int : IsIntegral ℤ ((q : ℂ) * (coord₁ ω z : ℂ)) := by
    simpa [hphi1] using hqmem.1
  have hq2_int : IsIntegral ℤ ((q : ℂ) * (coord₂ ω z : ℂ)) := by
    simpa [hphi2] using hqmem.2
  have hqz_int_C : IsIntegral ℤ ((q : ℂ) * z) := by
    have hdecomp : (q : ℂ) * z = (q : ℂ) * (coord₁ ω z : ℂ) + ((q : ℂ) * (coord₂ ω z : ℂ)) * ω := by
      nth_rw 1 [coord_decomp ω z hωim]
      ring
    rw [hdecomp]
    exact hq1_int.add (hq2_int.mul hωint)
  have hqz_int : IsIntegral ℤ (⟨(q : ℂ) * z, hqz_mem⟩ : K) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).1 hqz_int_C
  refine ⟨hqz_mem, hqz_int, fun σ => ?_⟩
  let w : InfinitePlace (realSubfield K) := InfinitePlace.mk (σ.comp (realSubfieldIncl K))
  have hzeq : (⟨(q : ℂ) * z, hqz_mem⟩ : K) =
      (q : K) * (realSubfieldIncl K (phiCoords K ω z).1 +
        realSubfieldIncl K (phiCoords K ω z).2 * ⟨ω, hωK⟩) := by
    apply Subtype.ext
    change (q : ℂ) * z = (q : ℂ) * (((phiCoords K ω z).1 : ℂ) + ((phiCoords K ω z).2 : ℂ) * ω)
    rw [hphi1, hphi2, ← coord_decomp ω z hωim]
  rw [hzeq, map_mul, map_natCast, map_add, map_mul, norm_mul, Complex.norm_natCast]
  have hw1 : ‖σ (realSubfieldIncl K (phiCoords K ω z).1)‖ = w (phiCoords K ω z).1 := rfl
  have hw2 : ‖σ (realSubfieldIncl K (phiCoords K ω z).2)‖ = w (phiCoords K ω z).2 := rfl
  have htri : ‖σ (realSubfieldIncl K (phiCoords K ω z).1) +
      σ (realSubfieldIncl K (phiCoords K ω z).2) * σ ⟨ω, hωK⟩‖ ≤
      B_c * placeNorm w (phiCoords K ω z) := by
    have hadd : ‖σ (realSubfieldIncl K (phiCoords K ω z).1) +
        σ (realSubfieldIncl K (phiCoords K ω z).2) * σ ⟨ω, hωK⟩‖ ≤
        ‖σ (realSubfieldIncl K (phiCoords K ω z).1)‖ +
        ‖σ (realSubfieldIncl K (phiCoords K ω z).2)‖ * ‖σ ⟨ω, hωK⟩‖ := by
      calc
        _ ≤ ‖σ (realSubfieldIncl K (phiCoords K ω z).1)‖ +
            ‖σ (realSubfieldIncl K (phiCoords K ω z).2) * σ ⟨ω, hωK⟩‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul]
    have hσle : ‖σ ⟨ω, hωK⟩‖ ≤ ∑ τ : K →+* ℂ, ‖τ ⟨ω, hωK⟩‖ :=
      Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ ⟨ω, hωK⟩‖)
        (fun τ _ => norm_nonneg _) (Finset.mem_univ σ)
    have h1 : w (phiCoords K ω z).1 ≤ placeNorm w (phiCoords K ω z) := le_max_left _ _
    have h2 : w (phiCoords K ω z).2 ≤ placeNorm w (phiCoords K ω z) := le_max_right _ _
    have hpn : 0 ≤ placeNorm w (phiCoords K ω z) := le_trans (apply_nonneg w _) h1
    have hωnn : 0 ≤ ‖σ ⟨ω, hωK⟩‖ := norm_nonneg _
    have hBceq : B_c = 1 + ∑ τ : K →+* ℂ, ‖τ ⟨ω, hωK⟩‖ := rfl
    rw [hw1, hw2] at hadd
    nlinarith
  have hBpos : 0 < (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hHge : placeNorm w (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤
      heightH K ω n z := by
    have hm1 : 1 ≤ max 1 (placeNorm w (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) :=
      le_max_left _ _
    have hpow : max 1 (placeNorm w (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ≤
        max 1 (placeNorm w (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w.mult := by
      have hwpos : 1 ≤ w.mult := by
        unfold InfinitePlace.mult
        split_ifs <;> omega
      exact le_self_pow₀ hm1 (by omega)
    have hprod : max 1 (placeNorm w (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w.mult ≤
        heightH K ω n z := by
      unfold heightH
      have hle : ∀ w' ∈ (Finset.univ : Finset (InfinitePlace (realSubfield K))),
          1 ≤ max 1 (placeNorm w' (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w'.mult :=
        fun w' _ => one_le_pow₀ (le_max_left _ _)
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (InfinitePlace (realSubfield K)))
        (fun w' => max 1 (placeNorm w' (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w'.mult)
        (Finset.mem_univ w)
      have herase : 1 ≤ ∏ w' ∈ Finset.univ.erase w,
          max 1 (placeNorm w' (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w'.mult :=
        Finset.one_le_prod₀ fun w' hw' => hle w' (Finset.mem_of_mem_erase hw')
      have hself : 0 ≤ max 1 (placeNorm w (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w.mult :=
        le_trans zero_le_one (hle w (Finset.mem_univ w))
      rw [← hsplit]
      nlinarith
    exact (le_max_right _ _).trans (hpow.trans hprod)
  have hpn_le : placeNorm w (phiCoords K ω z) ≤
      heightH K ω n z * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
    (div_le_iff₀ hBpos).mp hHge
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast denomQ_pos_of_mem K ω z
  have hHW : heightH K ω n z ≤ W := by
    have hH0 : 0 ≤ heightH K ω n z := le_trans zero_le_one (one_le_heightH K ω n z)
    nlinarith
  have hBc_nonneg : 0 ≤ B_c := omegaNormSum_nonneg K ω hωK
  calc
    (q : ℝ) * ‖σ (realSubfieldIncl K (phiCoords K ω z).1) +
        σ (realSubfieldIncl K (phiCoords K ω z).2) * σ ⟨ω, hωK⟩‖
      ≤ (q : ℝ) * (B_c * placeNorm w (phiCoords K ω z)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ (q : ℝ) * (B_c * (heightH K ω n z * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpn_le hBc_nonneg) (by positivity)
    _ ≤ (q : ℝ) * (B_c * (W * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hHW hBpos.le) hBc_nonneg) (by positivity)
    _ = (q : ℝ) * B_c * W * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) := by ring

/-- Theorem 6.1 (Almost all points) directly from `ThmA1` via Theorem 5.6 and Remark 6.2:
for every `ε > 0`, there exist `M₁` and `n₁` such that for every `P` with `n₁ ≤ P.card` and
`DistBound C P`, some direct similarity places at least `(1 - ε) |P|` points in a box of `𝒪_K`
of radius `M₁ |P|^{1/d}` for some `K ∈ 𝒦`. -/
theorem thm_6_1_of_thmA1
    (C c₁ M ε : ℝ) (hC : 1 ≤ C) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (𝒦 : Finset (IntermediateField ℚ ℂ)) (h1 : ThmA1 C c₁ M 𝒦)
    (ω : IntermediateField ℚ ℂ → ℂ)
    (hω : ∀ K ∈ 𝒦, ω K ∈ K ∧ IsIntegral ℤ (ω K) ∧ (ω K).im ≠ 0) :
    ∃ (M₁ : ℝ) (n₁ : ℕ), 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        ∃ K ∈ 𝒦, ∃ γ β : ℂ, γ ≠ 0 ∧
          (1 - ε) * P.card ≤ ({z | z ∈ P ∧
            BoxPt K (M₁ * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard := by
  obtain ⟨A₀, X₀, n₁, _, _, hn₁, hmain⟩ := thm_5_6_of_thmA1 C c₁ M hC hc₁ 𝒦 h1 ω hω
  let term : IntermediateField ℚ ℂ → ℝ := fun K =>
    if hK : K ∈ 𝒦 then
      @omegaNormSum K (h1.1 K hK).1 (ω K) (hω K hK).1
    else 0
  have hterm_nn : ∀ K ∈ 𝒦, 0 ≤ term K := fun K hK => by
    dsimp only [term]
    rw [dite_eq_left_of_eq_true (eq_true hK)]
    exact @omegaNormSum_nonneg K (h1.1 K hK).1 (ω K) (hω K hK).1
  let B_max : ℝ := 1 + ∑ K ∈ 𝒦, term K
  have hBmax : 0 ≤ B_max := by
    have : 0 ≤ ∑ K ∈ 𝒦, term K := Finset.sum_nonneg hterm_nn
    linarith
  obtain ⟨m_hom, hm_pos, M₁, hrem⟩ := rem_6_2 X₀ B_max ε hBmax hε
  refine ⟨M₁, n₁, hn₁, fun P hPn hDP => ?_⟩
  obtain ⟨K, hK, hfd, γ, β, hγ, hP'K, _, _, htail⟩ := hmain P hPn hDP
  have hinj_sim : Function.Injective (simil γ β) := fun a b h => by
    simp only [simil] at h
    exact mul_left_cancel₀ hγ (add_right_cancel h)
  let P' := P.image (simil γ β)
  have hcardP' : P'.card = P.card := Finset.card_image_of_injective P hinj_sim
  have hωK : ω K ∈ K := (hω K hK).1
  have hωint : IsIntegral ℤ (ω K) := (hω K hK).2.1
  have hωim : (ω K).im ≠ 0 := (hω K hK).2.2
  have hconj : ConjStable K := (h1.1 K hK).2.1
  let W : ℂ → ℝ := fun z => (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z
  have hBc_le : omegaNormSum K (ω K) hωK ≤ B_max := by
    have hsingle : term K ≤ ∑ K' ∈ 𝒦, term K' := Finset.single_le_sum hterm_nn hK
    have hteq : term K = omegaNormSum K (ω K) hωK := by
      dsimp only [term]
      rw [dite_eq_left_of_eq_true (eq_true hK)]
    linarith
  have hbox : ∀ z ∈ P', ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ W z ∧
      BoxPt K (q * B_max * W z * (P'.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (q * z) := by
    intro z hz
    refine ⟨denomQ K (ω K) z, denomQ_pos_of_mem K (ω K) z, ?_, ?_⟩
    · have hH1 := one_le_heightH K (ω K) P'.card z
      change (denomQ K (ω K) z : ℝ) ≤ (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z
      nlinarith
    · have hb := boxPt_denomQ_mul K hconj (ω K) hωK hωint hωim P'.card (by omega) (hP'K z hz)
      obtain ⟨hzK, hint, hnorm⟩ := hb
      refine ⟨hzK, hint, fun σ => (hnorm σ).trans ?_⟩
      change (denomQ K (ω K) z : ℝ) * omegaNormSum K (ω K) hωK * W z *
          (P'.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤
        (denomQ K (ω K) z : ℝ) * B_max * W z * (P'.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
      have hW0 : 0 ≤ W z := mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one (one_le_heightH K (ω K) P'.card z))
      have hR0 : 0 ≤ (P'.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) := by positivity
      have hq0 : 0 ≤ (denomQ K (ω K) z : ℝ) := Nat.cast_nonneg _
      have h1' : (denomQ K (ω K) z : ℝ) * omegaNormSum K (ω K) hωK ≤ (denomQ K (ω K) z : ℝ) * B_max :=
        mul_le_mul_of_nonneg_left hBc_le hq0
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1' hW0) hR0
  have hres := hrem K P' (coord₁ (ω K)) (coord₂ (ω K)) W
    (fun a _ b _ hab => by
      have h1' : coord₁ (ω K) a = coord₁ (ω K) b := congrArg Prod.fst hab
      have h2' : coord₂ (ω K) a = coord₂ (ω K) b := congrArg Prod.snd hab
      rw [coord_decomp (ω K) a hωim, coord_decomp (ω K) b hωim, h1', h2'])
    hbox
    (fun X hX => by
      simpa [hcardP', P', W] using htail X hX)
  refine ⟨K, hK, (m_hom : ℂ) * γ, (m_hom : ℂ) * β, mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') hγ, ?_⟩
  rw [hcardP'] at hres
  refine hres.trans ?_
  have hset_eq : ({z | z ∈ P' ∧ BoxPt K (M₁ * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ((m_hom : ℂ) * z)} : Set ℂ) =
      (simil γ β) '' {z | z ∈ P ∧ BoxPt K (M₁ * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil ((m_hom : ℂ) * γ) ((m_hom : ℂ) * β) z)} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, P', Finset.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hbox'⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      simpa [simil, mul_add, mul_assoc] using hbox'
    · rintro ⟨z, ⟨hz, hbox'⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      simpa [simil, mul_add, mul_assoc] using hbox'
  rw [hset_eq, Set.ncard_image_of_injective _ hinj_sim]

/-- Non-vacuity sanity check: `ℚ(i)` with `ω = i` satisfies all hypotheses of
`thm_5_6_single_field_tail`, and `coord₁ i (a + b i) = a`, `coord₂ i (a + b i) = b`. -/
theorem thm_5_6_nonvacuous_gaussian :
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
    FiniteDimensional ℚ K ∧ ConjStable K ∧
      Complex.I ∈ K ∧ IsIntegral ℤ Complex.I ∧ Complex.I.im ≠ 0 ∧
      (∀ a b : ℝ, coord₁ Complex.I ((a : ℂ) + (b : ℂ) * Complex.I) = a ∧
                  coord₂ Complex.I ((a : ℂ) + (b : ℂ) * Complex.I) = b) := by
  dsimp only
  have hIint : IsIntegral ℤ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), ?_⟩
    simp [Complex.I_sq]
  have hIalg : IsIntegral ℚ Complex.I := hIint.tower_top
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hIalg
  have hImem : Complex.I ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton Complex.I)
  have hconj : ConjStable (IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)) := by
    let conjSub : IntermediateField ℚ ℂ :=
      { carrier := {z | conj z ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)}
        mul_mem' := fun ha hb => by simpa [map_mul] using mul_mem ha hb
        one_mem' := by simp
        add_mem' := fun ha hb => by simpa [map_add] using add_mem ha hb
        zero_mem' := by simp
        algebraMap_mem' := fun q => by
          change conj (algebraMap ℚ ℂ q) ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
          simp
        inv_mem' := fun a ha => by
          change conj a⁻¹ ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
          rw [map_inv₀]
          exact inv_mem ha }
    have hle : IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ) ≤ conjSub := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      change conj Complex.I ∈ IntermediateField.adjoin ℚ ({Complex.I} : Set ℂ)
      rw [Complex.conj_I]
      exact neg_mem hImem
    exact fun z hz => hle hz
  refine ⟨hfd, hconj, hImem, hIint, by simp, fun a b => ?_⟩
  have := coord_unique Complex.I ((a : ℂ) + (b : ℂ) * Complex.I) (by simp) a b rfl
  exact ⟨this.1.symm, this.2.symm⟩

end

end PlanarDistinctDistances
