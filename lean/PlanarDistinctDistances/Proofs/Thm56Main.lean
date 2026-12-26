-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Proofs.Thm56Setup
public import PlanarDistinctDistances.Proofs.Thm56Step1
public import PlanarDistinctDistances.Proofs.Thm56SieveLattice
public import PlanarDistinctDistances.Proofs.Thm56Step3Markov
public import PlanarDistinctDistances.Proofs.Thm56Step4
public import PlanarDistinctDistances.Paper.Statements

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Theorem 5.6 (Coordinate Projections) — Main Assembly

Assembles Pieces 1–4 and Steps 1–4 (`MertensNumberField`, `Thm52Bound`, `Thm56Step1`,
`Thm56SieveLattice`, `Thm56Step3Markov`, `Thm56Step4`) into:
1. `thm_5_6_single_field_tail`: the dyadic projection tail bound `(5.13)`
   `|π({z ∈ P : X ≤ Q(z) H(z) < 2 X})| ≤ √n / X²` for a fixed `(C, K, ω, c₁, M)`.
2. `thm_5_6_single_field_proj`: the total projection bound `|π(P)| ≤ A₀ √n` for a fixed
   `(C, K, ω, c₁, M)`.
3. `thm_5_6_of_thmA1`: the full printed Theorem 5.6 uniform over the finite field list `𝒦`
   of Theorem 4.10(1) (`ThmA1`), choosing `ω_K ∈ 𝒪_K \ ℝ` once per field and applying the §5.1
   homothety `f₀ P` to place the core in `𝒪_F²`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors Classical
open NumberField IsDedekindDomain

namespace PlanarDistinctDistances

noncomputable section

/-! ### Section 0: Elementary `ℝ` Finset Product / Sum Helpers -/

private lemma real_one_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma real_single_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 1 ≤ f a := hf a ha
  have h2 : 1 ≤ ∏ i ∈ s.erase a, f i :=
    real_one_le_prod (s.erase a) f fun i hi => hf i (Finset.mem_of_mem_erase hi)
  nlinarith

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hle hfs (hfa.trans hga)

private lemma real_sum_biUnion_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hdisj : Disjoint (t i) (s.biUnion t \ t i) := Finset.disjoint_sdiff
    have hunion : t i ∪ s.biUnion t = t i ∪ (s.biUnion t \ t i) :=
      Finset.union_sdiff_self_eq_union.symm
    rw [hunion, Finset.sum_union hdisj]
    have hsub : ∑ a ∈ s.biUnion t \ t i, f a ≤ ∑ a ∈ s.biUnion t, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun a _ _ => hf a
    linarith

private lemma sum_filter_card_comm {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    ∑ a ∈ A, ((B.filter (fun b => R a b)).card : ℝ) =
      ∑ b ∈ B, ((A.filter (fun a => R a b)).card : ℝ) := by
  have h : ∑ a ∈ A, (B.filter (fun b => R a b)).card =
      ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  exact_mod_cast h

private lemma sum_filter_card_sq_comm {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) :
    ∑ a ∈ A, ((B.filter (fun b => R a b)).card : ℝ) ^ 2 =
      ∑ b ∈ B, ∑ b' ∈ B, ((A.filter (fun a => R a b ∧ R a b')).card : ℝ) := by
  have h : ∑ a ∈ A, ((B.filter (fun b => R a b)).card) ^ 2 =
      ∑ b ∈ B, ∑ b' ∈ B, (A.filter (fun a => R a b ∧ R a b')).card := by
    simp only [sq, Finset.card_filter]
    calc ∑ a ∈ A, (∑ b ∈ B, if R a b then 1 else 0) * (∑ b' ∈ B, if R a b' then 1 else 0)
        = ∑ a ∈ A, ∑ b ∈ B, ∑ b' ∈ B,
          (if R a b then 1 else 0) * (if R a b' then 1 else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => Finset.mul_sum ..
      _ = ∑ b ∈ B, ∑ a ∈ A, ∑ b' ∈ B,
          (if R a b then 1 else 0) * (if R a b' then 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A,
          (if R a b then 1 else 0) * (if R a b' then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ b ∈ B, ∑ b' ∈ B, ∑ a ∈ A,
          (if R a b ∧ R a b' then 1 else 0) := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
            Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
  exact_mod_cast h

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] [DecidablePred (fun x => ¬ p x)] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  trans ∑ _x ∈ s, (1 : ℕ)
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : p x <;> simp [h]
  · simp

/-! ### Section 1: Coordinates, `realSubfield`, and Degree 2 -/

private lemma coord_decomp (ω : ℂ) (hωim : ω.im ≠ 0) (z : ℂ) :
    z = (coord₁ ω z : ℂ) + (coord₂ ω z : ℂ) * ω := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, coord₁]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, coord₂, div_mul_cancel₀ _ hωim]

private lemma coord₂_eq_sub_conj_div (ω : ℂ) (hωim : ω.im ≠ 0) (z : ℂ) :
    (coord₂ ω z : ℂ) = (z - conj z) / (ω - conj ω) := by
  have hωne : ω - conj ω ≠ 0 := by
    intro h
    have him : (ω - conj ω).im = 0 := by rw [h]; simp
    simp [Complex.conj_im] at him
    exact hωim him
  rw [eq_div_iff hωne]
  apply Complex.ext
  · simp [coord₂, Complex.conj_re]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.conj_im, Complex.sub_re, Complex.conj_re, zero_mul, add_zero, sub_neg_eq_add, coord₂]
    calc z.im / ω.im * (ω.im + ω.im)
        = z.im / ω.im * ω.im + z.im / ω.im * ω.im := by ring
      _ = z.im + z.im := by rw [div_mul_cancel₀ _ hωim]

private lemma coord_mem_realSubfield (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {z : ℂ} (hzK : z ∈ K) :
    (coord₁ ω z : ℂ) ∈ realSubfield K ∧ (coord₂ ω z : ℂ) ∈ realSubfield K := by
  have h2K : (coord₂ ω z : ℂ) ∈ K := by
    rw [coord₂_eq_sub_conj_div ω hωim z]
    exact K.div_mem (K.sub_mem hzK (hconj z hzK)) (K.sub_mem hωK (hconj ω hωK))
  have h1eq : (coord₁ ω z : ℂ) = z - (coord₂ ω z : ℂ) * ω := by
    have h := coord_decomp ω hωim z
    linear_combination -h
  have h1K : (coord₁ ω z : ℂ) ∈ K := by
    rw [h1eq]
    exact K.sub_mem hzK (K.mul_mem h2K hωK)
  exact ⟨⟨h1K, Complex.ofReal_im _⟩, ⟨h2K, Complex.ofReal_im _⟩⟩

private lemma phiCoords_coe (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {z : ℂ} (hzK : z ∈ K) :
    ((phiCoords K ω z).1 : ℂ) = (coord₁ ω z : ℂ) ∧
    ((phiCoords K ω z).2 : ℂ) = (coord₂ ω z : ℂ) := by
  have hm := coord_mem_realSubfield K hconj ω hωK hωim hzK
  simp [phiCoords, hm]

private def realSubfieldBasisEquiv (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    (Fin 2 → realSubfield K) ≃ₗ[realSubfield K] K where
  toFun f := algebraMap (realSubfield K) K (f 0) +
    algebraMap (realSubfield K) K (f 1) * ⟨ω, hωK⟩
  invFun x := ![ (phiCoords K ω (x : ℂ)).1, (phiCoords K ω (x : ℂ)).2 ]
  map_add' f g := Subtype.ext (by simp [realSubfieldIncl]; ring)
  map_smul' c f := Subtype.ext (by
    change ((c : ℂ) * (f 0 : ℂ) + (c : ℂ) * (f 1 : ℂ) * ω) =
      (c : ℂ) * ((f 0 : ℂ) + (f 1 : ℂ) * ω)
    ring)
  left_inv f := by
    let z : ℂ := ((f 0 : realSubfield K) : ℂ) + ((f 1 : realSubfield K) : ℂ) * ω
    have hzK : z ∈ K := K.add_mem (f 0).2.1 (K.mul_mem (f 1).2.1 hωK)
    have hf0im : ((f 0 : realSubfield K) : ℂ).im = 0 := (f 0).2.2
    have hf1im : ((f 1 : realSubfield K) : ℂ).im = 0 := (f 1).2.2
    have hc2 : (coord₂ ω z : ℂ) = ((f 1 : realSubfield K) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, coord₂, z, Complex.add_im, Complex.mul_im,
          hf0im, hf1im, zero_mul, add_zero, zero_add]
        exact mul_div_cancel_right₀ _ hωim
      · simp [hf1im]
    have hc1 : (coord₁ ω z : ℂ) = ((f 0 : realSubfield K) : ℂ) := by
      have hd := coord_decomp ω hωim z
      rw [hc2] at hd
      linear_combination -hd
    have hphi := phiCoords_coe K hconj ω hωK hωim hzK
    funext i
    fin_cases i
    · apply Subtype.ext
      change ((phiCoords K ω z).1 : ℂ) = ((f 0 : realSubfield K) : ℂ)
      rw [hphi.1, hc1]
    · apply Subtype.ext
      change ((phiCoords K ω z).2 : ℂ) = ((f 1 : realSubfield K) : ℂ)
      rw [hphi.2, hc2]
  right_inv x := by
    apply Subtype.ext
    have hphi := phiCoords_coe K hconj ω hωK hωim x.2
    change ((phiCoords K ω (x : ℂ)).1 : ℂ) + ((phiCoords K ω (x : ℂ)).2 : ℂ) * ω = (x : ℂ)
    rw [hphi.1, hphi.2]
    exact (coord_decomp ω hωim (x : ℂ)).symm

private lemma finrank_realSubfield_K (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    Module.finrank (realSubfield K) K = 2 := by
  have h := (realSubfieldBasisEquiv K hconj ω hωK hωim).finrank_eq
  rw [Module.finrank_fin_fun] at h
  exact h.symm

private lemma finrank_eq_two_mul_realSubfield (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    Module.finrank ℚ K = 2 * Module.finrank ℚ (realSubfield K) := by
  have h := Module.finrank_mul_finrank ℚ (realSubfield K) K
  rw [finrank_realSubfield_K K hconj ω hωK hωim] at h
  linarith

private lemma finrank_pos_K (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    0 < Module.finrank ℚ K :=
  Module.finrank_pos

/-! ### Section 2: Algebraic / Number-Theoretic API Bridges -/

private lemma ideal_absNorm_pos_and_mem {F : Type*} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    1 ≤ Ideal.absNorm I ∧ ((Ideal.absNorm I : ℕ) : 𝓞 F) ∈ I := by
  have hne : Ideal.absNorm I ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hI
  exact ⟨Nat.one_le_iff_ne_zero.mpr hne, Ideal.absNorm_mem I⟩

private lemma mem_primesLE_iff (F : Type*) [Field F] [NumberField F]
    (y : ℝ) (p : HeightOneSpectrum (𝓞 F)) :
    p ∈ TauCeti.primesLE F y ↔ (Ideal.absNorm p.asIdeal : ℝ) ≤ y := by
  first
  | (simp; done)
  | (simp [TauCeti.primesLE]; done)
  | (unfold TauCeti.primesLE; simp; done)
  | (by_cases hy : 0 ≤ y
     · simp [TauCeti.primesLE, hy, Nat.le_floor_iff hy]; done
     · push_neg at hy
       have hp1 := (ideal_absNorm_pos_and_mem p.asIdeal p.ne_bot).1
       have h1 : ¬ ((Ideal.absNorm p.asIdeal : ℝ) ≤ y) := by
         have : (0 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := Nat.cast_nonneg _
         linarith only [hy, this]
       have hfl : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos hy.le
       simp [TauCeti.primesLE, not_le.mpr hy, h1, hfl]
       omega)

private lemma infinitePlace_sum_mult (F : Type*) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, w.mult = Module.finrank ℚ F :=
  InfinitePlace.sum_mult_eq

private lemma infinitePlace_mult_pos {F : Type*} [Field F] (w : InfinitePlace F) :
    1 ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> omega

private lemma infinitePlace_natCast {F : Type*} [Field F] (w : InfinitePlace F) (q : ℕ) :
    w (q : F) = (q : ℝ) := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply, map_natCast]
  simp

private lemma card_embeddings_eq_finrank (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    Fintype.card (K →+* ℂ) = Module.finrank ℚ K :=
  NumberField.Embeddings.card K ℂ

private lemma splitPrimeSide_liesOver (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K))) (b : Bool)
    (a : 𝓞 (realSubfield K)) :
    algebraMap (𝓞 (realSubfield K)) (𝓞 K) a ∈ (splitPrimeSide K hconj p b).asIdeal ↔
      a ∈ p.asIdeal := by
  have h0 : (splitPrime₀ K p).asIdeal ∈ Ideal.primesOver p.asIdeal (𝓞 K) :=
    splitPrime₀_mem_primesOver K p
  haveI : (splitPrime₀ K p).asIdeal.LiesOver p.asIdeal := h0.2
  have hiff0 : algebraMap (𝓞 (realSubfield K)) (𝓞 K) a ∈ (splitPrime₀ K p).asIdeal ↔
      a ∈ p.asIdeal :=
    (Ideal.mem_of_liesOver (P := (splitPrime₀ K p).asIdeal) (p := p.asIdeal) a).symm
  cases b with
  | false => exact hiff0
  | true =>
    change conjInt K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) ∈ (splitPrime₀ K p).asIdeal ↔
      a ∈ p.asIdeal
    have hfix : conjInt K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) =
        algebraMap (𝓞 (realSubfield K)) (𝓞 K) a := by
      apply Subtype.ext
      apply Subtype.ext
      change conj (((a : realSubfield K) : ℂ)) = ((a : realSubfield K) : ℂ)
      exact Complex.conj_eq_iff_im.mpr a.1.2.2
    rw [hfix]
    exact hiff0

private lemma ideal_quotient_fintype_and_absNorm_le (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (I : Ideal (𝓞 K)) (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀) (hmem : (Q₀ : 𝓞 K) ∈ I) :
    Nonempty (Fintype (𝓞 K ⧸ I)) ∧
    (Ideal.absNorm I : ℝ) ≤ (Q₀ : ℝ) ^ Module.finrank ℚ K := by
  let d := Module.finrank ℚ K
  have hQ₀_pos : 0 < Q₀ := by omega
  have hQ₀Z : (0 : ℤ) < (Q₀ : ℤ) := by exact_mod_cast hQ₀_pos
  let φ : (Fin d → Fin Q₀) → 𝓞 K ⧸ I :=
    fun v => Ideal.Quotient.mk I (boxElemOK K (fun i => ((v i : ℕ) : ℤ)))
  have hsurj : Function.Surjective φ := by
    intro y
    rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
    let c : Fin d → ℤ := (basisOK K).repr x
    let r : Fin d → Fin Q₀ := fun i =>
      ⟨(c i % (Q₀ : ℤ)).toNat, by
        have hnn : 0 ≤ c i % (Q₀ : ℤ) := Int.emod_nonneg (c i) (ne_of_gt hQ₀Z)
        have hlt : c i % (Q₀ : ℤ) < (Q₀ : ℤ) := Int.emod_lt_of_pos (c i) hQ₀Z
        omega⟩
    refine ⟨r, ?_⟩
    dsimp [φ]
    apply Ideal.Quotient.eq.mpr
    let q : Fin d → ℤ := fun i => -(c i / (Q₀ : ℤ))
    have hdiff : boxElemOK K (fun i => ((r i : ℕ) : ℤ)) - x = (Q₀ : 𝓞 K) * boxElemOK K q := by
      apply (basisOK K).repr.injective
      ext i
      have h1 : (basisOK K).repr (boxElemOK K (fun j => ((r j : ℕ) : ℤ))) i = ((r i : ℕ) : ℤ) :=
        congrFun ((basisOK K).equivFun.apply_symm_apply (fun j => ((r j : ℕ) : ℤ))) i
      have h2 : (basisOK K).repr (boxElemOK K q) i = q i :=
        congrFun ((basisOK K).equivFun.apply_symm_apply q) i
      have h3 : (basisOK K).repr ((Q₀ : 𝓞 K) * boxElemOK K q) i = (Q₀ : ℤ) * q i := by
        have hsmul : (Q₀ : 𝓞 K) * boxElemOK K q = (Q₀ : ℤ) • boxElemOK K q := by
          rw [zsmul_eq_mul, Int.cast_natCast]
        rw [hsmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, h2]
      rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, h1, h3]
      change ((r i : ℕ) : ℤ) - c i = (Q₀ : ℤ) * (-(c i / (Q₀ : ℤ)))
      have hnn : 0 ≤ c i % (Q₀ : ℤ) := Int.emod_nonneg (c i) (ne_of_gt hQ₀Z)
      have hr_eq : ((r i : ℕ) : ℤ) = c i % (Q₀ : ℤ) := Int.toNat_of_nonneg hnn
      have hdiv := Int.mul_ediv_add_emod (c i) (Q₀ : ℤ)
      linear_combination hr_eq + hdiv
    rw [hdiff]
    exact I.mul_mem_right _ hmem
  haveI : Fintype (𝓞 K ⧸ I) := Fintype.ofSurjective φ hsurj
  have hcard_le : Nat.card (𝓞 K ⧸ I) ≤ Q₀ ^ d := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (𝓞 K ⧸ I)
        ≤ Fintype.card (Fin d → Fin Q₀) := Fintype.card_le_of_surjective φ hsurj
      _ = Q₀ ^ d := by simp [Fintype.card_fun, Fintype.card_fin]
  have hnorm_eq : Ideal.absNorm I = Nat.card (𝓞 K ⧸ I) := Ideal.absNorm_apply I
  refine ⟨⟨inferInstance⟩, ?_⟩
  rw [hnorm_eq]
  exact_mod_cast hcard_le

private lemma absNorm_le_pow_of_natCast_mem (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀)
    (hmem : (Q₀ : 𝓞 K) ∈ P.asIdeal) :
    (Ideal.absNorm P.asIdeal : ℝ) ≤ (Q₀ : ℝ) ^ Module.finrank ℚ K :=
  (ideal_quotient_fintype_and_absNorm_le K P.asIdeal Q₀ hQ₀ hmem).2

private lemma absNorm_map_le_sq (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (hdeg : Module.finrank (realSubfield K) K = 2) :
    Ideal.absNorm (p.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K))) ≤
      (Ideal.absNorm p.asIdeal) ^ 2 := by
  let F := realSubfield K
  have hdegF : Module.finrank F K = 2 := hdeg
  haveI : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  let ι : 𝓞 F →+* 𝓞 K := algebraMap (𝓞 F) (𝓞 K)
  let I_map : Ideal (𝓞 K) := p.asIdeal.map ι
  obtain ⟨hp1, hpmem⟩ := ideal_absNorm_pos_and_mem p.asIdeal p.ne_bot
  have hImap_mem : ((Ideal.absNorm p.asIdeal : ℕ) : 𝓞 K) ∈ I_map := by
    have h1 := Ideal.mem_map_of_mem ι hpmem
    rwa [map_natCast] at h1
  haveI : Fintype (𝓞 F ⧸ p.asIdeal) :=
    Classical.choice (ideal_quotient_fintype_and_absNorm_le F p.asIdeal _ hp1 hpmem).1
  haveI : Fintype (𝓞 K ⧸ I_map) :=
    Classical.choice (ideal_quotient_fintype_and_absNorm_le K I_map _ hp1 hImap_mem).1
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  letI : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  let toQuot : 𝓞 F ⧸ p.asIdeal →+* 𝓞 K ⧸ I_map :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk I_map).comp ι)
      fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem ι ha)
  letI : Algebra (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ I_map) := toQuot.toAlgebra
  have hsmul_mk : ∀ (a : 𝓞 F) (x : 𝓞 K),
      (Ideal.Quotient.mk p.asIdeal a) • (Ideal.Quotient.mk I_map x) =
        Ideal.Quotient.mk I_map (ι a * x) := by
    intro a x
    rw [Algebra.smul_def]
    change toQuot (Ideal.Quotient.mk p.asIdeal a) * Ideal.Quotient.mk I_map x =
      Ideal.Quotient.mk I_map (ι a * x)
    dsimp only [toQuot]
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, ← map_mul]
  have hdep3 : ∀ y : Fin 3 → (𝓞 K ⧸ I_map),
      ∃ b : Fin 3 → (𝓞 F ⧸ p.asIdeal),
        (∑ i : Fin 3, b i • y i = 0) ∧ ∃ i₀ : Fin 3, b i₀ ≠ 0 := by
    intro y
    let x : Fin 3 → 𝓞 K := fun i => Classical.choose (Ideal.Quotient.mk_surjective (y i))
    have hxy : ∀ i : Fin 3, Ideal.Quotient.mk I_map (x i) = y i :=
      fun i => Classical.choose_spec (Ideal.Quotient.mk_surjective (y i))
    let L : (Fin 3 → F) →ₗ[F] K :=
      { toFun := fun c => ∑ i : Fin 3, algebraMap F K (c i) * (x i : K)
        map_add' := fun c₁ c₂ => by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
            Algebra.smul_def, Finset.mul_sum, mul_assoc] }
    have hL_not_inj : ¬ Function.Injective L := by
      intro hinj
      let e : (Fin 3 → F) ≃ₗ[F] LinearMap.range L := LinearEquiv.ofInjective L hinj
      have h1 : Module.finrank F (Fin 3 → F) = Module.finrank F (LinearMap.range L) := e.finrank_eq
      have h2 : Module.finrank F (LinearMap.range L) ≤ Module.finrank F K := Submodule.finrank_le _
      rw [Module.finrank_fin_fun] at h1
      omega
    have hker : ∃ c : Fin 3 → F, L c = 0 ∧ c ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hL_not_inj
      rw [injective_iff_map_eq_zero]
      exact hall
    rcases hker with ⟨c, hLc, hc0⟩
    have hc_ne : ∃ i₀ : Fin 3, c i₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hc0 (funext hall)
    rcases hc_ne with ⟨i₀, hci₀⟩
    let num : Fin 3 → 𝓞 F := fun i => (Classical.choose (IsLocalization.mk'_surjective (𝓞 F)⁰ (c i))).1
    let den : Fin 3 → (𝓞 F)⁰ := fun i => (Classical.choose (IsLocalization.mk'_surjective (𝓞 F)⁰ (c i))).2
    have hnd : ∀ i : Fin 3, algebraMap (𝓞 F) F (den i) * c i = algebraMap (𝓞 F) F (num i) := by
      intro i
      have hspec := Classical.choose_spec (IsLocalization.mk'_surjective (𝓞 F)⁰ (c i))
      rw [← hspec]
      exact IsLocalization.mk'_spec' F (num i) (den i)
    let D : 𝓞 F := ∏ j : Fin 3, (den j : 𝓞 F)
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
    let a : Fin 3 → 𝓞 F := fun i => num i * ∏ j ∈ Finset.univ.erase i, (den j : 𝓞 F)
    have ha_eq : ∀ i : Fin 3, algebraMap (𝓞 F) F (a i) = algebraMap (𝓞 F) F D * c i := by
      intro i
      dsimp only [a, D]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (den j : 𝓞 F)) (Finset.mem_univ i)]
      rw [map_mul, map_mul, mul_comm (algebraMap (𝓞 F) F (den i : 𝓞 F)), mul_assoc, hnd i, mul_comm]
    have ha_ne : a i₀ ≠ 0 := by
      intro h0
      have hF0 : algebraMap (𝓞 F) F (a i₀) = 0 := by rw [h0, map_zero]
      rw [ha_eq i₀] at hF0
      have hDF0 : algebraMap (𝓞 F) F D ≠ 0 := by
        intro h
        exact hD0 (IsFractionRing.injective (𝓞 F) F (h.trans (map_zero _).symm))
      exact (mul_eq_zero.mp hF0).elim hDF0 hci₀
    have ha_sum : ∑ i : Fin 3, algebraMap F K (algebraMap (𝓞 F) F (a i)) * (x i : K) = 0 := by
      calc ∑ i : Fin 3, algebraMap F K (algebraMap (𝓞 F) F (a i)) * (x i : K)
          = ∑ i : Fin 3, algebraMap F K (algebraMap (𝓞 F) F D) * (algebraMap F K (c i) * (x i : K)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [ha_eq i, map_mul, mul_assoc]
        _ = algebraMap F K (algebraMap (𝓞 F) F D) * L c := by
              rw [← Finset.mul_sum]; rfl
        _ = 0 := by rw [hLc, mul_zero]
    have hmul_le_l : ∀ (A B : Ideal (𝓞 F)), A * B ≤ A := fun A B z hz =>
      Submodule.mul_induction_on hz (fun r hr s _ => A.mul_mem_right s hr) (fun _ _ => A.add_mem)
    have hfactor : ∀ (J : Ideal (𝓞 F)), J ≠ ⊥ →
        ∃ (k : ℕ) (M : Ideal (𝓞 F)), J = p.asIdeal ^ k * M ∧ ¬ (M ≤ p.asIdeal) := by
      have hstrong : ∀ (N : ℕ) (J : Ideal (𝓞 F)), Ideal.absNorm J = N → J ≠ ⊥ →
          ∃ (k : ℕ) (M : Ideal (𝓞 F)), J = p.asIdeal ^ k * M ∧ ¬ (M ≤ p.asIdeal) := by
        intro N
        induction N using Nat.strong_induction_on with
        | ind N ih =>
          intro J hN hJne
          by_cases hle : J ≤ p.asIdeal
          · rcases Ideal.dvd_iff_le.mpr hle with ⟨J', hJ'⟩
            have hJ'ne : J' ≠ ⊥ := by
              intro hbot
              rw [hbot, ← Ideal.zero_eq_bot, mul_zero, Ideal.zero_eq_bot] at hJ'
              exact hJne hJ'
            have hN_eq : Ideal.absNorm J = Ideal.absNorm p.asIdeal * Ideal.absNorm J' := by
              rw [hJ', map_mul]
            have hJ'pos : 1 ≤ Ideal.absNorm J' := (ideal_absNorm_pos_and_mem J' hJ'ne).1
            have hp_ge2 : 2 ≤ Ideal.absNorm p.asIdeal := by
              have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := by
                intro h1
                have hm := hpmem
                rw [h1, Nat.cast_one] at hm
                exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
              omega
            have hlt : Ideal.absNorm J' < N := by
              rw [← hN, hN_eq]
              nlinarith
            obtain ⟨k, M, hM_eq, hM_not⟩ := ih (Ideal.absNorm J') hlt J' rfl hJ'ne
            refine ⟨k + 1, M, ?_, hM_not⟩
            rw [hJ', hM_eq, pow_succ', mul_assoc]
          · exact ⟨0, J, by rw [pow_zero, one_mul], hle⟩
      exact fun J hJne => hstrong (Ideal.absNorm J) J rfl hJne
    have hspan_ne : ∀ i : Fin 3, a i ≠ 0 → Ideal.span {a i} ≠ ⊥ := by
      intro i hai hbot
      have hmem : a i ∈ (⊥ : Ideal (𝓞 F)) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_bot] at hmem
      exact hai hmem
    let S_nz : Finset (Fin 3) := Finset.univ.filter (fun i => a i ≠ 0)
    have hSnz_ne : S_nz.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne⟩⟩
    let k_of : Fin 3 → ℕ := fun i =>
      if h : a i ≠ 0 then Classical.choose (hfactor (Ideal.span {a i}) (hspan_ne i h)) else 0
    obtain ⟨j₀, hj₀S, hj₀_min⟩ := Finset.exists_min_image S_nz k_of hSnz_ne
    have haj₀_ne : a j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hspec_j₀ := Classical.choose_spec (hfactor (Ideal.span {a j₀}) (hspan_ne j₀ haj₀_ne))
    rcases hspec_j₀ with ⟨M₀, hM₀_eq, hM₀_not⟩
    have hk_j₀_eq : k_of j₀ = Classical.choose (hfactor (Ideal.span {a j₀}) (hspan_ne j₀ haj₀_ne)) := by
      dsimp only [k_of]; rw [dif_pos haj₀_ne]
    obtain ⟨c_el, hcM₀, hcp⟩ : ∃ c_el ∈ M₀, c_el ∉ p.asIdeal := Set.not_subset.mp hM₀_not
    have hai_pow : ∀ i : Fin 3, a i ∈ p.asIdeal ^ (k_of j₀) := by
      intro i
      by_cases hi : a i = 0
      · rw [hi]; exact (p.asIdeal ^ (k_of j₀)).zero_mem
      · have hiS : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hkle : k_of j₀ ≤ k_of i := hj₀_min i hiS
        have hk_i_eq : k_of i = Classical.choose (hfactor (Ideal.span {a i}) (hspan_ne i hi)) := by
          dsimp only [k_of]; rw [dif_pos hi]
        rcases Classical.choose_spec (hfactor (Ideal.span {a i}) (hspan_ne i hi)) with ⟨Mi, hMi_eq, _⟩
        rw [← hk_i_eq] at hMi_eq
        have hpow_le : p.asIdeal ^ (k_of i) * Mi ≤ p.asIdeal ^ (k_of j₀) := by
          rw [show k_of i = k_of j₀ + (k_of i - k_of j₀) by omega, pow_add, mul_assoc]
          exact hmul_le_l _ _
        exact hpow_le (hMi_eq ▸ Ideal.subset_span (Set.mem_singleton _))
    have hba_ex : ∀ i : Fin 3, ∃ bi : 𝓞 F, c_el * a i = a j₀ * bi := by
      intro i
      have hmul_mem : c_el * a i ∈ M₀ * p.asIdeal ^ (k_of j₀) :=
        Submodule.mul_mem_mul hcM₀ (hai_pow i)
      rw [mul_comm, hk_j₀_eq, ← hM₀_eq] at hmul_mem
      exact Ideal.mem_span_singleton.mp hmul_mem
    let bOK : Fin 3 → 𝓞 F := fun i => Classical.choose (hba_ex i)
    have hbOK_eq : ∀ i : Fin 3, c_el * a i = a j₀ * bOK i :=
      fun i => Classical.choose_spec (hba_ex i)
    have hb_j₀ : bOK j₀ = c_el := by
      have h1 : a j₀ * bOK j₀ = a j₀ * c_el := (hbOK_eq j₀).symm.trans (mul_comm c_el (a j₀))
      exact mul_left_cancel₀ haj₀_ne h1
    have hj₀ : bOK j₀ ∉ p.asIdeal := hb_j₀ ▸ hcp
    have ha_sum_OK : ∑ i : Fin 3, ι (a i) * x i = 0 := by
      apply Subtype.ext
      change algebraMap (𝓞 K) K (∑ i : Fin 3, ι (a i) * x i) = 0
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ha_sum
      rw [map_mul]
      rfl
    have hb_sum_OK : ∑ i : Fin 3, ι (bOK i) * x i = 0 := by
      have hιj₀_ne : ι (a j₀) ≠ 0 := by
        intro h0
        apply haj₀_ne
        have h1 : algebraMap (𝓞 K) K (ι (a j₀)) = 0 := by rw [h0, map_zero]
        have h2 : algebraMap F K (algebraMap (𝓞 F) F (a j₀)) = 0 := h1
        have h3 : algebraMap (𝓞 F) F (a j₀) = 0 :=
          (algebraMap F K).injective (h2.trans (map_zero _).symm)
        exact IsFractionRing.injective (𝓞 F) F (h3.trans (map_zero _).symm)
      have hmul0 : ι (a j₀) * ∑ i : Fin 3, ι (bOK i) * x i = 0 := by
        calc ι (a j₀) * ∑ i : Fin 3, ι (bOK i) * x i
            = ∑ i : Fin 3, ι (a j₀ * bOK i) * x i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← mul_assoc, ← map_mul]
          _ = ∑ i : Fin 3, ι (c_el * a i) * x i :=
                Finset.sum_congr rfl fun i _ => by rw [hbOK_eq i]
          _ = ι c_el * ∑ i : Fin 3, ι (a i) * x i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                calc ι (c_el * a i) * x i = (ι c_el * ι (a i)) * x i := by rw [map_mul]
                  _ = ι c_el * (ι (a i) * x i) := mul_assoc _ _ _
          _ = 0 := by rw [ha_sum_OK, mul_zero]
      exact (mul_eq_zero.mp hmul0).resolve_left hιj₀_ne
    refine ⟨fun i => Ideal.Quotient.mk p.asIdeal (bOK i), ?_, j₀, ?_⟩
    · calc ∑ i : Fin 3, (Ideal.Quotient.mk p.asIdeal (bOK i)) • y i
          = ∑ i : Fin 3, (Ideal.Quotient.mk p.asIdeal (bOK i)) • (Ideal.Quotient.mk I_map (x i)) :=
            Finset.sum_congr rfl fun i _ => by rw [hxy i]
        _ = ∑ i : Fin 3, Ideal.Quotient.mk I_map (ι (bOK i) * x i) :=
            Finset.sum_congr rfl fun i _ => hsmul_mk (bOK i) (x i)
        _ = Ideal.Quotient.mk I_map (∑ i : Fin 3, ι (bOK i) * x i) := (map_sum ..).symm
        _ = 0 := by rw [hb_sum_OK, map_zero]
    · intro h0
      exact hj₀ (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  haveI : Module.Finite (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ I_map) :=
    ⟨⟨Finset.univ, Submodule.eq_top_iff'.mpr fun v =>
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_univ v))⟩⟩
  let B := Module.finBasis (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ I_map)
  have hfr : Module.finrank (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ I_map) ≤ 2 := by
    by_contra hgt
    push_neg at hgt
    let y : Fin 3 → (𝓞 K ⧸ I_map) := fun i => B ⟨i.1, by omega⟩
    obtain ⟨b, hbsum, i₀, hbi₀⟩ := hdep3 y
    have h0 : B.repr (∑ i : Fin 3, b i • y i) ⟨i₀.1, by omega⟩ = 0 := by
      rw [hbsum, map_zero, Finsupp.zero_apply]
    rw [map_sum, Finsupp.finsetSum_apply] at h0
    have hterm : ∀ i : Fin 3, B.repr (b i • y i) ⟨i₀.1, by omega⟩ =
        if i = i₀ then b i else 0 := by
      intro i
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      dsimp only [y]
      rw [B.repr_self, Finsupp.single_apply]
      by_cases hi : i = i₀
      · subst hi; simp
      · have hne : (⟨i.1, by omega⟩ : Fin (Module.finrank (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ I_map))) ≠
            ⟨i₀.1, by omega⟩ := fun h => hi (Fin.ext (by simpa using congrArg Fin.val h))
        rw [if_neg hne.symm, if_neg hi, mul_zero]
    rw [Finset.sum_congr rfl fun i _ => hterm i] at h0
    simp at h0
    exact hbi₀ h0
  have hcard_eq : Fintype.card (𝓞 K ⧸ I_map) =
      (Fintype.card (𝓞 F ⧸ p.asIdeal)) ^ Module.finrank (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ I_map) := by
    rw [Fintype.card_congr B.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hnorm_map : Ideal.absNorm I_map = Nat.card (𝓞 K ⧸ I_map) := Ideal.absNorm_apply I_map
  have hnorm_p : Ideal.absNorm p.asIdeal = Nat.card (𝓞 F ⧸ p.asIdeal) := Ideal.absNorm_apply p.asIdeal
  rw [hnorm_map, hnorm_p, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_eq]
  exact Nat.pow_le_pow_right Fintype.card_pos hfr

private lemma splitPrimeSide_absNorm (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (hdeg : Module.finrank (realSubfield K) K = 2)
    (hsp : IsSplitPrime (realSubfield K) K p) (b : Bool) :
    Ideal.absNorm (splitPrimeSide K hconj p b).asIdeal = Ideal.absNorm p.asIdeal := by
  let F := realSubfield K
  let P₀ := splitPrime₀ K p
  let P₁ := splitPrime₁ K hconj p
  -- Step 1: N(P₁) = N(P₀) via conjugation
  have hnorm_conj : Ideal.absNorm P₁.asIdeal = Ideal.absNorm P₀.asIdeal := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    let toF : 𝓞 K ⧸ P₁.asIdeal →+* 𝓞 K ⧸ P₀.asIdeal :=
      Ideal.Quotient.lift P₁.asIdeal ((Ideal.Quotient.mk P₀.asIdeal).comp (conjInt K hconj).toRingHom)
        fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx
    let invF : 𝓞 K ⧸ P₀.asIdeal →+* 𝓞 K ⧸ P₁.asIdeal :=
      Ideal.Quotient.lift P₀.asIdeal ((Ideal.Quotient.mk P₁.asIdeal).comp (conjInt K hconj).toRingHom)
        fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (by
          change conjInt K hconj (conjInt K hconj x) ∈ P₀.asIdeal
          rw [conjInt_invol]; exact hx)
    refine Nat.card_congr ⟨toF, invF, ?_, ?_⟩
    · intro y
      rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
      dsimp only [toF, invF]
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply]
      exact congrArg (Ideal.Quotient.mk P₁.asIdeal) (conjInt_invol K hconj x)
    · intro y
      rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
      dsimp only [toF, invF]
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk, RingHom.comp_apply]
      exact congrArg (Ideal.Quotient.mk P₀.asIdeal) (conjInt_invol K hconj x)
  -- Fintype instances on quotients
  obtain ⟨hp1, hpmem⟩ := ideal_absNorm_pos_and_mem p.asIdeal p.ne_bot
  obtain ⟨hP0_1, hP0_mem⟩ := ideal_absNorm_pos_and_mem P₀.asIdeal P₀.ne_bot
  obtain ⟨hP1_1, hP1_mem⟩ := ideal_absNorm_pos_and_mem P₁.asIdeal P₁.ne_bot
  haveI : Fintype (𝓞 F ⧸ p.asIdeal) :=
    Classical.choice (ideal_quotient_fintype_and_absNorm_le F p.asIdeal _ hp1 hpmem).1
  haveI : Fintype (𝓞 K ⧸ P₀.asIdeal) :=
    Classical.choice (ideal_quotient_fintype_and_absNorm_le K P₀.asIdeal _ hP0_1 hP0_mem).1
  haveI : Fintype (𝓞 K ⧸ P₁.asIdeal) :=
    Classical.choice (ideal_quotient_fintype_and_absNorm_le K P₁.asIdeal _ hP1_1 hP1_mem).1
  -- Step 2: N(p) ≤ N(P₀)
  have hnorm_p_card : Ideal.absNorm p.asIdeal = Nat.card (𝓞 F ⧸ p.asIdeal) := Ideal.absNorm_apply p.asIdeal
  have hnorm_P0_card : Ideal.absNorm P₀.asIdeal = Nat.card (𝓞 K ⧸ P₀.asIdeal) := Ideal.absNorm_apply P₀.asIdeal
  have hnorm_P1_card : Ideal.absNorm P₁.asIdeal = Nat.card (𝓞 K ⧸ P₁.asIdeal) := Ideal.absNorm_apply P₁.asIdeal
  have hnorm_ge : Ideal.absNorm p.asIdeal ≤ Ideal.absNorm P₀.asIdeal := by
    rw [hnorm_p_card, hnorm_P0_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let incl : 𝓞 F ⧸ p.asIdeal →+* 𝓞 K ⧸ P₀.asIdeal :=
      Ideal.Quotient.lift p.asIdeal
        ((Ideal.Quotient.mk P₀.asIdeal).comp (algebraMap (𝓞 F) (𝓞 K)))
        fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr
          ((splitPrimeSide_liesOver K hconj p false a).mpr ha)
    have hinj : Function.Injective incl := by
      intro x y hxy
      rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
      rcases Ideal.Quotient.mk_surjective y with ⟨c, rfl⟩
      dsimp only [incl] at hxy
      rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.comp_apply] at hxy
      apply Ideal.Quotient.eq.mpr
      have hmem : algebraMap (𝓞 F) (𝓞 K) (a - c) ∈ P₀.asIdeal := by
        rw [map_sub]
        exact Ideal.Quotient.eq.mp hxy
      exact (splitPrimeSide_liesOver K hconj p false (a - c)).mp hmem
    exact Fintype.card_le_of_injective incl hinj
  -- Step 3: P₀ ≠ P₁ from Nat.card (primesOver p (𝓞 K)) = 2
  have hP0_ne_P1 : P₀.asIdeal ≠ P₁.asIdeal := by
    have hcard2 : Nat.card (Ideal.primesOver p.asIdeal (𝓞 K)) = 2 := hsp
    haveI : Finite (Ideal.primesOver p.asIdeal (𝓞 K)) := by
      by_contra hinf
      haveI : Infinite (Ideal.primesOver p.asIdeal (𝓞 K)) := not_finite_iff_infinite.mp hinf
      have h0 : Nat.card (Ideal.primesOver p.asIdeal (𝓞 K)) = 0 := Nat.card_eq_zero_of_infinite
      omega
    haveI : Fintype (Ideal.primesOver p.asIdeal (𝓞 K)) := Fintype.ofFinite _
    have hfc : 1 < Fintype.card (Ideal.primesOver p.asIdeal (𝓞 K)) := by
      rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨Q₁, Q₂, hQne⟩ := Fintype.one_lt_card_iff.mp hfc
    obtain ⟨Q, hQmem, hQ_ne_P0⟩ : ∃ Q : Ideal (𝓞 K), Q ∈ Ideal.primesOver p.asIdeal (𝓞 K) ∧ Q ≠ P₀.asIdeal := by
      by_cases h1 : Q₁.1 = P₀.asIdeal
      · exact ⟨Q₂.1, Q₂.2, fun h2 => hQne (Subtype.ext (h1.trans h2.symm))⟩
      · exact ⟨Q₁.1, Q₁.2, h1⟩
    haveI hQp : Q.IsPrime := hQmem.1
    haveI hQlo : Q.LiesOver p.asIdeal := hQmem.2
    have hQ_ne_bot : Q ≠ ⊥ := by
      set q : ℕ := Ideal.absNorm p.asIdeal
      intro hbot
      have hqQ : algebraMap (𝓞 F) (𝓞 K) (q : 𝓞 F) ∈ Q :=
        (Ideal.mem_of_liesOver (P := Q) (p := p.asIdeal) (q : 𝓞 F)).mp hpmem
      rw [hbot, Submodule.mem_bot] at hqQ
      have hq0 : (q : 𝓞 K) = 0 := by rwa [map_natCast] at hqQ
      have hqC : (q : ℂ) = 0 := by
        have := congrArg (fun u : 𝓞 K => ((u : K) : ℂ)) hq0
        simpa using this
      exact (by exact_mod_cast (by omega : q ≠ 0) : (q : ℂ) ≠ 0) hqC
    have hP0_max : P₀.asIdeal.IsMaximal := P₀.isMaximal
    have hP1_max : P₁.asIdeal.IsMaximal := P₁.isMaximal
    have hnotle : ¬ (P₀.asIdeal ≤ Q) := fun hle => hQ_ne_P0 (hP0_max.eq_of_le hQp.ne_top hle).symm
    obtain ⟨u₀, hu₀P0, hu₀Q⟩ : ∃ u₀ ∈ P₀.asIdeal, u₀ ∉ Q := Set.not_subset.mp hnotle
    have hconj_mem_Q : ∀ x ∈ P₀.asIdeal, x ∉ Q → conjInt K hconj x ∈ Q := by
      intro x hxP0 hxQ
      let y : 𝓞 K := x * conjInt K hconj x
      have hy_im : ((y : K) : ℂ).im = 0 := by
        have h1 : ((y : K) : ℂ) = ((x : K) : ℂ) * conj ((x : K) : ℂ) := by
          change ((x : K) : ℂ) * ((conjEquiv K hconj (x : K) : K) : ℂ) = _
          rw [conjEquiv_coe]
        rw [h1, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hyF_mem : ((y : K) : ℂ) ∈ F := ⟨(y : K).2, hy_im⟩
      have hyF_int : IsIntegral ℤ (⟨((y : K) : ℂ), hyF_mem⟩ : F) := by
        have hyC : IsIntegral ℤ ((y : K) : ℂ) :=
          (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).2 y.2
        exact (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := ℂ)).1 hyC
      let yF : 𝓞 F := ⟨⟨((y : K) : ℂ), hyF_mem⟩, hyF_int⟩
      have hyF_eq : algebraMap (𝓞 F) (𝓞 K) yF = y := Subtype.ext (Subtype.ext rfl)
      have hyP0 : y ∈ P₀.asIdeal := P₀.asIdeal.mul_mem_right _ hxP0
      have hyF_p : yF ∈ p.asIdeal := (splitPrimeSide_liesOver K hconj p false yF).mp (hyF_eq.symm ▸ hyP0)
      have hyQ : y ∈ Q := hyF_eq ▸ (Ideal.mem_of_liesOver (P := Q) (p := p.asIdeal) yF).mp hyF_p
      exact (hQp.mem_or_mem hyQ).resolve_left hxQ
    have hP1_le_Q : P₁.asIdeal ≤ Q := by
      intro z hz
      have hz' : conjInt K hconj z ∈ P₀.asIdeal := hz
      have hres : conjInt K hconj (conjInt K hconj z) ∈ Q := by
        by_cases hcz : conjInt K hconj z ∈ Q
        · have hnotQ : conjInt K hconj z + u₀ ∉ Q := fun h => hu₀Q (by
            have := Q.sub_mem h hcz; rwa [add_sub_cancel_left] at this)
          have h1 := hconj_mem_Q (conjInt K hconj z + u₀) (P₀.asIdeal.add_mem hz' hu₀P0) hnotQ
          have h2 := hconj_mem_Q u₀ hu₀P0 hu₀Q
          rw [map_add] at h1
          have := Q.sub_mem h1 h2
          rwa [add_sub_cancel_right] at this
        · exact hconj_mem_Q _ hz' hcz
      rwa [conjInt_invol] at hres
    have hP1_eq_Q : P₁.asIdeal = Q := hP1_max.eq_of_le hQp.ne_top hP1_le_Q
    exact fun h => hQ_ne_P0 (hP1_eq_Q.symm.trans h.symm)
  -- Step 4: N(P₀) * N(P₁) ≤ N(p 𝓞_K) via CRT surjection
  let I_map : Ideal (𝓞 K) := p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))
  have hImap_mem : ((Ideal.absNorm p.asIdeal : ℕ) : 𝓞 K) ∈ I_map := by
    have h1 := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 K)) hpmem
    rwa [map_natCast] at h1
  haveI : Fintype (𝓞 K ⧸ I_map) :=
    Classical.choice (ideal_quotient_fintype_and_absNorm_le K I_map _ hp1 hImap_mem).1
  have hImap_le_P0 : I_map ≤ P₀.asIdeal := Ideal.map_le_iff_le_comap.mpr fun a ha =>
    (splitPrimeSide_liesOver K hconj p false a).mpr ha
  have hImap_le_P1 : I_map ≤ P₁.asIdeal := Ideal.map_le_iff_le_comap.mpr fun a ha =>
    (splitPrimeSide_liesOver K hconj p true a).mpr ha
  have hsup : P₀.asIdeal ⊔ P₁.asIdeal = ⊤ := by
    by_contra hne
    have h0 := P₀.isMaximal.eq_of_le hne le_sup_left
    have h1 := P₁.isMaximal.eq_of_le hne le_sup_right
    exact hP0_ne_P1 (h0.trans h1.symm)
  have h1mem : (1 : 𝓞 K) ∈ P₀.asIdeal ⊔ P₁.asIdeal := hsup ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp h1mem with ⟨u, hu, v, hv, huv⟩
  let φ : 𝓞 K ⧸ I_map →+* (𝓞 K ⧸ P₀.asIdeal) × (𝓞 K ⧸ P₁.asIdeal) :=
    Ideal.Quotient.lift I_map
      ((Ideal.Quotient.mk P₀.asIdeal).prod (Ideal.Quotient.mk P₁.asIdeal))
      fun x hx => Prod.ext
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hImap_le_P0 hx))
        (Ideal.Quotient.eq_zero_iff_mem.mpr (hImap_le_P1 hx))
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨a, b_el⟩
    rcases Ideal.Quotient.mk_surjective a with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective b_el with ⟨y, rfl⟩
    refine ⟨Ideal.Quotient.mk I_map (v * x + u * y), ?_⟩
    dsimp only [φ]
    rw [Ideal.Quotient.lift_mk]
    apply Prod.ext
    · apply Ideal.Quotient.eq.mpr
      have hdiff : v * x + u * y - x = u * (y - x) := by
        calc v * x + u * y - x = v * x + u * y - (u + v) * x := by rw [huv, one_mul]
          _ = u * (y - x) := by ring
      rw [hdiff]
      exact P₀.asIdeal.mul_mem_right _ hu
    · apply Ideal.Quotient.eq.mpr
      have hdiff : v * x + u * y - y = v * (x - y) := by
        calc v * x + u * y - y = v * x + u * y - (u + v) * y := by rw [huv, one_mul]
          _ = v * (x - y) := by ring
      rw [hdiff]
      exact P₁.asIdeal.mul_mem_right _ hv
  have hnorm_Imap_card : Ideal.absNorm I_map = Nat.card (𝓞 K ⧸ I_map) := Ideal.absNorm_apply I_map
  have hP01_le_map : Ideal.absNorm P₀.asIdeal * Ideal.absNorm P₁.asIdeal ≤ Ideal.absNorm I_map := by
    rw [hnorm_P0_card, hnorm_P1_card, hnorm_Imap_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Fintype.card_prod]
    exact Fintype.card_le_of_surjective φ hφ_surj
  -- Step 5: sandwich with N(p 𝓞_K) ≤ N(p)²
  have hmap_le : Ideal.absNorm I_map ≤ (Ideal.absNorm p.asIdeal) ^ 2 :=
    absNorm_map_le_sq K p hdeg
  have hP0_eq : Ideal.absNorm P₀.asIdeal = Ideal.absNorm p.asIdeal := by
    have hsq : Ideal.absNorm P₀.asIdeal * Ideal.absNorm P₀.asIdeal ≤
        Ideal.absNorm p.asIdeal * Ideal.absNorm p.asIdeal := by
      have h1 : Ideal.absNorm P₀.asIdeal * Ideal.absNorm P₀.asIdeal ≤ Ideal.absNorm I_map := by
        rwa [hnorm_conj] at hP01_le_map
      have h2 : (Ideal.absNorm p.asIdeal) ^ 2 = Ideal.absNorm p.asIdeal * Ideal.absNorm p.asIdeal := sq _
      omega
    nlinarith
  cases b with
  | false => exact hP0_eq
  | true => exact hnorm_conj.trans hP0_eq

private lemma basisOK_coord_bound (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (M' : ℝ) (hM' : 1 ≤ M') :
    ∃ C_A : ℝ, 1 ≤ C_A ∧
      ∀ (B : ℝ), 1 ≤ B →
      ∀ (x : 𝓞 K), (∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ M' * B) →
      ∀ i : Fin (Module.finrank ℚ K), |((basisOK K).repr x i : ℝ)| ≤ C_A * B := by
  let d := Module.finrank ℚ K
  let b := basisOK K
  let σ_of : Fin d ≃ (K →+* ℂ) :=
    (Fintype.equivFinOfCardEq (card_embeddings_eq_finrank K)).symm
  let T : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun c k => ∑ j : Fin d, c j * (σ_of j) ((b k : 𝓞 K) : K)
      map_add' := fun c₁ c₂ => by
        funext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hbasis : ∀ k : Fin d, ∑ j : Fin d, c j * (σ_of j) ((b k : 𝓞 K) : K) = 0 :=
      fun k => congrFun hc k
    have hOK : ∀ x : 𝓞 K, ∑ j : Fin d, c j * (σ_of j) (x : K) = 0 := by
      intro x
      have hx : (x : K) = ∑ k : Fin d, ((b.repr x k : ℤ) : K) * ((b k : 𝓞 K) : K) := by
        have h1 : x = ∑ k : Fin d, (b.repr x k) • b k := (b.sum_repr x).symm
        conv_lhs => rw [h1]
        change algebraMap (𝓞 K) K (∑ k : Fin d, (b.repr x k) • b k) = _
        simp only [map_sum, map_zsmul, zsmul_eq_mul]
        rfl
      rw [hx]
      calc ∑ j : Fin d, c j * (σ_of j) (∑ k : Fin d, ((b.repr x k : ℤ) : K) * ((b k : 𝓞 K) : K))
          = ∑ j : Fin d, ∑ k : Fin d, ((b.repr x k : ℤ) : ℂ) * (c j * (σ_of j) ((b k : 𝓞 K) : K)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul, map_intCast]
              ring
        _ = ∑ k : Fin d, ((b.repr x k : ℤ) : ℂ) * ∑ j : Fin d, c j * (σ_of j) ((b k : 𝓞 K) : K) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
        _ = 0 := by
              refine Finset.sum_eq_zero fun k _ => ?_
              rw [hbasis k, mul_zero]
    have hK : ∀ y : K, ∑ j : Fin d, c j * (σ_of j) y = 0 := by
      intro y
      rcases IsLocalization.mk'_surjective (𝓞 K)⁰ y with ⟨⟨a, d₀⟩, hy⟩
      have hd₀0 : (d₀ : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d₀.2
      have hspan_ne : Ideal.span {(d₀ : 𝓞 K)} ≠ ⊥ := by
        intro hbot
        have hmem : (d₀ : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
        rw [Submodule.mem_bot] at hmem
        exact hd₀0 hmem
      obtain ⟨hm1, hmmem⟩ := ideal_absNorm_pos_and_mem (Ideal.span {(d₀ : 𝓞 K)}) hspan_ne
      set m : ℕ := Ideal.absNorm (Ideal.span {(d₀ : 𝓞 K)})
      rcases Ideal.mem_span_singleton.mp hmmem with ⟨t, ht⟩
      have hmy : (m : K) * y = ((t * a : 𝓞 K) : K) := by
        have hspec : algebraMap (𝓞 K) K d₀ * y = algebraMap (𝓞 K) K a := by
          rw [← hy]
          exact IsLocalization.mk'_spec' K a d₀
        have hm_eq : (m : K) = algebraMap (𝓞 K) K t * algebraMap (𝓞 K) K d₀ := by
          have := congrArg (algebraMap (𝓞 K) K) ht
          simpa [map_mul, mul_comm] using this
        calc (m : K) * y = algebraMap (𝓞 K) K t * (algebraMap (𝓞 K) K d₀ * y) := by
              rw [hm_eq, mul_assoc]
          _ = algebraMap (𝓞 K) K t * algebraMap (𝓞 K) K a := by rw [hspec]
          _ = ((t * a : 𝓞 K) : K) := by rw [← map_mul]
      have hmul0 : (m : ℂ) * ∑ j : Fin d, c j * (σ_of j) y = 0 := by
        rw [Finset.mul_sum]
        have hrew : ∑ j : Fin d, (m : ℂ) * (c j * (σ_of j) y) =
            ∑ j : Fin d, c j * (σ_of j) ((t * a : 𝓞 K) : K) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hmy, map_mul, map_natCast]
          ring
        rw [hrew]
        exact hOK (t * a)
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      exact (mul_eq_zero.mp hmul0).resolve_left hmC
    have hinj_alg : Function.Injective (fun j : Fin d => (σ_of j).toRatAlgHom) := by
      intro j₁ j₂ h
      apply σ_of.injective
      ext y
      exact congrArg (fun f : K →ₐ[ℚ] ℂ => f y) h
    have hli : LinearIndependent ℂ (fun j : Fin d => (σ_of j).toRatAlgHom.toLinearMap) :=
      (linearIndependent_algHom_toLinearMap ℚ K ℂ).comp (fun j => (σ_of j).toRatAlgHom) hinj_alg
    have hlin0 : ∑ j : Fin d, c j • (σ_of j).toRatAlgHom.toLinearMap = 0 := by
      ext y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      exact hK y
    funext j
    exact Fintype.linearIndependent_iff.mp hli c hlin0 j
  let eT : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofInjectiveEndo T hT_inj
  let v : Fin d → Fin d → ℂ := fun i => eT.symm (Pi.single i (1 : ℂ))
  have hv_ortho : ∀ i k : Fin d, ∑ j : Fin d, v i j * (σ_of j) ((b k : 𝓞 K) : K) =
      if k = i then 1 else 0 := by
    intro i k
    have h1 : T (v i) = Pi.single i (1 : ℂ) := eT.apply_symm_apply (Pi.single i 1)
    have h2 := congrFun h1 k
    simpa [T, Pi.single_apply] using h2
  let C_A : ℝ := max 1 ((∑ i : Fin d, ∑ j : Fin d, ‖v i j‖) * M')
  refine ⟨C_A, le_max_left _ _, ?_⟩
  intro B hB x hσ i
  have hrep : ((b.repr x i : ℤ) : ℂ) = ∑ j : Fin d, v i j * (σ_of j) (x : K) := by
    have hx : (x : K) = ∑ k : Fin d, ((b.repr x k : ℤ) : K) * ((b k : 𝓞 K) : K) := by
      have h1 : x = ∑ k : Fin d, (b.repr x k) • b k := (b.sum_repr x).symm
      conv_lhs => rw [h1]
      change algebraMap (𝓞 K) K (∑ k : Fin d, (b.repr x k) • b k) = _
      simp only [map_sum, map_zsmul, zsmul_eq_mul]
      rfl
    rw [hx]
    calc ((b.repr x i : ℤ) : ℂ)
        = ∑ k : Fin d, ((b.repr x k : ℤ) : ℂ) * (if k = i then (1 : ℂ) else 0) := by
            simp
      _ = ∑ k : Fin d, ((b.repr x k : ℤ) : ℂ) * ∑ j : Fin d, v i j * (σ_of j) ((b k : 𝓞 K) : K) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hv_ortho i k]
      _ = ∑ j : Fin d, ∑ k : Fin d, ((b.repr x k : ℤ) : ℂ) * (v i j * (σ_of j) ((b k : 𝓞 K) : K)) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ j : Fin d, v i j * (σ_of j) (∑ k : Fin d, ((b.repr x k : ℤ) : K) * ((b k : 𝓞 K) : K)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_mul, map_intCast]
            ring
  have hnorm_eq : |((b.repr x i : ℤ) : ℝ)| = ‖((b.repr x i : ℤ) : ℂ)‖ := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  change |((b.repr x i : ℤ) : ℝ)| ≤ C_A * B
  rw [hnorm_eq, hrep]
  have hsum_i : ∑ j : Fin d, ‖v i j‖ ≤ ∑ i' : Fin d, ∑ j : Fin d, ‖v i' j‖ :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  calc ‖∑ j : Fin d, v i j * (σ_of j) (x : K)‖
      ≤ ∑ j : Fin d, ‖v i j * (σ_of j) (x : K)‖ := norm_sum_le _ _
    _ = ∑ j : Fin d, ‖v i j‖ * ‖(σ_of j) (x : K)‖ := by simp only [norm_mul]
    _ ≤ ∑ j : Fin d, ‖v i j‖ * (M' * B) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hσ (σ_of j)) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖v i j‖) * (M' * B) := (Finset.sum_mul ..).symm
    _ ≤ (∑ i' : Fin d, ∑ j : Fin d, ‖v i' j‖) * (M' * B) :=
          mul_le_mul_of_nonneg_right hsum_i (mul_nonneg (by linarith) (by linarith))
    _ = ((∑ i' : Fin d, ∑ j : Fin d, ‖v i' j‖) * M') * B := by ring
    _ ≤ C_A * B := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-! ### Section 3: Basic Properties of `denomQ`, `heightH`, `coreIntSet`, `boxElemOK` -/

private lemma boxElemOK_injective (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    Function.Injective (fun v => ((boxElemOK K v : K) : ℂ)) := by
  intro v w h
  apply (basisOK K).equivFun.symm.injective
  exact Subtype.ext (Subtype.ext h)

private lemma boxElemOK_injective_OK (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    Function.Injective (boxElemOK K) :=
  (basisOK K).equivFun.symm.injective

private lemma denomIdealOf_ne_bot (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω z : ℂ) : denomIdealOf K ω z ≠ ⊥ := by
  let F := realSubfield K
  rcases IsLocalization.mk'_surjective (𝓞 F)⁰ (phiCoords K ω z).1 with ⟨⟨a₁, b₁⟩, h₁⟩
  rcases IsLocalization.mk'_surjective (𝓞 F)⁰ (phiCoords K ω z).2 with ⟨⟨a₂, b₂⟩, h₂⟩
  have hb₁ : (b₁ : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero b₁.2
  have hb₂ : (b₂ : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero b₂.2
  have hmul₁ : algebraMap (𝓞 F) F b₁ * (phiCoords K ω z).1 = algebraMap (𝓞 F) F a₁ := by
    rw [← h₁]
    exact IsLocalization.mk'_spec' F a₁ b₁
  have hmul₂ : algebraMap (𝓞 F) F b₂ * (phiCoords K ω z).2 = algebraMap (𝓞 F) F a₂ := by
    rw [← h₂]
    exact IsLocalization.mk'_spec' F a₂ b₂
  let b : 𝓞 F := (b₁ : 𝓞 F) * (b₂ : 𝓞 F)
  have hb0 : b ≠ 0 := mul_ne_zero hb₁ hb₂
  have hbmem : b ∈ denomIdealOf K ω z := by
    constructor
    · have h1C : ((b : F) : ℂ) * ((phiCoords K ω z).1 : ℂ) =
          (((b₂ * a₁ : 𝓞 F) : F) : ℂ) := by
        have hF : (b : F) * (phiCoords K ω z).1 = ((b₂ * a₁ : 𝓞 F) : F) := by
          change (algebraMap (𝓞 F) F b₁ * algebraMap (𝓞 F) F b₂) * (phiCoords K ω z).1 =
            algebraMap (𝓞 F) F b₂ * algebraMap (𝓞 F) F a₁
          calc (algebraMap (𝓞 F) F b₁ * algebraMap (𝓞 F) F b₂) * (phiCoords K ω z).1
              = algebraMap (𝓞 F) F b₂ * (algebraMap (𝓞 F) F b₁ * (phiCoords K ω z).1) := by ring
            _ = algebraMap (𝓞 F) F b₂ * algebraMap (𝓞 F) F a₁ := by rw [hmul₁]
        exact_mod_cast congrArg (fun u : F => (u : ℂ)) hF
      rw [h1C]
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := ℂ)).2 (b₂ * a₁).2
    · have h2C : ((b : F) : ℂ) * ((phiCoords K ω z).2 : ℂ) =
          (((b₁ * a₂ : 𝓞 F) : F) : ℂ) := by
        have hF : (b : F) * (phiCoords K ω z).2 = ((b₁ * a₂ : 𝓞 F) : F) := by
          change (algebraMap (𝓞 F) F b₁ * algebraMap (𝓞 F) F b₂) * (phiCoords K ω z).2 =
            algebraMap (𝓞 F) F b₁ * algebraMap (𝓞 F) F a₂
          calc (algebraMap (𝓞 F) F b₁ * algebraMap (𝓞 F) F b₂) * (phiCoords K ω z).2
              = algebraMap (𝓞 F) F b₁ * (algebraMap (𝓞 F) F b₂ * (phiCoords K ω z).2) := by ring
            _ = algebraMap (𝓞 F) F b₁ * algebraMap (𝓞 F) F a₂ := by rw [hmul₂]
        exact_mod_cast congrArg (fun u : F => (u : ℂ)) hF
      rw [h2C]
      exact (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := ℂ)).2 (b₁ * a₂).2
  intro hbot
  rw [hbot, Submodule.mem_bot] at hbmem
  exact hb0 hbmem

private lemma denomQ_pos_and_mem (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω z : ℂ) :
    1 ≤ denomQ K ω z ∧ ((denomQ K ω z : ℕ) : 𝓞 (realSubfield K)) ∈ denomIdealOf K ω z :=
  ideal_absNorm_pos_and_mem (denomIdealOf K ω z) (denomIdealOf_ne_bot K ω z)

private lemma ordP_eq_zero_of_not_mem_bad (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (Q₀ : ℕ) (z : ℂ) (hzK : z ∈ K) (hQ₀z : denomQ K ω z = Q₀)
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) (hQ₀p : (Q₀ : 𝓞 (realSubfield K)) ∉ p.asIdeal)
    (b : Bool) (x : 𝓞 K)
    (hbad : (x - Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p b) z)) ∉
      (splitPrimeSide K hconj p b).asIdeal) :
    ordP (splitPrimeSide K hconj p b) ((x : K) - ⟨z, hzK⟩) = 0 := by
  let F := realSubfield K
  let P := splitPrimeSide K hconj p b
  have hQ₀mem_denom : (Q₀ : 𝓞 F) ∈ denomIdealOf K ω z := hQ₀z ▸ (denomQ_pos_and_mem K ω z).2
  have hQ₀zK : (Q₀ : ℂ) * z ∈ K := K.mul_mem (K.natCast_mem Q₀) hzK
  have hQ₀z_intC : IsIntegral ℤ ((Q₀ : ℂ) * z) := by
    have hphi := phiCoords_coe K hconj ω hωK hωim hzK
    have hdecomp : (Q₀ : ℂ) * z =
        (((Q₀ : 𝓞 F) : F) : ℂ) * ((phiCoords K ω z).1 : ℂ) +
        ((((Q₀ : 𝓞 F) : F) : ℂ) * ((phiCoords K ω z).2 : ℂ)) * ω := by
      have h1 : (((Q₀ : 𝓞 F) : F) : ℂ) = (Q₀ : ℂ) := by simp
      rw [h1, hphi.1, hphi.2]
      have hd := coord_decomp ω hωim z
      linear_combination (Q₀ : ℂ) * hd
    rw [hdecomp]
    exact hQ₀mem_denom.1.add (hQ₀mem_denom.2.mul hωint)
  have hQ₀z_intK : IsIntegral ℤ (⟨(Q₀ : ℂ) * z, hQ₀zK⟩ : K) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).1 hQ₀z_intC
  have hq0_eq : algebraMap (𝓞 K) K (q0MulOK K Q₀ z) = (Q₀ : K) * ⟨z, hzK⟩ := by
    have hex : ∃ hK : (Q₀ : ℂ) * z ∈ K, IsIntegral ℤ (⟨(Q₀ : ℂ) * z, hK⟩ : K) :=
      ⟨hQ₀zK, hQ₀z_intK⟩
    have hq : q0MulOK K Q₀ z = ⟨⟨(Q₀ : ℂ) * z, hex.1⟩, hex.2⟩ := dif_pos hex
    rw [hq]
    apply Subtype.ext
    change (Q₀ : ℂ) * z = (((Q₀ : K) * ⟨z, hzK⟩ : K) : ℂ)
    simp
  have hQ₀P : (Q₀ : 𝓞 K) ∉ P.asIdeal := by
    intro hmem
    have hmap : algebraMap (𝓞 F) (𝓞 K) (Q₀ : 𝓞 F) = (Q₀ : 𝓞 K) := map_natCast _ Q₀
    rw [← hmap] at hmem
    exact hQ₀p ((splitPrimeSide_liesOver K hconj p b (Q₀ : 𝓞 F)).mp hmem)
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  letI : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let mk : 𝓞 K →+* 𝓞 K ⧸ P.asIdeal := Ideal.Quotient.mk P.asIdeal
  have hmkQ₀ : mk (Q₀ : 𝓞 K) ≠ 0 := by
    intro h0
    exact hQ₀P (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hQ₀_inv : mk (Q₀ : 𝓞 K) * Ring.inverse (mk (Q₀ : 𝓞 K)) = 1 := by
    rcases isUnit_iff_ne_zero.mpr hmkQ₀ with ⟨u, hu⟩
    rw [← hu, Ring.inverse_unit]
    exact Units.mul_inv u
  have ha_notmem : (Q₀ : 𝓞 K) * x - q0MulOK K Q₀ z ∉ P.asIdeal := by
    intro hmem
    have heq_mul : mk (Q₀ : 𝓞 K) * mk x = mk (q0MulOK K Q₀ z) := by
      have h0 : mk ((Q₀ : 𝓞 K) * x - q0MulOK K Q₀ z) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      rw [map_sub, map_mul, sub_eq_zero] at h0
      exact h0
    let r : 𝓞 K := Quotient.out (resModP K Q₀ P z)
    have hmkr : mk r = resModP K Q₀ P z := Quotient.out_eq _
    have hmul_r : mk (Q₀ : 𝓞 K) * mk r = mk (q0MulOK K Q₀ z) := by
      rw [hmkr]
      dsimp [resModP, mk]
      rw [← mul_assoc, hQ₀_inv, one_mul]
    have hmkx : mk x = mk r := mul_left_cancel₀ hmkQ₀ (heq_mul.trans hmul_r.symm)
    exact hbad (Ideal.Quotient.eq.mp hmkx)
  have hval_one : ∀ u : 𝓞 K, u ∉ P.asIdeal → P.valuation K (algebraMap (𝓞 K) K u) = 1 := by
    intro u hu
    rw [P.valuation_of_algebraMap]
    have hle : P.intValuation u ≤ 1 := P.intValuation_le_one u
    have hnotlt : ¬ P.intValuation u < 1 := by
      rw [P.intValuation_lt_one_iff_mem]
      exact hu
    exact le_antisymm hle (not_lt.mp hnotlt)
  have hvalQ₀ : P.valuation K (algebraMap (𝓞 K) K (Q₀ : 𝓞 K)) = 1 := hval_one (Q₀ : 𝓞 K) hQ₀P
  have hvala : P.valuation K (algebraMap (𝓞 K) K ((Q₀ : 𝓞 K) * x - q0MulOK K Q₀ z)) = 1 :=
    hval_one _ ha_notmem
  have hprod_eq : algebraMap (𝓞 K) K ((Q₀ : 𝓞 K) * x - q0MulOK K Q₀ z) =
      algebraMap (𝓞 K) K (Q₀ : 𝓞 K) * ((x : K) - ⟨z, hzK⟩) := by
    rw [map_sub, map_mul, hq0_eq, map_natCast]
    change (Q₀ : K) * (x : K) - (Q₀ : K) * ⟨z, hzK⟩ = (Q₀ : K) * ((x : K) - ⟨z, hzK⟩)
    ring
  have hval_diff : P.valuation K ((x : K) - ⟨z, hzK⟩) = 1 := by
    have h1 := hvala
    rw [hprod_eq, map_mul, hvalQ₀, one_mul] at h1
    exact h1
  unfold ordP
  split_ifs with hx
  · rfl
  · have hunz : WithZero.unzero ((Valuation.ne_zero_iff (P.valuation K)).mpr hx) = 1 := by
      apply WithZero.coe_inj.mp
      rw [WithZero.coe_unzero, hval_diff]
      rfl
    rw [hunz]
    simp

private lemma heightH_ge_one (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (n : ℕ) (z : ℂ) :
    1 ≤ heightH K ω n z := by
  unfold heightH
  exact real_one_le_prod Finset.univ _ fun w _ => one_le_pow₀ (le_max_left 1 _)

private lemma placeNorm_le_B_mul_heightH (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (w : InfinitePlace (realSubfield K)) :
    placeNorm w (phiCoords K ω z) ≤
      (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) * heightH K ω n z := by
  set B : ℝ := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
  have hB : 0 < B := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have h1 : max 1 (placeNorm w (phiCoords K ω z) / B) ^ w.mult ≤ heightH K ω n z := by
    unfold heightH
    exact real_single_le_prod Finset.univ
      (fun u => max 1 (placeNorm u (phiCoords K ω z) / B) ^ u.mult)
      (fun u _ => one_le_pow₀ (le_max_left 1 _)) (Finset.mem_univ w)
  have hm : w.mult ≠ 0 := by
    have := infinitePlace_mult_pos w
    omega
  have h2 : max 1 (placeNorm w (phiCoords K ω z) / B) ≤
      max 1 (placeNorm w (phiCoords K ω z) / B) ^ w.mult :=
    le_self_pow₀ (le_max_left 1 _) hm
  have h3 : placeNorm w (phiCoords K ω z) / B ≤ heightH K ω n z :=
    (le_max_right 1 _).trans (h2.trans h1)
  have h4 := (div_le_iff₀ hB).mp h3
  linarith

private lemma coreIntSet_mono (K : IntermediateField ℚ ℂ) (ω : ℂ) {M M' : ℝ} (hMM' : M ≤ M')
    (P : Finset ℂ) :
    coreIntSet K ω M P ⊆ coreIntSet K ω M' P := by
  intro z ⟨hzP, ⟨hzK, hzint, hσ⟩, hcoords⟩
  refine ⟨hzP, ⟨hzK, hzint, fun σ => (hσ σ).trans ?_⟩, hcoords⟩
  have hpow : 0 ≤ (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_right hMM' hpow

/-! ### Section 4: Mertens Estimates for Split Primes on `T` -/

private lemma two_pow_succ_le_three_pow_two_pow (k : ℕ) :
    (2 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) this
    calc (2 : ℝ) ^ (k + 1 + 1)
        = 2 * (2 : ℝ) ^ (k + 1) := by ring
      _ ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by nlinarith
      _ = ((2 : ℝ) ^ (k + 1)) ^ 2 := by ring
      _ ≤ ((3 : ℝ) ^ (2 ^ k)) ^ 2 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 1)]
      _ = (3 : ℝ) ^ (2 ^ k * 2) := by rw [← pow_mul]
      _ = (3 : ℝ) ^ (2 ^ (k + 1)) := by ring_nf

private lemma geom_half_sum_le_one (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ (k + 1)) ≤ 1 := by
  suffices h : ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ (k + 1)) = 1 - (1 / 2 : ℝ) ^ K by
    rw [h]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := pow_nonneg (by norm_num) K
    linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma log_two_mul_ge_exp_one {n : ℕ} (hn : 14 ≤ n) :
    Real.exp 1 ≤ Real.log (2 * (n : ℝ)) := by
  have hneg : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have hmul : (5 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 6 : ℝ)).le
    have h2 : Real.exp (-1 / 6 : ℝ) * Real.exp (1 / 6 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    linarith
  have h16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by linarith
  have he1_le : Real.exp 1 ≤ (6 / 5 : ℝ) ^ 6 := by
    have hpow : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h16 6
  have he1 : Real.exp 1 < 3 := lt_of_le_of_lt he1_le (by norm_num)
  have h1 : Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr he1.le
  have h2 : Real.exp 3 ≤ 27 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le he1.le 3
      _ = 27 := by norm_num
  have h3 : (27 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h4 : Real.exp (Real.exp 1) ≤ 2 * (n : ℝ) := by linarith
  have h5 := Real.log_le_log (Real.exp_pos _) h4
  rwa [Real.log_exp] at h5

private lemma exp_le_log_rpow {n : ℕ} (hn : 14 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    Real.exp A ≤ (Real.log (2 * (n : ℝ))) ^ A := by
  have hL : Real.exp 1 ≤ Real.log (2 * (n : ℝ)) := log_two_mul_ge_exp_one hn
  have hLpos : 0 < Real.log (2 * (n : ℝ)) := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hlogL : 1 ≤ Real.log (Real.log (2 * (n : ℝ))) := by
    have := Real.log_le_log (Real.exp_pos 1) hL
    rwa [Real.log_exp] at this
  rw [Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.mpr
  nlinarith

private lemma mertens_split_constants
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    ∃ (C_m C_M : ℝ), 1 ≤ C_m ∧ 1 ≤ C_M ∧
      ∀ (δ η X : ℝ) (n : ℕ), 0 < δ → 0 < η → η ≤ 1 → 14 ≤ n → 1 ≤ X →
        4 ≤ X ^ δ → X ^ δ ≤ (n : ℝ) ^ η →
      ∀ (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K)))),
        (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
          X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) ∧
          (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η) →
        -- (1) Y < q ≤ Y^2 block sum
        (∀ Y : ℝ, X ^ δ ≤ Y →
          ∑ p ∈ T.filter (fun p =>
            Y < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ C_M) ∧
        -- (2) dyadic-log block sum
        (∀ j : ℕ,
          ∑ p ∈ T.filter (fun p =>
            (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log n) < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
            Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log n)),
            (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ C_M) ∧
        -- (3) product of (1 + 2/q)
        (∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤
          (Real.log (2 * (n : ℝ))) ^ C_M) ∧
        -- (4) inverse product of (1 - u_p) for any 0 ≤ u_p ≤ 2/q
        (∀ u : HeightOneSpectrum (𝓞 (realSubfield K)) → ℝ,
          (∀ p ∈ T, 0 ≤ u p ∧ u p ≤ (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) →
          (∏ p ∈ T, (1 - u p))⁻¹ ≤ (Real.log (2 * (n : ℝ))) ^ C_M) ∧
        -- (5) lower bound on Ω = ∏ (1 - 1/q)
        (Real.sqrt δ * Real.exp (-(2 * C_m + 2 * C_M)) *
            Real.sqrt (Real.log X / Real.log (2 * (n : ℝ))) ≤
          ∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹)) := by
  let F := realSubfield K
  have hdeg : Module.finrank F K = 2 := finrank_realSubfield_K K hconj ω hωK hωim
  obtain ⟨C_mert, hMert⟩ := mertens_split_primes_quad F K hdeg
  let C_m : ℝ := max 1 C_mert
  let C_M : ℝ := 4 * C_m + 3
  have hCm1 : 1 ≤ C_m := le_max_left 1 C_mert
  have hCM1 : 1 ≤ C_M := by dsimp [C_M]; linarith
  have hMert' : ∀ y : ℝ, 3 ≤ y →
      |∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
          (Ideal.absNorm p.asIdeal : ℝ)⁻¹ - (1 / 2 : ℝ) * Real.log (Real.log y)| ≤ C_m :=
    fun y hy => (hMert y hy).trans (le_max_right 1 C_mert)
  refine ⟨C_m, C_M, hCm1, hCM1, ?_⟩
  intro δ η X n hδ hη hη1 hn hX1 hXδ hXδn T hT
  have hXpos : 0 < X := by linarith
  let S : ℝ → ℝ := fun y =>
    ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K), (Ideal.absNorm p.asIdeal : ℝ)⁻¹
  have hinterval : ∀ (A : Finset (HeightOneSpectrum (𝓞 F))) (Y₁ Y₂ : ℝ),
      3 ≤ Y₁ → Y₁ ≤ Y₂ →
      (∀ p ∈ A, IsSplitPrime F K p ∧ Y₁ < (Ideal.absNorm p.asIdeal : ℝ) ∧
        (Ideal.absNorm p.asIdeal : ℝ) ≤ Y₂) →
      ∑ p ∈ A, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ S Y₂ - S Y₁ := by
    intro A Y₁ Y₂ _hY₁ hY₁₂ hA
    let B₁ := (TauCeti.primesLE F Y₁).filter (IsSplitPrime F K)
    let B₂ := (TauCeti.primesLE F Y₂).filter (IsSplitPrime F K)
    have hdisj : Disjoint A B₁ := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      have h1 := (hA p hpA).2.1
      have h2 := (mem_primesLE_iff F Y₁ p).mp (Finset.mem_filter.mp hpB).1
      linarith
    have hsub : A ∪ B₁ ⊆ B₂ := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpA | hpB
      · exact Finset.mem_filter.mpr ⟨(mem_primesLE_iff F Y₂ p).mpr (hA p hpA).2.2, (hA p hpA).1⟩
      · have hb := Finset.mem_filter.mp hpB
        exact Finset.mem_filter.mpr
          ⟨(mem_primesLE_iff F Y₂ p).mpr (((mem_primesLE_iff F Y₁ p).mp hb.1).trans hY₁₂), hb.2⟩
    have hle : ∑ p ∈ A ∪ B₁, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ S Y₂ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    rw [Finset.sum_union hdisj] at hle
    linarith
  have hblock_general : ∀ (A : Finset (HeightOneSpectrum (𝓞 F))) (Y : ℝ), 3 ≤ Y →
      (∀ p ∈ A, IsSplitPrime F K p ∧ Y < (Ideal.absNorm p.asIdeal : ℝ) ∧
        (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2) →
      ∑ p ∈ A, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ (1 / 2 : ℝ) + 2 * C_m := by
    intro A Y hY hA
    have hY2 : Y ≤ Y ^ 2 := by nlinarith
    have hY2_3 : 3 ≤ Y ^ 2 := by nlinarith
    have h1 := hinterval A Y (Y ^ 2) hY hY2 hA
    have hm1 := abs_le.mp (hMert' Y hY)
    have hm2 := abs_le.mp (hMert' (Y ^ 2) hY2_3)
    have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
    have hlogY2 : Real.log (Y ^ 2) = 2 * Real.log Y := by rw [Real.log_pow]; ring
    have hloglog : Real.log (Real.log (Y ^ 2)) - Real.log (Real.log Y) = Real.log 2 := by
      rw [hlogY2, Real.log_mul (by norm_num) (ne_of_gt hlogY)]
      ring
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hT_sub_n : T ⊆ (TauCeti.primesLE F ((n : ℝ) ^ η)).filter (IsSplitPrime F K) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(mem_primesLE_iff F ((n : ℝ) ^ η) p).mpr (hT p hp).2.2, (hT p hp).1⟩
  have h3_nη : 3 ≤ (n : ℝ) ^ η := by linarith
  have h2n_ge : (n : ℝ) ^ η ≤ 2 * (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc (n : ℝ) ^ η ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hη1
      _ = (n : ℝ) := Real.rpow_one _
      _ ≤ 2 * (n : ℝ) := by linarith
  have hlog_nη_pos : 0 < Real.log ((n : ℝ) ^ η) := Real.log_pos (by linarith)
  have hlog_nη_le : Real.log ((n : ℝ) ^ η) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by linarith) h2n_ge
  have hlog_2n_pos : 0 < Real.log (2 * (n : ℝ)) := lt_of_lt_of_le hlog_nη_pos hlog_nη_le
  have hsumT_le : ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
      (1 / 2 : ℝ) * Real.log (Real.log (2 * (n : ℝ))) + C_m := by
    have h1 : ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ S ((n : ℝ) ^ η) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub_n fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    have h2 := (abs_le.mp (hMert' ((n : ℝ) ^ η) h3_nη)).2
    have h3 : Real.log (Real.log ((n : ℝ) ^ η)) ≤ Real.log (Real.log (2 * (n : ℝ))) :=
      Real.log_le_log hlog_nη_pos hlog_nη_le
    linarith
  -- Part (1)
  have hpart1 : ∀ Y : ℝ, X ^ δ ≤ Y →
      ∑ p ∈ T.filter (fun p =>
        Y < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2),
        (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ C_M := by
    intro Y hY
    have hY3 : 3 ≤ Y := by linarith
    let A := T.filter (fun p =>
      Y < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2)
    have h := hblock_general A Y hY3 fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      exact ⟨(hT p hp'.1).1, hp'.2.1, hp'.2.2⟩
    dsimp [C_M]; linarith
  -- Part (2)
  have hpart2 : ∀ j : ℕ,
      ∑ p ∈ T.filter (fun p =>
        (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log n) < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
        Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log n)),
        (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ C_M := by
    intro j
    set a : ℝ := (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log n)
    set b : ℝ := (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log n)
    have hb_eq : b = 2 * a := by
      dsimp [a, b]
      rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    let A := T.filter (fun p => a < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
      Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ b)
    have hrewrite : ∑ p ∈ A, (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) =
        2 * ∑ p ∈ A, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hrewrite]
    by_cases hb3 : b < Real.log 3
    · have hAempty : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hq4 : 4 < (Ideal.absNorm p.asIdeal : ℝ) := lt_of_le_of_lt hXδ (hT p hp'.1).2.1
        have hlog3 : Real.log 3 < Real.log (Ideal.absNorm p.asIdeal : ℝ) :=
          Real.log_lt_log (by norm_num) (by linarith)
        linarith [hp'.2.2]
      rw [hAempty]; simp; linarith
    · push_neg at hb3
      by_cases ha3 : a < Real.log 3
      · have hb9 : b < Real.log 9 := by
          have : Real.log 9 = 2 * Real.log 3 := by
            have : (9 : ℝ) = 3 ^ 2 := by norm_num
            rw [this, Real.log_pow]; ring
          linarith
        have hAsub : A ⊆ (TauCeti.primesLE F 9).filter (IsSplitPrime F K) := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hq9 : (Ideal.absNorm p.asIdeal : ℝ) ≤ 9 := by
            by_contra hgt
            push_neg at hgt
            have := Real.log_lt_log (by norm_num : (0 : ℝ) < 9) hgt
            linarith [hp'.2.2]
          exact Finset.mem_filter.mpr ⟨(mem_primesLE_iff F 9 p).mpr hq9, (hT p hp'.1).1⟩
        have hsumA : ∑ p ∈ A, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ S 9 :=
          Finset.sum_le_sum_of_subset_of_nonneg hAsub fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
        have hm9 := (abs_le.mp (hMert' 9 (by norm_num))).2
        have hlog9_le : Real.log 9 ≤ 4 := by
          have h9 : Real.log 9 = 2 * Real.log 3 := by
            have : (9 : ℝ) = 3 ^ 2 := by norm_num
            rw [this, Real.log_pow]; ring
          have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
          linarith
        have hloglog9 : Real.log (Real.log 9) ≤ 3 := by
          have hlog9_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
          linarith [Real.log_le_sub_one_of_pos hlog9_pos]
        dsimp [C_M]; linarith
      · push_neg at ha3
        let Y : ℝ := Real.exp a
        have hY3 : 3 ≤ Y := by
          have := Real.exp_le_exp.mpr ha3
          rwa [Real.exp_log (by norm_num)] at this
        have hY2 : Y ^ 2 = Real.exp b := by
          dsimp [Y]
          rw [sq, ← Real.exp_add, hb_eq]
          ring_nf
        have hAcond : ∀ p ∈ A, IsSplitPrime F K p ∧ Y < (Ideal.absNorm p.asIdeal : ℝ) ∧
            (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2 := by
          intro p hp
          have hp' := Finset.mem_filter.mp hp
          have hqpos : 0 < (Ideal.absNorm p.asIdeal : ℝ) := by
            linarith [(hT p hp'.1).2.1]
          refine ⟨(hT p hp'.1).1, ?_, ?_⟩
          · have := Real.exp_lt_exp.mpr hp'.2.1
            rwa [Real.exp_log hqpos] at this
          · rw [hY2]
            have := Real.exp_le_exp.mpr hp'.2.2
            rwa [Real.exp_log hqpos] at this
        have hblk := hblock_general A Y hY3 hAcond
        dsimp [C_M]; linarith
  -- Part (3)
  have hpart3 : ∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤
      (Real.log (2 * (n : ℝ))) ^ C_M := by
    have h1 : ∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤
        ∏ p ∈ T, Real.exp ((2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) :=
      real_prod_le_prod T _ _
        (fun p _ => add_nonneg zero_le_one (div_nonneg (by norm_num) (Nat.cast_nonneg _)))
        fun p _ => by linarith [Real.add_one_le_exp ((2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ))]
    rw [← Real.exp_sum] at h1
    have h2 : ∑ p ∈ T, (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) =
        2 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h2] at h1
    have h3 : 2 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
        Real.log (Real.log (2 * (n : ℝ))) + 2 * C_m := by linarith
    have h4 : Real.exp (2 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) ≤
        Real.log (2 * (n : ℝ)) * Real.exp (2 * C_m) := by
      calc Real.exp (2 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹)
          ≤ Real.exp (Real.log (Real.log (2 * (n : ℝ))) + 2 * C_m) := Real.exp_le_exp.mpr h3
        _ = Real.log (2 * (n : ℝ)) * Real.exp (2 * C_m) := by
            rw [Real.exp_add, Real.exp_log hlog_2n_pos]
    have h5 : Real.exp (2 * C_m) ≤ (Real.log (2 * (n : ℝ))) ^ (2 * C_m) :=
      exp_le_log_rpow hn (by linarith)
    have h6 : Real.log (2 * (n : ℝ)) * (Real.log (2 * (n : ℝ))) ^ (2 * C_m) =
        (Real.log (2 * (n : ℝ))) ^ (1 + 2 * C_m) := by
      rw [Real.rpow_add hlog_2n_pos, Real.rpow_one]
    have hL1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
      have := log_two_mul_ge_exp_one hn
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h7 : (Real.log (2 * (n : ℝ))) ^ (1 + 2 * C_m) ≤ (Real.log (2 * (n : ℝ))) ^ C_M :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [C_M]; linarith)
    calc ∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ))
        ≤ Real.exp (2 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := h1
      _ ≤ Real.log (2 * (n : ℝ)) * Real.exp (2 * C_m) := h4
      _ ≤ Real.log (2 * (n : ℝ)) * (Real.log (2 * (n : ℝ))) ^ (2 * C_m) :=
          mul_le_mul_of_nonneg_left h5 hlog_2n_pos.le
      _ = (Real.log (2 * (n : ℝ))) ^ (1 + 2 * C_m) := h6
      _ ≤ (Real.log (2 * (n : ℝ))) ^ C_M := h7
  -- Part (4)
  have hpart4 : ∀ u : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ p ∈ T, 0 ≤ u p ∧ u p ≤ (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) →
      (∏ p ∈ T, (1 - u p))⁻¹ ≤ (Real.log (2 * (n : ℝ))) ^ C_M := by
    intro u hu
    rw [← Finset.prod_inv_distrib]
    have h1 : ∏ p ∈ T, (1 - u p)⁻¹ ≤
        ∏ p ∈ T, Real.exp ((4 : ℝ) * (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
      refine real_prod_le_prod T _ _ (fun p hp => ?_) fun p hp => ?_
      · have hq4 : 4 < (Ideal.absNorm p.asIdeal : ℝ) := lt_of_le_of_lt hXδ (hT p hp).2.1
        have hu_half : u p < 1 / 2 := by
          have : (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) < 1 / 2 := by
            rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith [(hu p hp).2]
        exact inv_nonneg.mpr (by linarith)
      · have hq4 : 4 < (Ideal.absNorm p.asIdeal : ℝ) := lt_of_le_of_lt hXδ (hT p hp).2.1
        have hu0 := (hu p hp).1
        have hu_le := (hu p hp).2
        have hu_half : u p ≤ 1 / 2 := by
          have : (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          linarith
        have hpos : 0 < 1 - u p := by linarith
        have hinv : (1 - u p)⁻¹ ≤ 1 + 2 * u p := by
          rw [inv_le_iff_one_le_mul₀ hpos]
          nlinarith
        have hexp : 1 + 2 * u p ≤ Real.exp (2 * u p) := by
          linarith [Real.add_one_le_exp (2 * u p)]
        have hmono : Real.exp (2 * u p) ≤ Real.exp (4 * (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
          apply Real.exp_le_exp.mpr
          have : 2 * ((2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) =
              4 * (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by ring
          linarith
        exact hinv.trans (hexp.trans hmono)
    rw [← Real.exp_sum, ← Finset.mul_sum] at h1
    have h3 : 4 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
        2 * Real.log (Real.log (2 * (n : ℝ))) + 4 * C_m := by linarith
    have h4 : Real.exp (4 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) ≤
        (Real.log (2 * (n : ℝ))) ^ (2 : ℝ) * Real.exp (4 * C_m) := by
      calc Real.exp (4 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹)
          ≤ Real.exp (2 * Real.log (Real.log (2 * (n : ℝ))) + 4 * C_m) := Real.exp_le_exp.mpr h3
        _ = Real.exp (Real.log (Real.log (2 * (n : ℝ))) * 2) * Real.exp (4 * C_m) := by
            rw [Real.exp_add]; ring_nf
        _ = (Real.log (2 * (n : ℝ))) ^ (2 : ℝ) * Real.exp (4 * C_m) := by
            rw [← Real.rpow_def_of_pos hlog_2n_pos]
    have h5 : Real.exp (4 * C_m) ≤ (Real.log (2 * (n : ℝ))) ^ (4 * C_m) :=
      exp_le_log_rpow hn (by linarith)
    have hL1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
      have := log_two_mul_ge_exp_one hn
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h6 : (Real.log (2 * (n : ℝ))) ^ (2 : ℝ) * (Real.log (2 * (n : ℝ))) ^ (4 * C_m) =
        (Real.log (2 * (n : ℝ))) ^ (2 + 4 * C_m) := by
      rw [← Real.rpow_add hlog_2n_pos]
    have h7 : (Real.log (2 * (n : ℝ))) ^ (2 + 4 * C_m) ≤ (Real.log (2 * (n : ℝ))) ^ C_M :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [C_M]; linarith)
    calc ∏ p ∈ T, (1 - u p)⁻¹
        ≤ Real.exp (4 * ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := h1
      _ ≤ (Real.log (2 * (n : ℝ))) ^ (2 : ℝ) * Real.exp (4 * C_m) := h4
      _ ≤ (Real.log (2 * (n : ℝ))) ^ (2 : ℝ) * (Real.log (2 * (n : ℝ))) ^ (4 * C_m) :=
          mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hlog_2n_pos.le _)
      _ = (Real.log (2 * (n : ℝ))) ^ (2 + 4 * C_m) := h6
      _ ≤ (Real.log (2 * (n : ℝ))) ^ C_M := h7
  -- Part (5): Ω lower bound
  have hpart5 : Real.sqrt δ * Real.exp (-(2 * C_m + 2 * C_M)) *
      Real.sqrt (Real.log X / Real.log (2 * (n : ℝ))) ≤
      ∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
    let K_max : ℕ := ⌈(n : ℝ) ^ η⌉₊ + 1
    have hcov : T ⊆ (Finset.range K_max).biUnion (fun k =>
        T.filter (fun p => (3 : ℝ) ^ (2 ^ k) < (Ideal.absNorm p.asIdeal : ℝ) ∧
          (Ideal.absNorm p.asIdeal : ℝ) ≤ ((3 : ℝ) ^ (2 ^ k)) ^ 2)) := by
      intro p hp
      have hq3 : (3 : ℝ) ^ (2 ^ 0) < (Ideal.absNorm p.asIdeal : ℝ) := by
        have h30 : (3 : ℝ) ^ (2 ^ 0) = 3 := by norm_num
        rw [h30]
        linarith [(hT p hp).2.1]
      have hqtop : (Ideal.absNorm p.asIdeal : ℝ) ≤ (3 : ℝ) ^ (2 ^ K_max) := by
        have h1 : (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η := (hT p hp).2.2
        have h2 : (n : ℝ) ^ η ≤ (K_max : ℝ) := by
          have := Nat.le_ceil ((n : ℝ) ^ η)
          have hK : (⌈(n : ℝ) ^ η⌉₊ : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast Nat.le_succ _
          linarith
        have h3 : (K_max : ℝ) ≤ (2 : ℝ) ^ (K_max + 1) := by
          have : K_max < 2 ^ K_max := Nat.lt_two_pow_self
          have : K_max ≤ 2 ^ (K_max + 1) := by
            have hpow : 2 ^ K_max ≤ 2 ^ (K_max + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
            omega
          exact_mod_cast this
        exact h1.trans (h2.trans (h3.trans (two_pow_succ_le_three_pow_two_pow K_max)))
      let S_k := (Finset.range K_max).filter (fun k => (3 : ℝ) ^ (2 ^ k) < (Ideal.absNorm p.asIdeal : ℝ))
      have hSne : S_k.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hq3⟩⟩
      let k := S_k.max' hSne
      have hkmem : k ∈ S_k := Finset.max'_mem S_k hSne
      have hkrange : k < K_max := Finset.mem_range.mp (Finset.mem_filter.mp hkmem).1
      have hklt : (3 : ℝ) ^ (2 ^ k) < (Ideal.absNorm p.asIdeal : ℝ) := (Finset.mem_filter.mp hkmem).2
      have hkhi : (Ideal.absNorm p.asIdeal : ℝ) ≤ ((3 : ℝ) ^ (2 ^ k)) ^ 2 := by
        have hsq : ((3 : ℝ) ^ (2 ^ k)) ^ 2 = (3 : ℝ) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul]; ring_nf
        rw [hsq]
        by_cases hlast : k + 1 = K_max
        · rw [hlast]; exact hqtop
        · have hk1lt : k + 1 < K_max := by omega
          by_contra hgt
          push_neg at hgt
          have hmem1 : k + 1 ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1lt, hgt⟩
          have hle := Finset.le_max' S_k (k + 1) hmem1
          omega
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkrange,
        Finset.mem_filter.mpr ⟨hp, hklt, hkhi⟩⟩
    have hsum_sq : ∑ p ∈ T, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ ≤ C_M := by
      have h1 : ∑ p ∈ T, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ ≤
          ∑ k ∈ Finset.range K_max,
            ∑ p ∈ T.filter (fun p => (3 : ℝ) ^ (2 ^ k) < (Ideal.absNorm p.asIdeal : ℝ) ∧
              (Ideal.absNorm p.asIdeal : ℝ) ≤ ((3 : ℝ) ^ (2 ^ k)) ^ 2),
              ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := by
        calc ∑ p ∈ T, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹
            ≤ ∑ p ∈ (Finset.range K_max).biUnion (fun k =>
                T.filter (fun p => (3 : ℝ) ^ (2 ^ k) < (Ideal.absNorm p.asIdeal : ℝ) ∧
                  (Ideal.absNorm p.asIdeal : ℝ) ≤ ((3 : ℝ) ^ (2 ^ k)) ^ 2)),
                ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => inv_nonneg.mpr (sq_nonneg _)
          _ ≤ _ := real_sum_biUnion_le _ _ _ fun _ => inv_nonneg.mpr (sq_nonneg _)
      have h2 : ∀ k ∈ Finset.range K_max,
          ∑ p ∈ T.filter (fun p => (3 : ℝ) ^ (2 ^ k) < (Ideal.absNorm p.asIdeal : ℝ) ∧
              (Ideal.absNorm p.asIdeal : ℝ) ≤ ((3 : ℝ) ^ (2 ^ k)) ^ 2),
              ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ ≤
            C_M * ((1 / 2 : ℝ) ^ (k + 1)) := by
        intro k _
        let Y : ℝ := (3 : ℝ) ^ (2 ^ k)
        have hY3 : 3 ≤ Y := by
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          calc (3 : ℝ) = (3 : ℝ) ^ 1 := by norm_num
            _ ≤ (3 : ℝ) ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) this
        have hYpos : 0 < Y := by linarith
        let Ak := T.filter (fun p => Y < (Ideal.absNorm p.asIdeal : ℝ) ∧
          (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2)
        have hterm : ∑ p ∈ Ak, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ ≤
            Y⁻¹ * ∑ p ∈ Ak, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hqY : Y < (Ideal.absNorm p.asIdeal : ℝ) := (Finset.mem_filter.mp hp).2.1
          rw [sq, mul_inv]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hYpos hqY.le) (inv_nonneg.mpr (Nat.cast_nonneg _))
        have hblk : ∑ p ∈ Ak, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ C_M := by
          have h := hblock_general Ak Y hY3 fun p hp => by
            have hp' := Finset.mem_filter.mp hp
            exact ⟨(hT p hp'.1).1, hp'.2.1, hp'.2.2⟩
          dsimp [C_M]; linarith
        have hYinv : Y⁻¹ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
          rw [one_div, inv_pow]
          exact inv_anti₀ (pow_pos (by norm_num) _) (two_pow_succ_le_three_pow_two_pow k)
        calc ∑ p ∈ Ak, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹
            ≤ Y⁻¹ * C_M := hterm.trans (mul_le_mul_of_nonneg_left hblk (inv_nonneg.mpr hYpos.le))
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) * C_M := mul_le_mul_of_nonneg_right hYinv (by linarith)
          _ = C_M * ((1 / 2 : ℝ) ^ (k + 1)) := by ring
      calc ∑ p ∈ T, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹
          ≤ ∑ k ∈ Finset.range K_max, C_M * ((1 / 2 : ℝ) ^ (k + 1)) :=
            h1.trans (Finset.sum_le_sum h2)
        _ = C_M * ∑ k ∈ Finset.range K_max, ((1 / 2 : ℝ) ^ (k + 1)) := (Finset.mul_sum ..).symm
        _ ≤ C_M * 1 := mul_le_mul_of_nonneg_left (geom_half_sum_le_one K_max) (by linarith)
        _ = C_M := mul_one _
    have hΩpos : 0 < ∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
      refine Finset.prod_pos fun p hp => ?_
      have hq4 : 4 < (Ideal.absNorm p.asIdeal : ℝ) := lt_of_le_of_lt hXδ (hT p hp).2.1
      have : (Ideal.absNorm p.asIdeal : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; linarith
      linarith
    have hinv_le : (∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹))⁻¹ ≤
        Real.exp ((∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) +
          2 * ∑ p ∈ T, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) := by
      rw [← Finset.prod_inv_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Real.exp_sum]
      refine real_prod_le_prod T _ _ (fun p hp => ?_) fun p hp => ?_
      · have hq4 : 4 < (Ideal.absNorm p.asIdeal : ℝ) := lt_of_le_of_lt hXδ (hT p hp).2.1
        have : (Ideal.absNorm p.asIdeal : ℝ)⁻¹ < 1 := by
          rw [inv_lt_one_iff₀]; right; linarith
        exact inv_nonneg.mpr (by linarith)
      · set q : ℝ := (Ideal.absNorm p.asIdeal : ℝ)
        have hq4 : 4 < q := lt_of_le_of_lt hXδ (hT p hp).2.1
        have h1q : 0 < 1 - q⁻¹ := by
          have : q⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
          linarith
        have h1 : (1 - q⁻¹)⁻¹ ≤ 1 + (q⁻¹ + 2 * (q ^ 2)⁻¹) := by
          rw [inv_le_iff_one_le_mul₀ h1q]
          have hqne : q ≠ 0 := by linarith
          have hcalc : (1 - q⁻¹) * (1 + (q⁻¹ + 2 * (q ^ 2)⁻¹)) - 1 = (q - 2) / q ^ 3 := by
            field_simp [hqne]; ring
          have hnn : 0 ≤ (q - 2) / q ^ 3 := div_nonneg (by linarith) (pow_nonneg (by linarith) 3)
          linarith
        exact h1.trans (by linarith [Real.add_one_le_exp (q⁻¹ + 2 * (q ^ 2)⁻¹)])
    have hsumT_diff : ∑ p ∈ T, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) * Real.log (Real.log (2 * (n : ℝ)) / (δ * Real.log X)) + 2 * C_m := by
      have h1 := hinterval T (X ^ δ) ((n : ℝ) ^ η) (by linarith) hXδn hT
      have hm_hi := (abs_le.mp (hMert' ((n : ℝ) ^ η) h3_nη)).2
      have hm_lo := (abs_le.mp (hMert' (X ^ δ) (by linarith))).1
      have hlogXδ_eq : Real.log (X ^ δ) = δ * Real.log X := Real.log_rpow hXpos δ
      have hlogXδ_pos : 0 < δ * Real.log X := by
        rw [← hlogXδ_eq]; exact Real.log_pos (by linarith)
      have hlog_nη_le' : Real.log (Real.log ((n : ℝ) ^ η)) ≤ Real.log (Real.log (2 * (n : ℝ))) :=
        Real.log_le_log hlog_nη_pos hlog_nη_le
      have hdiv : Real.log (Real.log (2 * (n : ℝ))) - Real.log (δ * Real.log X) =
          Real.log (Real.log (2 * (n : ℝ)) / (δ * Real.log X)) :=
        (Real.log_div (ne_of_gt hlog_2n_pos) (ne_of_gt hlogXδ_pos)).symm
      rw [hlogXδ_eq] at hm_lo
      linarith
    have hlogX_pos : 0 < Real.log X := by
      have h1 : 0 < Real.log (X ^ δ) := Real.log_pos (by linarith)
      rw [Real.log_rpow hXpos] at h1
      nlinarith
    have hinv_final : (∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹))⁻¹ ≤
        Real.exp (2 * C_m + 2 * C_M) *
          Real.sqrt (Real.log (2 * (n : ℝ)) / (δ * Real.log X)) := by
      calc (∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹))⁻¹
          ≤ Real.exp ((1 / 2 : ℝ) * Real.log (Real.log (2 * (n : ℝ)) / (δ * Real.log X)) +
              (2 * C_m + 2 * C_M)) :=
            hinv_le.trans (Real.exp_le_exp.mpr (by linarith))
        _ = Real.exp (2 * C_m + 2 * C_M) *
              Real.exp (Real.log (Real.log (2 * (n : ℝ)) / (δ * Real.log X)) * (1 / 2 : ℝ)) := by
            rw [Real.exp_add]; ring_nf
        _ = Real.exp (2 * C_m + 2 * C_M) *
              (Real.log (2 * (n : ℝ)) / (δ * Real.log X)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_def_of_pos (div_pos hlog_2n_pos (mul_pos hδ hlogX_pos))]
        _ = Real.exp (2 * C_m + 2 * C_M) *
              Real.sqrt (Real.log (2 * (n : ℝ)) / (δ * Real.log X)) := by
            rw [Real.sqrt_eq_rpow]
    have hinv2 := inv_anti₀ (inv_pos.mpr hΩpos) hinv_final
    rw [inv_inv] at hinv2
    refine le_trans ?_ hinv2
    rw [mul_inv, ← Real.exp_neg, ← Real.sqrt_inv, inv_div]
    have hsplit : Real.sqrt (δ * Real.log X / Real.log (2 * (n : ℝ))) =
        Real.sqrt δ * Real.sqrt (Real.log X / Real.log (2 * (n : ℝ))) := by
      rw [mul_div_assoc, Real.sqrt_mul hδ.le]
    rw [hsplit]
    exact le_of_eq (by ring)
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5⟩

/-! ### Section 5: 2-Pin Local Bad Probability vs. Side Overlap -/

private lemma one_sub_localBadProb_le
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (Q₀ : ℕ) (Z : Finset ℂ) (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (hq4 : 4 < (Ideal.absNorm p.asIdeal : ℝ)) (z z' : ℂ) :
    let side := fun w => chosenSide Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) w
    let rep := fun w => Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p (side w)) w)
    1 - localBadProb K hconj p (side z) (side z') (rep z) (rep z') ≤
      (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹) ^ 2 *
        Real.exp (2 * sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
          (Ideal.absNorm p.asIdeal : ℝ)) := by
  intro side rep
  set q : ℝ := (Ideal.absNorm p.asIdeal : ℝ)
  have hqpos : 0 < q := by linarith
  have hqinv : 0 ≤ q⁻¹ := inv_nonneg.mpr hqpos.le
  have h1q_pos : 0 < 1 - q⁻¹ := by
    have : q⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    linarith
  dsimp [localBadProb, sideOverlap]
  by_cases hside : side z = side z'
  · rw [if_pos hside]
    by_cases hrep : (rep z - rep z') ∈ (splitPrimeSide K hconj p (side z)).asIdeal
    · rw [if_pos hrep]
      have hmk_eq : ∀ (b : Bool), side z = b → side z' = b →
          (rep z - rep z') ∈ (splitPrimeSide K hconj p b).asIdeal →
          resModP K Q₀ (splitPrimeSide K hconj p b) z =
            resModP K Q₀ (splitPrimeSide K hconj p b) z' := by
        intro b hbz hbz' hmem
        have hz : rep z = Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p b) z) := by
          dsimp [rep]; cases hbz; rfl
        have hz' : rep z' = Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p b) z') := by
          dsimp [rep]; cases hbz'; rfl
        have hmk : Ideal.Quotient.mk (splitPrimeSide K hconj p b).asIdeal (rep z) =
            Ideal.Quotient.mk (splitPrimeSide K hconj p b).asIdeal (rep z') :=
          Ideal.Quotient.eq.mpr hmem
        rw [hz, hz'] at hmk
        have hout_z : Ideal.Quotient.mk (splitPrimeSide K hconj p b).asIdeal
            (Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p b) z)) =
            resModP K Q₀ (splitPrimeSide K hconj p b) z := Quotient.out_eq _
        have hout_z' : Ideal.Quotient.mk (splitPrimeSide K hconj p b).asIdeal
            (Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p b) z')) =
            resModP K Q₀ (splitPrimeSide K hconj p b) z' := Quotient.out_eq _
        rw [hout_z, hout_z'] at hmk
        exact hmk
      have hres_eq : (if side z then resSide1 K hconj Q₀ p z = resSide1 K hconj Q₀ p z'
          else resSide0 K hconj Q₀ p z = resSide0 K hconj Q₀ p z') := by
        cases hsz : side z with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, resSide0, Sum.inl.injEq]
          exact hmk_eq false hsz (hside.symm.trans hsz) (by rw [hsz] at hrep; exact hrep)
        | true =>
          simp only [↓reduceIte, resSide1, Sum.inr.injEq]
          exact hmk_eq true hsz (hside.symm.trans hsz) (by rw [hsz] at hrep; exact hrep)
      rw [if_pos ⟨hside, hres_eq⟩]
      have h1 : (1 - q⁻¹)⁻¹ ≤ Real.exp (2 * 1 / q) := by
        have hinv : (1 - q⁻¹)⁻¹ ≤ 1 + 2 * q⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ h1q_pos]
          have hq2 : q⁻¹ ≤ 1 / 2 := by
            rw [inv_le_iff_one_le_mul₀ hqpos]; linarith
          nlinarith
        have hexp : 1 + 2 * q⁻¹ ≤ Real.exp (2 * 1 / q) := by
          have : 2 * 1 / q = 2 * q⁻¹ := by ring
          rw [this]
          linarith [Real.add_one_le_exp (2 * q⁻¹)]
        exact hinv.trans hexp
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - q⁻¹))
      have h3 : (1 - q⁻¹) ^ 2 * (1 - q⁻¹)⁻¹ = 1 - q⁻¹ := by
        rw [sq, mul_assoc, mul_inv_cancel₀ (ne_of_gt h1q_pos), mul_one]
      linarith
    · rw [if_neg hrep]
      have hsq : 1 - 2 * q⁻¹ ≤ (1 - q⁻¹) ^ 2 := by nlinarith [sq_nonneg q⁻¹]
      have hexp : 1 ≤ Real.exp (2 * (if side z = side z' ∧
          (if side z then resSide1 K hconj Q₀ p z = resSide1 K hconj Q₀ p z'
            else resSide0 K hconj Q₀ p z = resSide0 K hconj Q₀ p z') then 1 else 0) / q) := by
        apply Real.one_le_exp
        apply div_nonneg _ hqpos.le
        apply mul_nonneg (by norm_num)
        split_ifs <;> norm_num
      nlinarith
  · rw [if_neg hside, if_neg (fun h => hside h.1)]
    have h0 : 2 * (0 : ℝ) / q = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
    linarith [show (1 - q⁻¹) ^ 2 = 1 - (2 * q⁻¹ - q⁻¹ ^ 2) by ring]

private lemma localBadProb_self
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) (s : Bool) (r : 𝓞 K) :
    localBadProb K hconj p s s r r = (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
  simp [localBadProb]

private lemma localBadProb_bounds
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (hq4 : 4 < (Ideal.absNorm p.asIdeal : ℝ)) (s₁ s₂ : Bool) (r₁ r₂ : 𝓞 K) :
    0 ≤ localBadProb K hconj p s₁ s₂ r₁ r₂ ∧
    localBadProb K hconj p s₁ s₂ r₁ r₂ ≤ (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) := by
  dsimp [localBadProb]
  set q : ℝ := (Ideal.absNorm p.asIdeal : ℝ)
  have hqpos : 0 < q := by linarith
  have hqinv : 0 ≤ q⁻¹ := inv_nonneg.mpr hqpos.le
  have hqinv1 : q⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith
  split_ifs
  · exact ⟨hqinv, by rw [div_eq_mul_inv]; linarith⟩
  · exact ⟨by linarith, by rw [div_eq_mul_inv]⟩
  · exact ⟨by nlinarith, by rw [div_eq_mul_inv]; nlinarith [sq_nonneg q⁻¹]⟩

/-! ### Section 6: Pigeonhole on `Q₀` for a Single Coordinate Projection -/

private lemma exists_common_denomQ
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (ω : ℂ)
    (P : Finset ℂ) (hPK : ∀ z ∈ P, z ∈ K)
    (X : ℝ) (hX3 : 3 ≤ X) (π : ℂ → ℝ)
    (hgt : Real.sqrt (P.card : ℝ) / X ^ 2 <
      (((P.filter (fun z => X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z ∧
        (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X)).image π).card : ℝ)) :
    ∃ (Q₀ : ℕ) (Z : Finset ℂ),
      1 ≤ Q₀ ∧ (Q₀ : ℝ) < 2 * X ∧ Z.Nonempty ∧
      Z ⊆ P.filter (fun z => X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z ∧
        (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X) ∧
      (∀ z ∈ Z, z ∈ K ∧ denomQ K ω z = Q₀ ∧
        (Q₀ : ℝ) * heightH K ω P.card z < 2 * X) ∧
      Set.InjOn π (↑Z : Set ℂ) ∧
      Real.sqrt (P.card : ℝ) / X ^ 4 ≤ (Z.card : ℝ) := by
  let P_slice := P.filter (fun z => X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z ∧
    (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X)
  let pick : ℝ → ℂ := fun y =>
    if h : ∃ z ∈ P_slice, π z = y then Classical.choose h else 0
  let Z₀ : Finset ℂ := (P_slice.image π).image pick
  have hpick_spec : ∀ y ∈ P_slice.image π, pick y ∈ P_slice ∧ π (pick y) = y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hex : ∃ w ∈ P_slice, π w = π z := ⟨z, hz, rfl⟩
    dsimp [pick]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hZ₀_sub : Z₀ ⊆ P_slice := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    exact (hpick_spec y hy).1
  have hZ₀_inj : Set.InjOn π (↑Z₀ : Set ℂ) := by
    intro w₁ hw₁ w₂ hw₂ hπ
    rcases Finset.mem_image.mp hw₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨y₂, hy₂, rfl⟩
    have h1 := (hpick_spec y₁ hy₁).2
    have h2 := (hpick_spec y₂ hy₂).2
    rw [h1, h2] at hπ
    rw [hπ]
  have hZ₀_card : Z₀.card = (P_slice.image π).card := by
    apply Finset.card_image_of_injOn
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := (hpick_spec y₁ hy₁).2
    have h2 := (hpick_spec y₂ hy₂).2
    rw [← h1, ← h2, hEq]
  have hZ₀_gt : Real.sqrt (P.card : ℝ) / X ^ 2 < (Z₀.card : ℝ) := by
    rw [hZ₀_card]; exact hgt
  let Qs : Finset ℕ := Finset.Ico 1 (⌈2 * X⌉₊ + 1)
  have hZ₀_in_Qs : ∀ z ∈ Z₀, denomQ K ω z ∈ Qs := by
    intro z hz
    have hzs := hZ₀_sub hz
    have hq1 := (denomQ_pos_and_mem K ω z).1
    have hH1 := heightH_ge_one K ω P.card z
    have hlt := (Finset.mem_filter.mp hzs).2.2
    have hq_lt : (denomQ K ω z : ℝ) < 2 * X := by
      have : (denomQ K ω z : ℝ) * 1 ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z :=
        mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg _)
      linarith
    have hq_ceil : denomQ K ω z < ⌈2 * X⌉₊ + 1 := by
      have hle : denomQ K ω z ≤ ⌈2 * X⌉₊ := Nat.le_ceil _ |> fun h => by
        exact_mod_cast le_trans hq_lt.le h
      omega
    exact Finset.mem_Ico.mpr ⟨hq1, hq_ceil⟩
  have hQs_card : (Qs.card : ℝ) < X ^ 2 := by
    have hcard : Qs.card = ⌈2 * X⌉₊ := by simp [Qs]
    rw [hcard]
    have hlt : (⌈2 * X⌉₊ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith
  have hsum : (Z₀.card : ℝ) = ∑ q ∈ Qs, ((Z₀.filter (fun z => denomQ K ω z = q)).card : ℝ) := by
    have hnat : Z₀.card = ∑ q ∈ Qs, (Z₀.filter (fun z => denomQ K ω z = q)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hz => ⟨denomQ K ω z, hZ₀_in_Qs z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      · intro q₁ _ q₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact_mod_cast hnat
  have hZ₀_pos : (0 : ℝ) < (Z₀.card : ℝ) :=
    lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg X)) hZ₀_gt
  have hexQ : ∃ q ∈ Qs, (Z₀.card : ℝ) / X ^ 2 ≤
      ((Z₀.filter (fun z => denomQ K ω z = q)).card : ℝ) := by
    by_contra hall
    push_neg at hall
    have hlt_sum : ∑ q ∈ Qs, ((Z₀.filter (fun z => denomQ K ω z = q)).card : ℝ) ≤
        (Qs.card : ℝ) * ((Z₀.card : ℝ) / X ^ 2) := by
      calc ∑ q ∈ Qs, ((Z₀.filter (fun z => denomQ K ω z = q)).card : ℝ)
          ≤ ∑ _q ∈ Qs, ((Z₀.card : ℝ) / X ^ 2) := Finset.sum_le_sum fun q hq => (hall q hq).le
        _ = (Qs.card : ℝ) * ((Z₀.card : ℝ) / X ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hstrict : (Qs.card : ℝ) * ((Z₀.card : ℝ) / X ^ 2) < X ^ 2 * ((Z₀.card : ℝ) / X ^ 2) :=
      mul_lt_mul_of_pos_right hQs_card (div_pos hZ₀_pos (pow_pos (by linarith) 2))
    have hcancel : X ^ 2 * ((Z₀.card : ℝ) / X ^ 2) = (Z₀.card : ℝ) := by
      field_simp [show X ≠ 0 by linarith]
    linarith
  rcases hexQ with ⟨Q₀, hQ₀mem, hQ₀card⟩
  let Z := Z₀.filter (fun z => denomQ K ω z = Q₀)
  have hZ_card : Real.sqrt (P.card : ℝ) / X ^ 4 ≤ (Z.card : ℝ) := by
    have h1 : Real.sqrt (P.card : ℝ) / X ^ 4 = (Real.sqrt (P.card : ℝ) / X ^ 2) / X ^ 2 := by
      ring
    rw [h1]
    exact (div_le_div_of_nonneg_right hZ₀_gt.le (sq_nonneg X)).trans hQ₀card
  have hZ_ne : Z.Nonempty := by
    have hpos : (0 : ℝ) < (Z.card : ℝ) :=
      lt_of_lt_of_le (div_pos hZ₀_pos (pow_pos (by linarith) 2)) hQ₀card
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  rcases hZ_ne with ⟨z_wit, hz_wit⟩
  have hQ₀_1 : 1 ≤ Q₀ := (Finset.mem_Ico.mp hQ₀mem).1
  have hQ₀_lt : (Q₀ : ℝ) < 2 * X := by
    have h1 := Finset.mem_filter.mp hz_wit
    have h2 := Finset.mem_filter.mp (hZ₀_sub h1.1)
    have hH1 := heightH_ge_one K ω P.card z_wit
    have h2' : (Q₀ : ℝ) * heightH K ω P.card z_wit < 2 * X := by
      have := h2.2.2
      rwa [h1.2] at this
    have hmul : (Q₀ : ℝ) * 1 ≤ (Q₀ : ℝ) * heightH K ω P.card z_wit :=
      mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg _)
    linarith
  refine ⟨Q₀, Z, hQ₀_1, hQ₀_lt, ⟨z_wit, hz_wit⟩,
    (Finset.filter_subset _ _).trans hZ₀_sub, ?_, hZ₀_inj.mono (Finset.filter_subset _ _), hZ_card⟩
  intro z hz
  have h1 := Finset.mem_filter.mp hz
  have h2 := Finset.mem_filter.mp (hZ₀_sub h1.1)
  refine ⟨hPK z h2.1, h1.2, ?_⟩
  rw [← h1.2]
  exact h2.2.2

/-! ### Section 7: Modular Steps & `thm_5_6_single_field_tail` -/

private def survZAt (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (Q₀ : ℕ) (Z : Finset ℂ) (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (z : ℂ) (v : Fin (Module.finrank ℚ K) → ℤ) : Prop :=
  ∀ p ∈ T, ¬ localBadAt K hconj p
    (chosenSide Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z)
    (chosenSide Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z)
    (Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p
      (chosenSide Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z)) z))
    (Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p
      (chosenSide Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z)) z))
    (boxElemOK K v)

private lemma tail_X_rpow_le_n_rpow (X J δ η : ℝ) (n : ℕ)
    (hX1 : 1 ≤ X) (hJ1 : 1 ≤ J) (hδ1 : δ ≤ 1) (hη : 0 < η) (hn1 : 1 ≤ n)
    (hX_le_J : X ≤ J * Real.sqrt (Real.log (2 * (n : ℝ))))
    (hn_eta : ⌈(J * Real.sqrt ((2 : ℝ) ^ η / η)) ^ (2 / η)⌉₊ ≤ n) :
    X ^ δ ≤ (n : ℝ) ^ η := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : X ^ δ ≤ X := by
    calc X ^ δ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hδ1
      _ = X := Real.rpow_one X
  have hlog_bound : Real.log (2 * (n : ℝ)) ≤ (2 : ℝ) ^ η / η * (n : ℝ) ^ η := by
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := mul_pos (by norm_num) hn_pos
    have hpos : 0 < (2 * (n : ℝ)) ^ η := Real.rpow_pos_of_pos h2n_pos η
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_rpow h2n_pos] at hlog
    have hle : η * Real.log (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ η := by linarith
    rw [Real.mul_rpow (by norm_num) hn_pos.le] at hle
    have hdiv := (le_div_iff₀' hη).mpr hle
    linarith [show (2 : ℝ) ^ η * (n : ℝ) ^ η / η = (2 : ℝ) ^ η / η * (n : ℝ) ^ η by ring]
  have hsqrt_bound : Real.sqrt (Real.log (2 * (n : ℝ))) ≤
      Real.sqrt ((2 : ℝ) ^ η / η) * (n : ℝ) ^ (η / 2) := by
    have h1' := Real.sqrt_le_sqrt hlog_bound
    have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) ^ η / η := div_nonneg (Real.rpow_nonneg (by norm_num) η) hη.le
    rw [Real.sqrt_mul hbase_nn] at h1'
    have h2' : Real.sqrt ((n : ℝ) ^ η) = (n : ℝ) ^ (η / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rwa [h2'] at h1'
  have hJsqrt_nn : 0 ≤ J * Real.sqrt ((2 : ℝ) ^ η / η) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hJ_le : J * Real.sqrt ((2 : ℝ) ^ η / η) ≤ (n : ℝ) ^ (η / 2) := by
    have hceil : (J * Real.sqrt ((2 : ℝ) ^ η / η)) ^ (2 / η) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn_eta)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hJsqrt_nn _) hceil (by linarith : (0 : ℝ) ≤ η / 2)
    rw [← Real.rpow_mul hJsqrt_nn] at hpow
    have hmul1 : (2 / η) * (η / 2) = 1 := by field_simp [ne_of_gt hη]
    rwa [hmul1, Real.rpow_one] at hpow
  have hJsqrt_le : J * Real.sqrt (Real.log (2 * (n : ℝ))) ≤ (n : ℝ) ^ η := by
    calc J * Real.sqrt (Real.log (2 * (n : ℝ)))
        ≤ J * (Real.sqrt ((2 : ℝ) ^ η / η) * (n : ℝ) ^ (η / 2)) :=
          mul_le_mul_of_nonneg_left hsqrt_bound (by linarith)
      _ = (J * Real.sqrt ((2 : ℝ) ^ η / η)) * (n : ℝ) ^ (η / 2) := by ring
      _ ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) :=
          mul_le_mul_of_nonneg_right hJ_le (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (η / 2 + η / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ η := by congr 1; ring
  exact h1.trans (hX_le_J.trans hJsqrt_le)

private lemma tail_box_setup
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (M' C_A c₁ c_U : ℝ) (hCA1 : 1 ≤ C_A) (hc₁ : 0 < c₁)
    (hcU_eq : c_U = c₁ / (5 * C_A) ^ Module.finrank ℚ K)
    (hCA : ∀ B : ℝ, 1 ≤ B → ∀ x : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ M' * B) →
      ∀ i : Fin (Module.finrank ℚ K), |((basisOK K).repr x i : ℝ)| ≤ C_A * B)
    (P : Finset ℂ) (hn1 : 1 ≤ P.card)
    (hcore' : c₁ * (P.card : ℝ) ≤ ((coreIntSet K ω M' P).ncard : ℝ)) :
    let d := Module.finrank ℚ K
    let B : ℝ := (P.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let N_A : ℕ := ⌈C_A * B⌉₊
    let a_box : Fin d → ℤ := fun _ => -(N_A : ℤ)
    let L_box : Fin d → ℕ := fun _ => 2 * N_A + 1
    let 𝒜_box : Finset (Fin d → ℤ) := intBox a_box L_box
    let U_box : Finset (Fin d → ℤ) :=
      𝒜_box.filter (fun v => ((boxElemOK K v : K) : ℂ) ∈ coreIntSet K ω M' P)
    1 ≤ B ∧ B ^ d = (P.card : ℝ) ∧
    (𝒜_box.card : ℝ) = ((2 * N_A + 1 : ℕ) : ℝ) ^ d ∧
    𝒜_box.Nonempty ∧
    (∀ i : Fin d, 1 * B ≤ (L_box i : ℝ)) ∧
    (𝒜_box.card : ℝ) ≤ (5 * C_A) ^ d * (P.card : ℝ) ∧
    c₁ * (P.card : ℝ) ≤ (U_box.card : ℝ) ∧
    c_U * (𝒜_box.card : ℝ) ≤ (U_box.card : ℝ) := by
  intro d B N_A a_box L_box 𝒜_box U_box
  have hd_pos : 0 < d := finrank_pos_K K
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hn_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have h5CA_pos : (0 : ℝ) < (5 * C_A) ^ d := pow_pos (by linarith only [hCA1]) d
  have hB1 : 1 ≤ B :=
    Real.one_le_rpow (by exact_mod_cast hn1) (div_nonneg zero_le_one hd_real.le)
  have hB_pow : B ^ d = (P.card : ℝ) := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    have : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hd_real)
    rw [this, Real.rpow_one]
  have h𝒜_card : (𝒜_box.card : ℝ) = ((2 * N_A + 1 : ℕ) : ℝ) ^ d := by
    have h := card_intBox a_box L_box
    simp only [L_box, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have h𝒜_ne : 𝒜_box.Nonempty := by
    apply Finset.card_pos.mp
    rw [card_intBox a_box L_box]
    exact Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hL_box_ge : ∀ i : Fin d, 1 * B ≤ (L_box i : ℝ) := by
    intro i
    have hceil : C_A * B ≤ (N_A : ℝ) := Nat.le_ceil _
    have hL : (L_box i : ℝ) = 2 * (N_A : ℝ) + 1 := by push_cast [L_box]; ring
    rw [hL]
    nlinarith only [hCA1, hB1, hceil]
  have h𝒜_card_le : (𝒜_box.card : ℝ) ≤ (5 * C_A) ^ d * (P.card : ℝ) := by
    rw [h𝒜_card, ← hB_pow, ← mul_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have hlt : (N_A : ℝ) < C_A * B + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hCA1]) (by linarith only [hB1]))
    have hcast : ((2 * N_A + 1 : ℕ) : ℝ) = 2 * (N_A : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith only [hCA1, hB1, hlt]
  have hU_card_ge : c₁ * (P.card : ℝ) ≤ (U_box.card : ℝ) := by
    have hsub : coreIntSet K ω M' P ⊆ (fun v => ((boxElemOK K v : K) : ℂ)) '' (↑U_box : Set _) := by
      intro x hx
      rcases hx with ⟨hxP, ⟨hxK, hxint, hσ⟩, hcoords⟩
      let xOK : 𝓞 K := ⟨⟨x, hxK⟩, hxint⟩
      let v : Fin d → ℤ := (basisOK K).equivFun xOK
      have hv𝒜 : v ∈ 𝒜_box := by
        dsimp only [𝒜_box, intBox]
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Ico]
        have hbd := hCA B hB1 xOK (fun σ => hσ σ) i
        have hle : |(v i : ℝ)| ≤ (N_A : ℝ) := hbd.trans (Nat.le_ceil _)
        have h1 : -(N_A : ℝ) ≤ (v i : ℝ) ∧ (v i : ℝ) ≤ (N_A : ℝ) := abs_le.mp hle
        have h1z : -(N_A : ℤ) ≤ v i := by exact_mod_cast h1.1
        have h2z : v i ≤ (N_A : ℤ) := by exact_mod_cast h1.2
        dsimp only [a_box, L_box]
        push_cast
        omega
      have hv_eq : ((boxElemOK K v : K) : ℂ) = x := by
        have h1 : boxElemOK K v = xOK := (basisOK K).equivFun.symm_apply_apply xOK
        rw [h1]
        rfl
      refine ⟨v, Finset.mem_filter.mpr ⟨hv𝒜, ?_⟩, hv_eq⟩
      rw [hv_eq]
      exact ⟨hxP, ⟨hxK, hxint, hσ⟩, hcoords⟩
    have hcard_im : ((fun v => ((boxElemOK K v : K) : ℂ)) '' (↑U_box : Set _)).ncard =
        U_box.card := by
      rw [Set.ncard_image_of_injective _ (boxElemOK_injective K), Set.ncard_coe_finset]
    have hfin_im : ((fun v => ((boxElemOK K v : K) : ℂ)) '' (↑U_box : Set _)).Finite :=
      U_box.finite_toSet.image _
    have hle := Set.ncard_le_ncard hsub hfin_im
    rw [hcard_im] at hle
    exact hcore'.trans (by exact_mod_cast hle)
  have hden_U : c_U * (𝒜_box.card : ℝ) ≤ (U_box.card : ℝ) := by
    rw [hcU_eq]
    calc c₁ / (5 * C_A) ^ d * (𝒜_box.card : ℝ)
        ≤ c₁ / (5 * C_A) ^ d * ((5 * C_A) ^ d * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left h𝒜_card_le (div_nonneg hc₁.le h5CA_pos.le)
      _ = c₁ * (P.card : ℝ) := by field_simp [ne_of_gt h5CA_pos]
      _ ≤ (U_box.card : ℝ) := hU_card_ge
  exact ⟨hB1, hB_pow, h𝒜_card, h𝒜_ne, hL_box_ge, h𝒜_card_le, hU_card_ge, hden_U⟩

private lemma tail_step2_good_pin
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (Q₀ : ℕ) (Z : Finset ℂ) (hZne : Z.Nonempty)
    (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hTq4 : ∀ p ∈ T, 4 < (Ideal.absNorm p.asIdeal : ℝ))
    (𝒜_box U_box : Finset (Fin (Module.finrank ℚ K) → ℤ))
    (hUA : U_box ⊆ 𝒜_box) (h𝒜_ne : 𝒜_box.Nonempty)
    (c_U ε ε' : ℝ) (hcU : 0 < c_U) (hε : 0 < ε) (hε' : 0 < ε')
    (hden_U : c_U * (𝒜_box.card : ℝ) ≤ (U_box.card : ℝ))
    (hsmall_ε : 3 * ε + (1 + ε) * ε' ≤ c_U / 4)
    (hstep1_bound :
      (∑ z ∈ Z, ∑ z' ∈ Z,
        Real.exp (2 * ∑ p ∈ T,
          sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
            (Ideal.absNorm p.asIdeal : ℝ))) / ((Z.card : ℝ) ^ 2) ≤ 1 + ε')
    (hsieve_top : ∀ (side₁ side₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
        (r₁ r₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → 𝓞 K),
        let Ω_star : ℝ := ∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p))
        let main : ℝ := (𝒜_box.card : ℝ) * Ω_star
        let surv := 𝒜_box.filter (fun v =>
          ∀ p ∈ T, ¬ localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v))
        |(surv.card : ℝ) - main| ≤ ε * main) :
    let Ω : ℝ := ∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹)
    ∃ z ∈ Z, (U_box.card : ℝ) * Ω / 2 ≤ ((U_box.filter (survZAt K hconj Q₀ Z T z)).card : ℝ) := by
  intro Ω
  let side : HeightOneSpectrum (𝓞 (realSubfield K)) → ℂ → Bool :=
    fun p w => chosenSide Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) w
  let rep : HeightOneSpectrum (𝓞 (realSubfield K)) → ℂ → 𝓞 K :=
    fun p w => Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p (side p w)) w)
  have hΩ_pos : 0 < Ω := by
    refine Finset.prod_pos fun p hp => ?_
    have hq4 := hTq4 p hp
    have : (Ideal.absNorm p.asIdeal : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    linarith
  let f : (Fin (Module.finrank ℚ K) → ℤ) → ℝ :=
    fun v => ((Z.filter (fun z => survZAt K hconj Q₀ Z T z v)).card : ℝ) / (Z.card : ℝ)
  have h1pin_lo : ∀ z ∈ Z, (1 - ε) * (𝒜_box.card : ℝ) * Ω ≤
      ((𝒜_box.filter (survZAt K hconj Q₀ Z T z)).card : ℝ) := by
    intro z _
    have hs := hsieve_top (fun p => side p z) (fun p => side p z) (fun p => rep p z) (fun p => rep p z)
    have hΩeq : (∏ p ∈ T, (1 - localBadProb K hconj p (side p z) (side p z) (rep p z) (rep p z))) = Ω :=
      Finset.prod_congr rfl fun p _ => by rw [localBadProb_self]
    have hfilt1 : 𝒜_box.filter (fun v =>
        ∀ p ∈ T, ¬ localBadAt K hconj p (side p z) (side p z) (rep p z) (rep p z) (boxElemOK K v)) =
        𝒜_box.filter (survZAt K hconj Q₀ Z T z) := by
      apply Finset.filter_congr
      intro v _
      rfl
    dsimp only at hs
    rw [hΩeq, hfilt1] at hs
    have hlo := (abs_le.mp hs).1
    linarith
  have hmean_f : (1 - ε) * (𝒜_box.card : ℝ) * Ω ≤ ∑ v ∈ 𝒜_box, f v := by
    have hswap : ∑ v ∈ 𝒜_box, f v =
        (∑ z ∈ Z, ((𝒜_box.filter (survZAt K hconj Q₀ Z T z)).card : ℝ)) / (Z.card : ℝ) := by
      dsimp [f]
      rw [← Finset.sum_div]
      congr 1
      exact sum_filter_card_comm 𝒜_box Z (fun v z => survZAt K hconj Q₀ Z T z v)
    rw [hswap, le_div_iff₀ (Nat.cast_pos.mpr hZne.card_pos)]
    calc (1 - ε) * (𝒜_box.card : ℝ) * Ω * (Z.card : ℝ)
        = ∑ _z ∈ Z, (1 - ε) * (𝒜_box.card : ℝ) * Ω := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ z ∈ Z, ((𝒜_box.filter (survZAt K hconj Q₀ Z T z)).card : ℝ) := Finset.sum_le_sum h1pin_lo
  have h2pin_hi : ∀ z ∈ Z, ∀ z' ∈ Z,
      ((𝒜_box.filter (fun v => survZAt K hconj Q₀ Z T z v ∧ survZAt K hconj Q₀ Z T z' v)).card : ℝ) ≤
        (1 + ε) * (𝒜_box.card : ℝ) * Ω ^ 2 *
          Real.exp (2 * ∑ p ∈ T,
            sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
              (Ideal.absNorm p.asIdeal : ℝ)) := by
    intro z _ z' _
    have hs := hsieve_top (fun p => side p z) (fun p => side p z') (fun p => rep p z) (fun p => rep p z')
    have hfilt : 𝒜_box.filter (fun v =>
        ∀ p ∈ T, ¬ localBadAt K hconj p (side p z) (side p z') (rep p z) (rep p z') (boxElemOK K v)) =
        𝒜_box.filter (fun v => survZAt K hconj Q₀ Z T z v ∧ survZAt K hconj Q₀ Z T z' v) := by
      apply Finset.filter_congr
      intro v _
      constructor
      · intro h
        exact ⟨fun p hp h1 => h p hp (Or.inl (h1.elim id id)),
          fun p hp h2 => h p hp (Or.inr (h2.elim id id))⟩
      · intro ⟨h1, h2⟩ p hp hbad
        exact hbad.elim (fun h => h1 p hp (Or.inl h)) (fun h => h2 p hp (Or.inl h))
    dsimp only at hs
    rw [hfilt] at hs
    have hΩstar_le : ∏ p ∈ T, (1 - localBadProb K hconj p (side p z) (side p z') (rep p z) (rep p z')) ≤
        Ω ^ 2 * Real.exp (2 * ∑ p ∈ T,
          sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
            (Ideal.absNorm p.asIdeal : ℝ)) := by
      dsimp only [Ω]
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine real_prod_le_prod T _ _ (fun p hp => ?_) fun p hp => ?_
      · have hbd := localBadProb_bounds K hconj p (hTq4 p hp) (side p z) (side p z') (rep p z) (rep p z')
        have hq4 := hTq4 p hp
        have : (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith [hbd.2]
      · have h := one_sub_localBadProb_le K hconj Q₀ Z p (hTq4 p hp) z z'
        dsimp only at h
        have hrw : 2 * (sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
            (Ideal.absNorm p.asIdeal : ℝ)) =
            2 * sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
            (Ideal.absNorm p.asIdeal : ℝ) := by ring
        rw [hrw]
        exact h
    have hhi : ((𝒜_box.filter (fun v => survZAt K hconj Q₀ Z T z v ∧ survZAt K hconj Q₀ Z T z' v)).card : ℝ) ≤
        (1 + ε) * ((𝒜_box.card : ℝ) *
          ∏ p ∈ T, (1 - localBadProb K hconj p (side p z) (side p z') (rep p z) (rep p z'))) := by
      linarith [(abs_le.mp hs).2]
    calc ((𝒜_box.filter (fun v => survZAt K hconj Q₀ Z T z v ∧ survZAt K hconj Q₀ Z T z' v)).card : ℝ)
        ≤ (1 + ε) * ((𝒜_box.card : ℝ) *
            (Ω ^ 2 * Real.exp (2 * ∑ p ∈ T,
              sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
                (Ideal.absNorm p.asIdeal : ℝ)))) :=
          hhi.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΩstar_le (Nat.cast_nonneg _)) (by linarith))
      _ = _ := by ring
  have hmsq_f : ∑ v ∈ 𝒜_box, (f v) ^ 2 ≤ (1 + ε) * (1 + ε') * (𝒜_box.card : ℝ) * Ω ^ 2 := by
    have hswap : ∑ v ∈ 𝒜_box, (f v) ^ 2 =
        (∑ z ∈ Z, ∑ z' ∈ Z,
          ((𝒜_box.filter (fun v => survZAt K hconj Q₀ Z T z v ∧ survZAt K hconj Q₀ Z T z' v)).card : ℝ)) /
          ((Z.card : ℝ) ^ 2) := by
      dsimp [f]
      simp_rw [div_pow]
      rw [← Finset.sum_div]
      congr 1
      exact sum_filter_card_sq_comm 𝒜_box Z (fun v z => survZAt K hconj Q₀ Z T z v)
    rw [hswap]
    have hsum_le : ∑ z ∈ Z, ∑ z' ∈ Z,
          ((𝒜_box.filter (fun v => survZAt K hconj Q₀ Z T z v ∧ survZAt K hconj Q₀ Z T z' v)).card : ℝ) ≤
        ((1 + ε) * (𝒜_box.card : ℝ) * Ω ^ 2) *
          ∑ z ∈ Z, ∑ z' ∈ Z,
            Real.exp (2 * ∑ p ∈ T,
              sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
                (Ideal.absNorm p.asIdeal : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun z' hz' => h2pin_hi z hz z' hz'
    have hfac_nn : 0 ≤ (1 + ε) * (𝒜_box.card : ℝ) * Ω ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (sq_nonneg _)
    calc (∑ z ∈ Z, ∑ z' ∈ Z,
            ((𝒜_box.filter (fun v => survZAt K hconj Q₀ Z T z v ∧ survZAt K hconj Q₀ Z T z' v)).card : ℝ)) /
            ((Z.card : ℝ) ^ 2)
        ≤ (((1 + ε) * (𝒜_box.card : ℝ) * Ω ^ 2) *
            ∑ z ∈ Z, ∑ z' ∈ Z,
              Real.exp (2 * ∑ p ∈ T,
                sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
                  (Ideal.absNorm p.asIdeal : ℝ))) / ((Z.card : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
      _ = ((1 + ε) * (𝒜_box.card : ℝ) * Ω ^ 2) *
            ((∑ z ∈ Z, ∑ z' ∈ Z,
              Real.exp (2 * ∑ p ∈ T,
                sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
                  (Ideal.absNorm p.asIdeal : ℝ))) / ((Z.card : ℝ) ^ 2)) := by ring
      _ ≤ ((1 + ε) * (𝒜_box.card : ℝ) * Ω ^ 2) * (1 + ε') :=
          mul_le_mul_of_nonneg_left hstep1_bound hfac_nn
      _ = (1 + ε) * (1 + ε') * (𝒜_box.card : ℝ) * Ω ^ 2 := by ring
  have hCS := cauchy_schwarz_survivors 𝒜_box U_box hUA h𝒜_ne f
    Ω c_U ε ε' hΩ_pos hcU hε hε' hden_U hsmall_ε hmean_f hmsq_f
  have hswapU : ∑ v ∈ U_box, f v =
      (∑ z ∈ Z, ((U_box.filter (survZAt K hconj Q₀ Z T z)).card : ℝ)) / (Z.card : ℝ) := by
    dsimp [f]
    rw [← Finset.sum_div]
    congr 1
    exact sum_filter_card_comm U_box Z (fun v z => survZAt K hconj Q₀ Z T z v)
  rw [hswapU, le_div_iff₀ (Nat.cast_pos.mpr hZne.card_pos)] at hCS
  by_contra hall
  push_neg at hall
  have hlt : ∑ z ∈ Z, ((U_box.filter (survZAt K hconj Q₀ Z T z)).card : ℝ) <
      ∑ _z ∈ Z, ((U_box.card : ℝ) * Ω / 2) :=
    Finset.sum_lt_sum_of_nonempty hZne hall
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt
  rw [mul_comm] at hlt
  linarith

private lemma tail_step3a_arch_discard
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (M' C_A C_slab ε r c_lo c_hi c₁ : ℝ)
    (hM'1 : 1 ≤ M') (hCslab : 0 < C_slab) (hε : 0 < ε) (hr_pos : 0 < r)
    (hclo_half : c_lo ≤ 1 / 2) (hclo_r : c_lo ≤ r / (2 * M')) (hc_hi : c_hi = 3 * M')
    (hr_bd : r ≤ c₁ / (16 * (Module.finrank ℚ K : ℝ) * (1 + ε) * C_slab))
    (n : ℕ) (B Ω : ℝ) (hB1 : 1 ≤ B) (hB_pow : B ^ Module.finrank ℚ K = (n : ℝ))
    (hrB_ge4 : 4 ≤ r * B) (hΩ_pos : 0 < Ω)
    (z : ℂ) (hzK : z ∈ K)
    (U_box S₀ : Finset (Fin (Module.finrank ℚ K) → ℤ))
    (surv : (Fin (Module.finrank ℚ K) → ℤ) → Prop)
    (hU_card_ge : c₁ * (n : ℝ) ≤ (U_box.card : ℝ))
    (hS0_prop : ∀ v ∈ S₀,
      v ∈ intBox (fun _ => -(⌈C_A * B⌉₊ : ℤ)) (fun _ => 2 * ⌈C_A * B⌉₊ + 1) ∧
      surv v ∧ ∀ σ : K →+* ℂ, ‖σ (boxElemOK K v : K)‖ ≤ M' * B)
    (hslab_rB : ∀ (σ : K →+* ℂ) (w : ℂ),
      ∃ 𝒞 : Finset ((Fin (Module.finrank ℚ K) → ℤ) × (Fin (Module.finrank ℚ K) → ℕ)),
        (∀ b ∈ 𝒞, ∀ i, ⌊r * B⌋₊ ≤ b.2 i ∧ (b.2 i : ℝ) ≤ 2 * r * B) ∧
        (∑ b ∈ 𝒞, (∏ i : Fin (Module.finrank ℚ K), (b.2 i : ℝ))) ≤
          C_slab * r * B ^ Module.finrank ℚ K ∧
        (∀ v ∈ intBox (fun _ => -(⌈C_A * B⌉₊ : ℤ)) (fun _ => 2 * ⌈C_A * B⌉₊ + 1),
          ‖σ (boxElemOK K v : K) - w‖ < r * B → ∃ b ∈ 𝒞, v ∈ intBox b.1 b.2))
    (hsieve_subbox : ∀ (a : Fin (Module.finrank ℚ K) → ℤ) (L : Fin (Module.finrank ℚ K) → ℕ),
      (∀ i, (r / 2) * B ≤ (L i : ℝ)) →
      (((intBox a L).filter surv).card : ℝ) ≤ (1 + ε) * (∏ i, (L i : ℝ)) * Ω) :
    ((S₀.filter (fun v => ¬ ∀ σ : K →+* ℂ,
      c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ ∧
      ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖)).card : ℝ) ≤
      (U_box.card : ℝ) * Ω / 8 := by
  let goodArch : (Fin (Module.finrank ℚ K) → ℤ) → Prop := fun v =>
    ∀ σ : K →+* ℂ,
      c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ ∧
      ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖
  have hd_pos : 0 < Module.finrank ℚ K := finrank_pos_K K
  have hd_real : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr hd_pos
  have hcov_σ : S₀.filter (fun v => ¬ goodArch v) ⊆
      Finset.univ.biUnion (fun σ : K →+* ℂ =>
        S₀.filter (fun v => ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B)) := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hvS0 := hv'.1
    have hx_norm := (hS0_prop v hvS0).2.2
    have hng := hv'.2
    dsimp [goodArch] at hng
    push_neg at hng
    rcases hng with ⟨σ, hfail⟩
    have hhi_ok : ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖ := by
      rw [map_sub]
      have htri := norm_sub_le (σ (boxElemOK K v : K)) (σ ⟨z, hzK⟩)
      have h1 := hx_norm σ
      have h2 : B ≤ max B ‖σ ⟨z, hzK⟩‖ := le_max_left _ _
      have h3 : ‖σ ⟨z, hzK⟩‖ ≤ max B ‖σ ⟨z, hzK⟩‖ := le_max_right _ _
      have hM'max : M' * B ≤ M' * max B ‖σ ⟨z, hzK⟩‖ := mul_le_mul_of_nonneg_left h2 (by linarith only [hM'1])
      have hmax1 : 1 ≤ max B ‖σ ⟨z, hzK⟩‖ := hB1.trans h2
      rw [hc_hi]
      nlinarith only [htri, h1, h3, hM'max, hmax1, hM'1]
    have hlo_fail : ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ < c_lo * max B ‖σ ⟨z, hzK⟩‖ := by
      by_contra hle
      push_neg at hle
      exact absurd hhi_ok (not_le.mpr (hfail hle))
    have hz_small : ‖σ ⟨z, hzK⟩‖ ≤ 2 * M' * B := by
      by_contra hbig
      push_neg at hbig
      have hmax : max B ‖σ ⟨z, hzK⟩‖ = ‖σ ⟨z, hzK⟩‖ := max_eq_right (by nlinarith only [hbig, hM'1, hB1])
      rw [map_sub, hmax] at hlo_fail
      have hrev : ‖σ ⟨z, hzK⟩‖ - ‖σ (boxElemOK K v : K)‖ ≤
          ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ := by
        have := norm_sub_norm_le (σ ⟨z, hzK⟩) (σ (boxElemOK K v : K))
        rw [norm_sub_rev] at this
        exact this
      have hclo_le : c_lo * ‖σ ⟨z, hzK⟩‖ ≤ (1 / 2) * ‖σ ⟨z, hzK⟩‖ :=
        mul_le_mul_of_nonneg_right hclo_half (norm_nonneg _)
      linarith only [hx_norm σ, hbig, hlo_fail, hrev, hclo_le]
    have hmax_le : max B ‖σ ⟨z, hzK⟩‖ ≤ 2 * M' * B :=
      max_le (by nlinarith only [hM'1, hB1]) hz_small
    have hlt_rB : ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B := by
      rw [map_sub] at hlo_fail
      have hprod : c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ r * B := by
        calc c_lo * max B ‖σ ⟨z, hzK⟩‖
            ≤ (r / (2 * M')) * (2 * M' * B) :=
              mul_le_mul hclo_r hmax_le
                (le_trans (le_trans zero_le_one hB1) (le_max_left B _))
                (div_nonneg hr_pos.le (by linarith only [hM'1]))
          _ = r * B := by
              rw [div_mul_eq_mul_div, div_eq_iff (by linarith only [hM'1])]; ring
      linarith only [hlo_fail, hprod]
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ σ, Finset.mem_filter.mpr ⟨hvS0, hlt_rB⟩⟩
  have hper_σ : ∀ σ : K →+* ℂ,
      ((S₀.filter (fun v => ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B)).card : ℝ) ≤
        (1 + ε) * C_slab * r * (n : ℝ) * Ω := by
    intro σ
    obtain ⟨𝒞, h𝒞_side, h𝒞_vol, h𝒞_cov⟩ := hslab_rB σ (σ ⟨z, hzK⟩)
    have hsub𝒞 : S₀.filter (fun v => ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B) ⊆
        𝒞.biUnion (fun b => (intBox b.1 b.2).filter surv) := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hp := hS0_prop v hv'.1
      obtain ⟨b, hb𝒞, hvb⟩ := h𝒞_cov v hp.1 hv'.2
      exact Finset.mem_biUnion.mpr ⟨b, hb𝒞, Finset.mem_filter.mpr ⟨hvb, hp.2.1⟩⟩
    have hcard_le : ((S₀.filter (fun v => ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B)).card : ℝ) ≤
        ∑ b ∈ 𝒞, (((intBox b.1 b.2).filter surv).card : ℝ) := by
      have hnat := (Finset.card_le_card hsub𝒞).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have hbox_b : ∀ b ∈ 𝒞,
        (((intBox b.1 b.2).filter surv).card : ℝ) ≤
          (1 + ε) * (∏ i : Fin (Module.finrank ℚ K), (b.2 i : ℝ)) * Ω := by
      intro b hb𝒞
      apply hsieve_subbox b.1 b.2
      intro i
      have hfl : (⌊r * B⌋₊ : ℝ) ≤ (b.2 i : ℝ) := by exact_mod_cast (h𝒞_side b hb𝒞 i).1
      have hsub1 : r * B - 1 < (⌊r * B⌋₊ : ℝ) := Nat.sub_one_lt_floor (r * B)
      linarith only [hfl, hsub1, hrB_ge4]
    calc ((S₀.filter (fun v => ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B)).card : ℝ)
        ≤ ∑ b ∈ 𝒞, ((1 + ε) * (∏ i : Fin (Module.finrank ℚ K), (b.2 i : ℝ)) * Ω) :=
          hcard_le.trans (Finset.sum_le_sum hbox_b)
      _ = (1 + ε) * (∑ b ∈ 𝒞, ∏ i : Fin (Module.finrank ℚ K), (b.2 i : ℝ)) * Ω := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (1 + ε) * (C_slab * r * B ^ Module.finrank ℚ K) * Ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h𝒞_vol (by linarith only [hε])) hΩ_pos.le
      _ = (1 + ε) * C_slab * r * (n : ℝ) * Ω := by rw [hB_pow]; ring
  have htotal_3a : ((S₀.filter (fun v => ¬ goodArch v)).card : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * ((1 + ε) * C_slab * r * (n : ℝ) * Ω) := by
    have hnat : (S₀.filter (fun v => ¬ goodArch v)).card ≤
        ∑ σ : K →+* ℂ, (S₀.filter (fun v => ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B)).card :=
      (Finset.card_le_card hcov_σ).trans Finset.card_biUnion_le
    have hreal : ((S₀.filter (fun v => ¬ goodArch v)).card : ℝ) ≤
        ∑ σ : K →+* ℂ, ((S₀.filter (fun v => ‖σ (boxElemOK K v : K) - σ ⟨z, hzK⟩‖ < r * B)).card : ℝ) := by
      exact_mod_cast hnat
    calc _ ≤ ∑ _σ : K →+* ℂ, ((1 + ε) * C_slab * r * (n : ℝ) * Ω) :=
          hreal.trans (Finset.sum_le_sum fun σ _ => hper_σ σ)
      _ = (Fintype.card (K →+* ℂ) : ℝ) * ((1 + ε) * C_slab * r * (n : ℝ) * Ω) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Module.finrank ℚ K : ℝ) * ((1 + ε) * C_slab * r * (n : ℝ) * Ω) := by
          rw [card_embeddings_eq_finrank K]
  have hcoef : (Module.finrank ℚ K : ℝ) * ((1 + ε) * C_slab * r) ≤ c₁ / 16 := by
    have hden_pos : (0 : ℝ) < 16 * (Module.finrank ℚ K : ℝ) * (1 + ε) * C_slab :=
      mul_pos (mul_pos (mul_pos (by norm_num) hd_real) (by linarith only [hε])) hCslab
    calc (Module.finrank ℚ K : ℝ) * ((1 + ε) * C_slab * r)
        ≤ (Module.finrank ℚ K : ℝ) * ((1 + ε) * C_slab *
            (c₁ / (16 * (Module.finrank ℚ K : ℝ) * (1 + ε) * C_slab))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hr_bd (mul_nonneg (by linarith only [hε]) hCslab.le)) hd_real.le
      _ = c₁ / 16 := by
          rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff hden_pos.ne' (by norm_num)]
          ring
  have hUΩ_nn : 0 ≤ (U_box.card : ℝ) * Ω := mul_nonneg (Nat.cast_nonneg _) hΩ_pos.le
  calc ((S₀.filter (fun v => ¬ goodArch v)).card : ℝ)
      ≤ ((Module.finrank ℚ K : ℝ) * ((1 + ε) * C_slab * r)) * ((n : ℝ) * Ω) := by
        linarith only [htotal_3a]
    _ ≤ (c₁ / 16) * ((n : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg _) hΩ_pos.le)
    _ = (c₁ * (n : ℝ)) * Ω / 16 := by ring
    _ ≤ (U_box.card : ℝ) * Ω / 16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hU_card_ge hΩ_pos.le) (by norm_num)
    _ ≤ (U_box.card : ℝ) * Ω / 8 := by linarith only [hUΩ_nn]

private lemma tail_step3b_small_discard
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (C_A ε c₁ C_K κ δ : ℝ)
    (hCA1 : 1 ≤ C_A) (hε : 0 < ε) (hc₁ : 0 < c₁) (hCK : 0 < C_K)
    (hκ : 0 < κ) (hκ_le1 : κ ≤ 1) (hδ : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_bd : δ ≤ c₁ * κ / (32 * (1 + ε) * (5 * C_A) ^ Module.finrank ℚ K * C_K))
    (n Q₀ : ℕ) (X Ω : ℝ) (hX3 : 3 ≤ X) (hQ₀1 : 1 ≤ Q₀) (hQ₀lt : (Q₀ : ℝ) < 2 * X)
    (h2dX : (2 : ℝ) ^ Module.finrank ℚ K ≤ X)
    (hX_a : Real.exp (64 * (1 + ε) * (5 * C_A) ^ Module.finrank ℚ K * C_K / (c₁ * κ)) ≤ X)
    (hX_b : (256 * (Module.finrank ℚ K : ℝ) * (1 + ε) * (5 * C_A) ^ Module.finrank ℚ K / (c₁ * κ)) ^ (1 / δ) ≤ X)
    (hΩ_pos : 0 < Ω)
    (z : ℂ) (hzK : z ∈ K)
    (𝒜_box U_box S₁ : Finset (Fin (Module.finrank ℚ K) → ℤ))
    (surv : (Fin (Module.finrank ℚ K) → ℤ) → Prop)
    (h𝒜_card_le : (𝒜_box.card : ℝ) ≤ (5 * C_A) ^ Module.finrank ℚ K * (n : ℝ))
    (hU_card_ge : c₁ * (n : ℝ) ≤ (U_box.card : ℝ))
    (hS1_prop : ∀ v ∈ S₁, v ∈ 𝒜_box ∧ surv v)
    (hS1_ne_z : ∀ x ∈ S₁.image (boxElemOK K), (x : K) ≠ ⟨z, hzK⟩)
    (𝒟 : Finset (HeightOneSpectrum (𝓞 K)))
    (h𝒟_small_or_Q0 : ∀ P ∈ 𝒟, (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ δ ∨ (Q₀ : 𝓞 K) ∈ P.asIdeal)
    (hsum_bd : ∑ P ∈ 𝒟, Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
      C_K * (δ * Real.log X + 1) + 2 * (Module.finrank ℚ K : ℝ) * X ^ (-δ) * Real.log (2 * X))
    (hsieve_extra : ∀ P ∈ 𝒟, ∀ e : ℕ, 1 ≤ e →
      (Ideal.absNorm (P.asIdeal ^ e) : ℝ) ≤ X ^ ((Module.finrank ℚ K : ℝ) + 2) →
      ∀ x₀ : 𝓞 K,
      ((𝒜_box.filter (fun v => (boxElemOK K v - x₀) ∈ P.asIdeal ^ e ∧ surv v)).card : ℝ) ≤
        ((1 + ε) * (𝒜_box.card : ℝ) * Ω) / ((Ideal.absNorm P.asIdeal : ℝ) ^ e)) :
    (((S₁.image (boxElemOK K)).filter (fun x : 𝓞 K =>
      ¬ (∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - ⟨z, hzK⟩)) : ℝ) *
        Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤ κ * Real.log X))).card : ℝ) ≤
      (U_box.card : ℝ) * Ω / 8 := by
  let S₁_OK : Finset (𝓞 K) := S₁.image (boxElemOK K)
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := finrank_pos_K K
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have h5CA_pos : (0 : ℝ) < (5 * C_A) ^ d := pow_pos (by linarith only [hCA1]) d
  have h1ε_pos : (0 : ℝ) < 1 + ε := by linarith only [hε]
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX3])
  have h3b_sieve : ∀ P ∈ 𝒟, ∀ e : ℕ, 1 ≤ e →
      e ≤ ⌈κ * Real.log X / Real.log (Ideal.absNorm P.asIdeal : ℝ)⌉₊ →
      ((S₁_OK.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - ⟨z, hzK⟩))).card : ℝ) ≤
        ((1 + ε) * (𝒜_box.card : ℝ) * Ω) / ((Ideal.absNorm P.asIdeal : ℝ) ^ e) := by
    intro P hP e he he_ub
    set E := S₁_OK.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - ⟨z, hzK⟩))
    by_cases hEne : E.Nonempty
    · rcases hEne with ⟨x₀, hx₀E⟩
      have hx₀S1 : x₀ ∈ S₁_OK := (Finset.mem_filter.mp hx₀E).1
      have hx₀ord : (e : ℤ) ≤ ordP P ((x₀ : K) - ⟨z, hzK⟩) := (Finset.mem_filter.mp hx₀E).2
      have hsub_sieve : E ⊆ (𝒜_box.filter (fun v =>
          (boxElemOK K v - x₀) ∈ P.asIdeal ^ e ∧ surv v)).image (boxElemOK K) := by
        intro x hxE
        have hxS1 := (Finset.mem_filter.mp hxE).1
        have hxord := (Finset.mem_filter.mp hxE).2
        rcases Finset.mem_image.mp hxS1 with ⟨v, hvS1, rfl⟩
        have hvp := hS1_prop v hvS1
        have hmem := (val_ge_iff_mem_pow_ideal K P ⟨z, hzK⟩ e he x₀
          (hS1_ne_z x₀ hx₀S1) hx₀ord (boxElemOK K v) (hS1_ne_z _ hxS1)).mp hxord
        exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvp.1, hmem, hvp.2⟩, rfl⟩
      have hE_le : (E.card : ℝ) ≤
          ((𝒜_box.filter (fun v => (boxElemOK K v - x₀) ∈ P.asIdeal ^ e ∧ surv v)).card : ℝ) := by
        have hnat := (Finset.card_le_card hsub_sieve).trans Finset.card_image_le
        exact_mod_cast hnat
      have hNP_ge2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
        have hpos := (ideal_absNorm_pos_and_mem P.asIdeal P.ne_bot).1
        have hmem := (ideal_absNorm_pos_and_mem P.asIdeal P.ne_bot).2
        have hne1 : Ideal.absNorm P.asIdeal ≠ 1 := by
          intro h1
          rw [h1, Nat.cast_one] at hmem
          exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
        have h2 : 2 ≤ Ideal.absNorm P.asIdeal := by omega
        exact_mod_cast h2
      have hNP_le : (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ (d + 1) := by
        rcases h𝒟_small_or_Q0 P hP with hsm | hdiv
        · calc (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ δ := hsm
            _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hX3]) hδ_le1
            _ = X := Real.rpow_one X
            _ ≤ X ^ (d + 1) := le_self_pow₀ (by linarith only [hX3]) (Nat.succ_ne_zero d)
        · have hle := absNorm_le_pow_of_natCast_mem K P Q₀ hQ₀1 hdiv
          calc (Ideal.absNorm P.asIdeal : ℝ)
              ≤ (Q₀ : ℝ) ^ d := hle
            _ ≤ (2 * X) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₀lt.le d
            _ = (2 : ℝ) ^ d * X ^ d := mul_pow 2 X d
            _ ≤ X * X ^ d := mul_le_mul_of_nonneg_right h2dX (pow_nonneg (by linarith only [hX3]) d)
            _ = X ^ (d + 1) := by ring
      have hPe_norm : (Ideal.absNorm (P.asIdeal ^ e) : ℝ) ≤ X ^ ((d : ℝ) + 2) := by
        rw [map_pow, Nat.cast_pow]
        have hlogNP_pos : 0 < Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
          Real.log_pos (by linarith only [hNP_ge2])
        have hlogNP_le : Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤ ((d : ℝ) + 1) * Real.log X := by
          have := Real.log_le_log (by linarith only [hNP_ge2]) hNP_le
          rw [Real.log_pow] at this
          push_cast at this
          exact this
        have he_real : (e : ℝ) ≤ κ * Real.log X / Real.log (Ideal.absNorm P.asIdeal : ℝ) + 1 := by
          have h1 : (e : ℝ) ≤ (⌈κ * Real.log X / Real.log (Ideal.absNorm P.asIdeal : ℝ)⌉₊ : ℝ) := by
            exact_mod_cast he_ub
          have h2 := Nat.ceil_lt_add_one
            (div_nonneg (mul_nonneg hκ.le hlogX_pos.le) hlogNP_pos.le)
          linarith only [h1, h2]
        have hprod_log : (e : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤
            ((d : ℝ) + 2) * Real.log X := by
          have h1 := mul_le_mul_of_nonneg_right he_real hlogNP_pos.le
          rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hlogNP_pos)] at h1
          nlinarith only [h1, hlogNP_le, hκ_le1, hlogX_pos]
        have hexp := Real.exp_le_exp.mpr hprod_log
        rw [mul_comm (e : ℝ), ← Real.rpow_def_of_pos (by linarith only [hNP_ge2]), Real.rpow_natCast] at hexp
        rw [mul_comm ((d : ℝ) + 2), ← Real.rpow_def_of_pos (by linarith only [hX3])] at hexp
        exact hexp
      exact hE_le.trans (hsieve_extra P hP e he hPe_norm x₀)
    · rw [Finset.not_nonempty_iff_eq_empty] at hEne
      rw [hEne, Finset.card_empty, Nat.cast_zero]
      exact div_nonneg (mul_nonneg (mul_nonneg h1ε_pos.le (Nat.cast_nonneg _)) hΩ_pos.le)
        (pow_nonneg (Nat.cast_nonneg _) e)
  have hfilt_eq : S₁_OK.filter (fun x : 𝓞 K =>
        ¬ (∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - ⟨z, hzK⟩)) : ℝ) *
          Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤ κ * Real.log X)) =
      S₁_OK.filter (fun x : 𝓞 K => κ * Real.log X <
        ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - ⟨z, hzK⟩)) : ℝ) *
          Real.log (Ideal.absNorm P.asIdeal : ℝ)) := by
    apply Finset.filter_congr
    intro x _
    exact not_le
  rw [hfilt_eq]
  have hB_sieve_nn : 0 ≤ (1 + ε) * (𝒜_box.card : ℝ) * Ω :=
    mul_nonneg (mul_nonneg h1ε_pos.le (Nat.cast_nonneg _)) hΩ_pos.le
  have hmarkov := markov_truncated_val_sum K κ X ((1 + ε) * (𝒜_box.card : ℝ) * Ω)
    hκ (by linarith only [hX3]) hB_sieve_nn ⟨z, hzK⟩ 𝒟 S₁_OK h3b_sieve
  have hδ_term : C_K * δ / κ ≤ c₁ / (32 * (1 + ε) * (5 * C_A) ^ d) := by
    have hden1 : (0 : ℝ) < 32 * (1 + ε) * (5 * C_A) ^ d * C_K :=
      mul_pos (mul_pos (mul_pos (by norm_num) h1ε_pos) h5CA_pos) hCK
    have hden2 : (0 : ℝ) < 32 * (1 + ε) * (5 * C_A) ^ d :=
      mul_pos (mul_pos (by norm_num) h1ε_pos) h5CA_pos
    calc C_K * δ / κ
        ≤ C_K * (c₁ * κ / (32 * (1 + ε) * (5 * C_A) ^ d * C_K)) / κ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_bd hCK.le) hκ.le
      _ = c₁ / (32 * (1 + ε) * (5 * C_A) ^ d) := by
          rw [← mul_div_assoc, div_div, div_eq_div_iff (mul_ne_zero hden1.ne' hκ.ne') hden2.ne']
          ring
  have hCK_term : C_K / (κ * Real.log X) ≤ c₁ / (64 * (1 + ε) * (5 * C_A) ^ d) := by
    have hlog_ge : 64 * (1 + ε) * (5 * C_A) ^ d * C_K / (c₁ * κ) ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX_a
      rwa [Real.log_exp] at this
    have hden1 : (0 : ℝ) < κ * Real.log X := mul_pos hκ hlogX_pos
    have hden2 : (0 : ℝ) < 64 * (1 + ε) * (5 * C_A) ^ d :=
      mul_pos (mul_pos (by norm_num) h1ε_pos) h5CA_pos
    rw [div_le_div_iff₀ hden1 hden2]
    have hmul := (div_le_iff₀ (mul_pos hc₁ hκ)).mp hlog_ge
    nlinarith only [hmul]
  have hXδ_term : 2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X) / (κ * Real.log X) ≤
      c₁ / (64 * (1 + ε) * (5 * C_A) ^ d) := by
    have hlog2X : Real.log (2 * X) ≤ 2 * Real.log X := by
      have : 2 * X ≤ X ^ 2 := by nlinarith only [hX3]
      have := Real.log_le_log (by linarith only [hX3]) this
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hbase_pos : (0 : ℝ) < 256 * (d : ℝ) * (1 + ε) * (5 * C_A) ^ d / (c₁ * κ) :=
      div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hd_real) h1ε_pos) h5CA_pos) (mul_pos hc₁ hκ)
    have hXδ_ge : 256 * (d : ℝ) * (1 + ε) * (5 * C_A) ^ d / (c₁ * κ) ≤ X ^ δ := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hX_b hδ.le
      rw [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at h
      exact h
    have hXδ_inv : X ^ (-δ) ≤ c₁ * κ / (256 * (d : ℝ) * (1 + ε) * (5 * C_A) ^ d) := by
      rw [Real.rpow_neg (by linarith only [hX3])]
      have := inv_anti₀ hbase_pos hXδ_ge
      rwa [inv_div] at this
    have hXneg_nn : 0 ≤ X ^ (-δ) := Real.rpow_nonneg (by linarith only [hX3]) _
    have hden1 : (0 : ℝ) < 256 * (d : ℝ) * (1 + ε) * (5 * C_A) ^ d :=
      mul_pos (mul_pos (mul_pos (by norm_num) hd_real) h1ε_pos) h5CA_pos
    have hden2 : (0 : ℝ) < 64 * (1 + ε) * (5 * C_A) ^ d :=
      mul_pos (mul_pos (by norm_num) h1ε_pos) h5CA_pos
    calc 2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X) / (κ * Real.log X)
        ≤ 2 * (d : ℝ) * X ^ (-δ) * (2 * Real.log X) / (κ * Real.log X) := by
          apply div_le_div_of_nonneg_right _ (mul_pos hκ hlogX_pos).le
          exact mul_le_mul_of_nonneg_left hlog2X (mul_nonneg (mul_nonneg (by norm_num) hd_real.le) hXneg_nn)
      _ = 4 * (d : ℝ) * X ^ (-δ) / κ := by
          rw [div_eq_div_iff (mul_ne_zero hκ.ne' hlogX_pos.ne') hκ.ne']; ring
      _ ≤ 4 * (d : ℝ) * (c₁ * κ / (256 * (d : ℝ) * (1 + ε) * (5 * C_A) ^ d)) / κ := by
          apply div_le_div_of_nonneg_right _ hκ.le
          exact mul_le_mul_of_nonneg_left hXδ_inv (mul_nonneg (by norm_num) hd_real.le)
      _ = c₁ / (64 * (1 + ε) * (5 * C_A) ^ d) := by
          rw [← mul_div_assoc, div_div, div_eq_div_iff (mul_ne_zero hden1.ne' hκ.ne') hden2.ne']
          ring
  have hfrac_le : (C_K * (δ * Real.log X + 1) +
        2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X)) / (κ * Real.log X) ≤
      c₁ / (16 * (1 + ε) * (5 * C_A) ^ d) := by
    have hsplit1 : C_K * (δ * Real.log X + 1) / (κ * Real.log X) =
        C_K * δ / κ + C_K / (κ * Real.log X) := by
      rw [mul_add, add_div, mul_one]
      congr 1
      rw [div_eq_div_iff (mul_ne_zero hκ.ne' hlogX_pos.ne') hκ.ne']
      ring
    have hsplit : (C_K * (δ * Real.log X + 1) +
          2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X)) / (κ * Real.log X) =
        C_K * δ / κ + C_K / (κ * Real.log X) +
          2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X) / (κ * Real.log X) := by
      rw [add_div, hsplit1]
    rw [hsplit]
    have hsum_c : c₁ / (32 * (1 + ε) * (5 * C_A) ^ d) +
        c₁ / (64 * (1 + ε) * (5 * C_A) ^ d) +
        c₁ / (64 * (1 + ε) * (5 * C_A) ^ d) =
        c₁ / (16 * (1 + ε) * (5 * C_A) ^ d) := by
      simp only [mul_assoc, div_mul_eq_div_div]
      ring
    linarith only [hδ_term, hCK_term, hXδ_term, hsum_c]
  have hrhs_nn : 0 ≤ (C_K * (δ * Real.log X + 1) +
        2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X)) / (κ * Real.log X) := by
    have h1 : 0 ≤ C_K * (δ * Real.log X + 1) :=
      mul_nonneg hCK.le (add_nonneg (mul_nonneg hδ.le hlogX_pos.le) zero_le_one)
    have h2 : 0 ≤ 2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_real.le) (Real.rpow_nonneg (by linarith only [hX3]) _))
        (Real.log_pos (by linarith only [hX3])).le
    exact div_nonneg (add_nonneg h1 h2) (mul_pos hκ hlogX_pos).le
  have hden16 : (0 : ℝ) < 16 * (1 + ε) * (5 * C_A) ^ d :=
    mul_pos (mul_pos (by norm_num) h1ε_pos) h5CA_pos
  have hUΩ_nn : 0 ≤ (U_box.card : ℝ) * Ω := mul_nonneg (Nat.cast_nonneg _) hΩ_pos.le
  calc ((S₁_OK.filter (fun x : 𝓞 K => κ * Real.log X <
          ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - ⟨z, hzK⟩)) : ℝ) *
            Real.log (Ideal.absNorm P.asIdeal : ℝ))).card : ℝ)
      ≤ ((1 + ε) * (𝒜_box.card : ℝ) * Ω / (κ * Real.log X)) *
          (C_K * (δ * Real.log X + 1) + 2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X)) :=
        hmarkov.trans (mul_le_mul_of_nonneg_left hsum_bd (div_nonneg hB_sieve_nn (mul_pos hκ hlogX_pos).le))
    _ = (1 + ε) * (𝒜_box.card : ℝ) * Ω *
          ((C_K * (δ * Real.log X + 1) + 2 * (d : ℝ) * X ^ (-δ) * Real.log (2 * X)) /
            (κ * Real.log X)) := by ring
    _ ≤ (1 + ε) * ((5 * C_A) ^ d * (n : ℝ)) * Ω *
          (c₁ / (16 * (1 + ε) * (5 * C_A) ^ d)) := by
        refine mul_le_mul ?_ hfrac_le hrhs_nn
          (mul_nonneg (mul_nonneg h1ε_pos.le (mul_nonneg h5CA_pos.le (Nat.cast_nonneg _))) hΩ_pos.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h𝒜_card_le h1ε_pos.le) hΩ_pos.le
    _ = (c₁ * (n : ℝ)) * Ω / 16 := by
        rw [← mul_div_assoc, div_eq_div_iff hden16.ne' (by norm_num)]
        ring
    _ ≤ (U_box.card : ℝ) * Ω / 16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hU_card_ge hΩ_pos.le) (by norm_num)
    _ ≤ (U_box.card : ℝ) * Ω / 8 := by linarith only [hUΩ_nn]

private lemma tail_step4_finish
    (C c₁ c_Ω : ℝ) (C_alloc n : ℕ) (X Ω : ℝ)
    (hC : 1 ≤ C) (hc₁ : 0 < c₁) (hcΩ : 0 < c_Ω) (hn14 : 14 ≤ n) (hX3 : 3 ≤ X)
    (hX_4c : Real.exp ((4 * (C_alloc : ℝ) * C / (c₁ * c_Ω) + 1) ^ 2) ≤ X)
    (hΩ_lo : c_Ω * Real.sqrt (Real.log X / Real.log (2 * (n : ℝ))) ≤ Ω)
    (U_card S_card D_val : ℕ)
    (hU_card_ge : c₁ * (n : ℝ) ≤ (U_card : ℝ))
    (hS_lower_U : (U_card : ℝ) * Ω / 4 ≤ (S_card : ℝ))
    (hS_upper_D : (S_card : ℝ) ≤ (C_alloc : ℝ) * (D_val : ℝ))
    (hD_bound : (D_val : ℝ) ≤ C * (n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ)))) :
    False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) :=
    lt_of_lt_of_le (Real.exp_pos 1) (log_two_mul_ge_exp_one hn14)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith only [hX3])
  have hS_lower : (c₁ / 4) * c_Ω * Real.sqrt (Real.log X) *
      ((n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ)))) ≤ (S_card : ℝ) := by
    have hsqrt_div : Real.sqrt (Real.log X / Real.log (2 * (n : ℝ))) =
        Real.sqrt (Real.log X) / Real.sqrt (Real.log (2 * (n : ℝ))) :=
      Real.sqrt_div hlogX_pos.le _
    calc (c₁ / 4) * c_Ω * Real.sqrt (Real.log X) * ((n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ))))
        = (c₁ * (n : ℝ)) * (c_Ω * Real.sqrt (Real.log X / Real.log (2 * (n : ℝ)))) / 4 := by
          rw [hsqrt_div]; ring
      _ ≤ (U_card : ℝ) * Ω / 4 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul hU_card_ge hΩ_lo
            (mul_nonneg hcΩ.le (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ (S_card : ℝ) := hS_lower_U
  have hD_upper : (S_card : ℝ) ≤ (C_alloc : ℝ) * C * ((n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ)))) := by
    calc (S_card : ℝ) ≤ (C_alloc : ℝ) * (D_val : ℝ) := hS_upper_D
      _ ≤ (C_alloc : ℝ) * (C * (n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hD_bound (Nat.cast_nonneg _)
      _ = (C_alloc : ℝ) * C * ((n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ)))) := by ring
  have hfactor_pos : 0 < (n : ℝ) / Real.sqrt (Real.log (2 * (n : ℝ))) :=
    div_pos hn_pos (Real.sqrt_pos.mpr hlog2n_pos)
  have hcancel : (c₁ / 4) * c_Ω * Real.sqrt (Real.log X) ≤ (C_alloc : ℝ) * C :=
    le_of_mul_le_mul_right (hS_lower.trans hD_upper) hfactor_pos
  have hlogX_ge : (4 * (C_alloc : ℝ) * C / (c₁ * c_Ω) + 1) ^ 2 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX_4c
    rwa [Real.log_exp] at this
  have hsqrtX_ge : 4 * (C_alloc : ℝ) * C / (c₁ * c_Ω) + 1 ≤ Real.sqrt (Real.log X) := by
    have harg_nn : 0 ≤ 4 * (C_alloc : ℝ) * C / (c₁ * c_Ω) + 1 :=
      add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (by linarith only [hC]))
        (mul_pos hc₁ hcΩ).le) zero_le_one
    have := Real.sqrt_le_sqrt hlogX_ge
    rwa [Real.sqrt_sq harg_nn] at this
  have hstrict : (C_alloc : ℝ) * C < (c₁ / 4) * c_Ω * Real.sqrt (Real.log X) := by
    have hcΩ4_pos : 0 < (c₁ / 4) * c_Ω := mul_pos (div_pos hc₁ (by norm_num)) hcΩ
    have h1 := mul_le_mul_of_nonneg_left hsqrtX_ge hcΩ4_pos.le
    have h2 : (c₁ / 4) * c_Ω * (4 * (C_alloc : ℝ) * C / (c₁ * c_Ω) + 1) =
        (C_alloc : ℝ) * C + (c₁ / 4) * c_Ω := by
      rw [mul_add, mul_one]
      congr 1
      rw [← mul_div_assoc, div_eq_iff (mul_ne_zero hc₁.ne' hcΩ.ne')]
      ring
    linarith only [h1, h2, hcΩ4_pos]
  linarith only [hcancel, hstrict]

private lemma tail_contradiction_core
    (C : ℝ) (hC : 1 ≤ C)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (c₁ M' : ℝ) (hc₁ : 0 < c₁) (hM'1 : 1 ≤ M')
    (J C_A c_U C_m C_M ε ε' C_slab r c_lo c_hi C_K κ δ η c_Ω : ℝ)
    (C_alloc : ℕ)
    (hJ1 : 1 ≤ J) (hCA1 : 1 ≤ C_A) (hcU : 0 < c_U)
    (hcU_eq : c_U = c₁ / (5 * C_A) ^ Module.finrank ℚ K)
    (hε : 0 < ε) (hε' : 0 < ε') (hsmall_ε : 3 * ε + (1 + ε) * ε' ≤ c_U / 4)
    (hCslab : 0 < C_slab) (hr_pos : 0 < r) (hr_le1 : r ≤ 1)
    (hr_bd : r ≤ c₁ / (16 * (Module.finrank ℚ K : ℝ) * (1 + ε) * C_slab))
    (hclo : 0 < c_lo) (hclo_half : c_lo ≤ 1 / 2) (hclo_r : c_lo ≤ r / (2 * M'))
    (hc_hi : c_hi = 3 * M')
    (hCK : 0 < C_K) (hκ : 0 < κ) (hκ_eq : κ = 1 / (4 * (Module.finrank ℚ K : ℝ))) (hκ_le1 : κ ≤ 1)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hδ_bd : δ ≤ c₁ * κ / (32 * (1 + ε) * (5 * C_A) ^ Module.finrank ℚ K * C_K))
    (hη : 0 < η) (hη_le1 : η ≤ 1) (hcΩ : 0 < c_Ω)
    (hcΩ_eq : c_Ω = Real.sqrt δ * Real.exp (-(2 * C_m + 2 * C_M)))
    (P : Finset ℂ) (X : ℝ) (useSecond : Bool)
    (hn14 : 14 ≤ P.card) (hX3 : 3 ≤ X) (hDB : DistBound C P)
    (hcore' : c₁ * (P.card : ℝ) ≤ ((coreIntSet K ω M' P).ncard : ℝ))
    (h2dX : (2 : ℝ) ^ Module.finrank ℚ K ≤ X)
    (hX_4δ : (4 : ℝ) ^ (1 / δ) ≤ X)
    (hX_3a : Real.exp (64 * (1 + ε) * (5 * C_A) ^ Module.finrank ℚ K * C_K / (c₁ * κ)) ≤ X)
    (hX_3b : (256 * (Module.finrank ℚ K : ℝ) * (1 + ε) * (5 * C_A) ^ Module.finrank ℚ K / (c₁ * κ)) ^ (1 / δ) ≤ X)
    (hX_4c : Real.exp ((4 * (C_alloc : ℝ) * C / (c₁ * c_Ω) + 1) ^ 2) ≤ X)
    (hn_sreq : ⌈(4 / r) ^ Module.finrank ℚ K⌉₊ ≤ P.card)
    (hn_ereq : ⌈(J * Real.sqrt ((2 : ℝ) ^ η / η)) ^ (2 / η)⌉₊ ≤ P.card)
    (hCA : ∀ B : ℝ, 1 ≤ B → ∀ x : 𝓞 K, (∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤ M' * B) →
      ∀ i : Fin (Module.finrank ℚ K), |((basisOK K).repr x i : ℝ)| ≤ C_A * B)
    (hP52 : ∀ z ∈ P, z ∈ K ∧
      (denomQ K ω z : ℝ) * heightH K ω P.card z ≤ J * Real.sqrt (Real.log (2 * (P.card : ℝ))))
    (hMert_at : 4 ≤ X ^ δ → X ^ δ ≤ (P.card : ℝ) ^ η →
      ∀ T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))),
        (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
          X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ (P.card : ℝ) ^ η) →
        (∀ Y : ℝ, X ^ δ ≤ Y →
          ∑ p ∈ T.filter (fun p =>
            Y < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ C_M) ∧
        (∀ j : ℕ,
          ∑ p ∈ T.filter (fun p =>
            (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log P.card) < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
            Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log P.card)),
            (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ C_M) ∧
        (∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤ (Real.log (2 * (P.card : ℝ))) ^ C_M) ∧
        (∀ u : HeightOneSpectrum (𝓞 (realSubfield K)) → ℝ,
          (∀ p ∈ T, 0 ≤ u p ∧ u p ≤ (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) →
          (∏ p ∈ T, (1 - u p))⁻¹ ≤ (Real.log (2 * (P.card : ℝ))) ^ C_M) ∧
        (Real.sqrt δ * Real.exp (-(2 * C_m + 2 * C_M)) *
            Real.sqrt (Real.log X / Real.log (2 * (P.card : ℝ))) ≤
          ∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹)))
    (hstep1_at : X ≤ J * Real.sqrt (Real.log (2 * P.card)) →
      ∀ (Q₀ : ℕ), 1 ≤ Q₀ → (Q₀ : ℝ) < 2 * X →
      ∀ (Z : Finset ℂ), Z.Nonempty →
      ∀ (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K)))),
        (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
          X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) ∧
          (Ideal.absNorm p.asIdeal : ℝ) ≤ (P.card : ℝ) ^ η ∧
          (Q₀ : 𝓞 (realSubfield K)) ∉ p.asIdeal) →
        (∀ Y : ℝ, X ^ δ ≤ Y →
          ∑ p ∈ T.filter (fun p =>
            Y < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ C_M) →
        (∀ z ∈ Z, z ∈ K ∧ denomQ K ω z = Q₀ ∧ (Q₀ : ℝ) * heightH K ω P.card z < 2 * X) →
        Set.InjOn (if useSecond then coord₂ ω else coord₁ ω) (↑Z : Set ℂ) →
        Real.sqrt (P.card : ℝ) / X ^ 4 ≤ (Z.card : ℝ) →
        (∑ z ∈ Z, ∑ z' ∈ Z,
          Real.exp (2 * ∑ p ∈ T,
            sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
              (Ideal.absNorm p.asIdeal : ℝ))) / ((Z.card : ℝ) ^ 2) ≤ 1 + ε')
    (hsieve_box_at : X ≤ J * Real.sqrt (Real.log (2 * P.card)) →
      ∀ (a : Fin (Module.finrank ℚ K) → ℤ) (L : Fin (Module.finrank ℚ K) → ℕ),
        (∀ i, 1 * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ (L i : ℝ)) →
      ∀ (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
        (side₁ side₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
        (r₁ r₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → 𝓞 K)
        (I_extra : Ideal (𝓞 K)) (x₀ : 𝓞 K),
        (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
          3 ≤ Ideal.absNorm p.asIdeal ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ (P.card : ℝ) ^ η) →
        (∀ j : ℕ,
          ∑ p ∈ T.filter (fun p =>
            (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log P.card) < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
            Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log P.card)),
            (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ C_M) →
        (∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤ (Real.log (2 * P.card)) ^ C_M) →
        ((∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)))⁻¹ ≤
          (Real.log (2 * P.card)) ^ C_M) →
        I_extra ≠ ⊥ →
        (Ideal.absNorm I_extra : ℝ) ≤ X ^ ((Module.finrank ℚ K : ℝ) + 2) →
        (∀ p ∈ T, IsCoprime I_extra (p.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K)))) →
        (let vol : ℝ := ∏ i : Fin (Module.finrank ℚ K), (L i : ℝ)
         let Ω_star : ℝ := ∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p))
         let main : ℝ := vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * Ω_star
         let surv := (intBox a L).filter (fun v =>
           (boxElemOK K v - x₀) ∈ I_extra ∧
           ∀ p ∈ T, ¬ localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v))
         |(surv.card : ℝ) - main| ≤ ε * main))
    (hsieve_slab_at : X ≤ J * Real.sqrt (Real.log (2 * P.card)) →
      ∀ (a : Fin (Module.finrank ℚ K) → ℤ) (L : Fin (Module.finrank ℚ K) → ℕ),
        (∀ i, (r / 2) * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ (L i : ℝ)) →
      ∀ (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
        (side₁ side₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
        (r₁ r₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → 𝓞 K)
        (I_extra : Ideal (𝓞 K)) (x₀ : 𝓞 K),
        (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
          3 ≤ Ideal.absNorm p.asIdeal ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ (P.card : ℝ) ^ η) →
        (∀ j : ℕ,
          ∑ p ∈ T.filter (fun p =>
            (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log P.card) < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
            Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log P.card)),
            (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ C_M) →
        (∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤ (Real.log (2 * P.card)) ^ C_M) →
        ((∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)))⁻¹ ≤
          (Real.log (2 * P.card)) ^ C_M) →
        I_extra ≠ ⊥ →
        (Ideal.absNorm I_extra : ℝ) ≤ X ^ ((Module.finrank ℚ K : ℝ) + 2) →
        (∀ p ∈ T, IsCoprime I_extra (p.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K)))) →
        (let vol : ℝ := ∏ i : Fin (Module.finrank ℚ K), (L i : ℝ)
         let Ω_star : ℝ := ∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p))
         let main : ℝ := vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * Ω_star
         let surv := (intBox a L).filter (fun v =>
           (boxElemOK K v - x₀) ∈ I_extra ∧
           ∀ p ∈ T, ¬ localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v))
         |(surv.card : ℝ) - main| ≤ ε * main))
    (hslab_at : ∀ B : ℝ, 2 / r ≤ B → ∀ (σ : K →+* ℂ) (w : ℂ),
      ∃ 𝒞 : Finset ((Fin (Module.finrank ℚ K) → ℤ) × (Fin (Module.finrank ℚ K) → ℕ)),
        (∀ b ∈ 𝒞, ∀ i, ⌊r * B⌋₊ ≤ b.2 i ∧ (b.2 i : ℝ) ≤ 2 * r * B) ∧
        (∑ b ∈ 𝒞, (∏ i : Fin (Module.finrank ℚ K), (b.2 i : ℝ))) ≤
          C_slab * r * B ^ Module.finrank ℚ K ∧
        (∀ v ∈ intBox (fun _ => -(⌈C_A * B⌉₊ : ℤ)) (fun _ => 2 * ⌈C_A * B⌉₊ + 1),
          ‖σ (boxElemOK K v : K) - w‖ < r * B → ∃ b ∈ 𝒞, v ∈ intBox b.1 b.2))
    (hsumK_at : ∀ (Q₀ : ℕ), 1 ≤ Q₀ → (Q₀ : ℝ) < 2 * X →
      ∀ (𝒟 : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ P ∈ 𝒟, (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ δ ∨ (Q₀ : 𝓞 K) ∈ P.asIdeal) →
        ∑ P ∈ 𝒟, Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
          C_K * (δ * Real.log X + 1) + 2 * (Module.finrank ℚ K : ℝ) * X ^ (-δ) * Real.log (2 * X))
    (hstep4_at : X ≤ J * Real.sqrt (Real.log (2 * P.card)) →
      ∀ (z : ℂ) (hzP : z ∈ P) (hzK : z ∈ K),
        X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z →
        (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X →
      ∀ (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
        (side : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
        (𝒟 : Finset (HeightOneSpectrum (𝓞 K)))
        (S : Finset ℂ),
        (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
          (Ideal.absNorm p.asIdeal : ℝ) ≤ (P.card : ℝ) ^ η) →
        (∀ p ∈ TauCeti.primesLE (realSubfield K) ((P.card : ℝ) ^ η),
          IsSplitPrime (realSubfield K) K p → p ∉ T →
          splitPrime₀ K p ∈ 𝒟 ∧ splitPrime₁ K hconj p ∈ 𝒟) →
        S ⊆ P →
        (∀ x ∈ S, ∃ hxK : x ∈ K,
          x ∈ coreIntSet K ω M' P ∧
          (let B := (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
           (∀ σ : K →+* ℂ,
             c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ ‖σ (⟨x, hxK⟩ - ⟨z, hzK⟩)‖ ∧
             ‖σ (⟨x, hxK⟩ - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖) ∧
           (∀ p ∈ T,
             ordP (splitPrimeSide K hconj p (side p)) (⟨x, hxK⟩ - ⟨z, hzK⟩) = 0) ∧
           (∑ Q ∈ 𝒟, (max (0 : ℤ) (ordP Q (⟨x, hxK⟩ - ⟨z, hzK⟩)) : ℝ) *
               Real.log (Ideal.absNorm Q.asIdeal : ℝ) ≤
             (1 / (4 * (Module.finrank ℚ K : ℝ))) * Real.log X))) →
        (S.card : ℝ) ≤ (C_alloc : ℝ) * (D P : ℝ))
    (hgt : Real.sqrt (P.card : ℝ) / X ^ 2 <
      (((P.filter (fun z => X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z ∧
        (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X)).image
          (if useSecond then coord₂ ω else coord₁ ω)).card : ℝ)) :
    False := by
  let F := realSubfield K
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := finrank_pos_K K
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdeg : Module.finrank F K = 2 := finrank_realSubfield_K K hconj ω hωK hωim
  set n : ℕ := P.card
  -- Pigeonhole on Q₀
  have hPK : ∀ z ∈ P, z ∈ K := fun z hz => (hP52 z hz).1
  obtain ⟨Q₀, Z, hQ₀1, hQ₀lt, hZne, hZsub, hZspec, hZinj, hZcard⟩ :=
    exists_common_denomQ K ω P hPK X hX3 (if useSecond then coord₂ ω else coord₁ ω) hgt
  have hX_le_J : X ≤ J * Real.sqrt (Real.log (2 * (n : ℝ))) := by
    rcases hZne with ⟨z0, hz0⟩
    have hz0s := Finset.mem_filter.mp (hZsub hz0)
    have h1 := (hP52 z0 hz0s.1).2
    linarith only [hz0s.2.1, h1]
  have hXδ_ge4 : 4 ≤ X ^ δ := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hX_4δ hδ.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one] at h2
    exact h2
  have hXδ_le_nη : X ^ δ ≤ (n : ℝ) ^ η :=
    tail_X_rpow_le_n_rpow X J δ η n (by linarith only [hX3]) hJ1 (by linarith only [hδ_le]) hη
      (by omega) hX_le_J hn_ereq
  -- Define T and apply Mertens + Step 1
  let T : Finset (HeightOneSpectrum (𝓞 F)) :=
    (TauCeti.primesLE F ((n : ℝ) ^ η)).filter (fun p =>
      IsSplitPrime F K p ∧ X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) ∧
      (Q₀ : 𝓞 F) ∉ p.asIdeal)
  have hT_basic : ∀ p ∈ T, IsSplitPrime F K p ∧
      X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    exact ⟨h1.2.1, h1.2.2.1, (mem_primesLE_iff F ((n : ℝ) ^ η) p).mp h1.1⟩
  have hT_q4 : ∀ p ∈ T, 4 < (Ideal.absNorm p.asIdeal : ℝ) :=
    fun p hp => lt_of_le_of_lt hXδ_ge4 (hT_basic p hp).2.1
  have hT_sieve : ∀ p ∈ T, IsSplitPrime F K p ∧
      3 ≤ Ideal.absNorm p.asIdeal ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η := by
    intro p hp
    have hb := hT_basic p hp
    have hq4 := hT_q4 p hp
    refine ⟨hb.1, ?_, hb.2.2⟩
    have : (3 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by linarith only [hq4]
    exact_mod_cast this
  obtain ⟨hMert1, hMert2, hMert3, hMert4, hMert5⟩ := hMert_at hXδ_ge4 hXδ_le_nη T hT_basic
  have hstep1_bound := hstep1_at hX_le_J Q₀ hQ₀1 hQ₀lt Z hZne T
    (fun p hp => ⟨(hT_basic p hp).1, (hT_basic p hp).2.1, (hT_basic p hp).2.2,
      (Finset.mem_filter.mp hp).2.2.2⟩)
    hMert1 hZspec hZinj hZcard
  -- Box setup
  let B : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let N_A : ℕ := ⌈C_A * B⌉₊
  let a_box : Fin d → ℤ := fun _ => -(N_A : ℤ)
  let L_box : Fin d → ℕ := fun _ => 2 * N_A + 1
  let 𝒜_box : Finset (Fin d → ℤ) := intBox a_box L_box
  let U_box : Finset (Fin d → ℤ) :=
    𝒜_box.filter (fun v => ((boxElemOK K v : K) : ℂ) ∈ coreIntSet K ω M' P)
  obtain ⟨hB1, hB_pow, _h𝒜_card, h𝒜_ne, hL_box_ge, h𝒜_card_le, hU_card_ge, hden_U⟩ :=
    tail_box_setup K ω M' C_A c₁ c_U hCA1 hc₁ hcU_eq hCA P (by omega) hcore'
  have hB1' : 1 ≤ B := hB1
  have hB_pow' : B ^ d = (n : ℝ) := hB_pow
  have h𝒜_card_le' : (𝒜_box.card : ℝ) ≤ (5 * C_A) ^ d * (n : ℝ) := h𝒜_card_le
  have hU_card_ge' : c₁ * (n : ℝ) ≤ (U_box.card : ℝ) := hU_card_ge
  have hden_U' : c_U * (𝒜_box.card : ℝ) ≤ (U_box.card : ℝ) := hden_U
  let Ω : ℝ := ∏ p ∈ T, (1 - (Ideal.absNorm p.asIdeal : ℝ)⁻¹)
  have hΩ_pos : 0 < Ω := by
    refine Finset.prod_pos fun p hp => ?_
    have hq4 := hT_q4 p hp
    have : (Ideal.absNorm p.asIdeal : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith only [hq4]
    linarith only [this]
  have htop_ne_bot : (⊤ : Ideal (𝓞 K)) ≠ ⊥ := by
    intro h
    have h1 : (1 : 𝓞 K) ∈ (⊥ : Ideal (𝓞 K)) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have htop_norm : (Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℝ) ≤ X ^ ((d : ℝ) + 2) := by
    rw [← Ideal.one_eq_top, map_one, Nat.cast_one]
    exact Real.one_le_rpow (by linarith only [hX3]) (by linarith only [hd_real])
  have htop_cop : ∀ p ∈ T, IsCoprime (⊤ : Ideal (𝓞 K))
      (p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))) :=
    fun _ _ => ⟨1, 1, by rw [one_mul, one_mul, Submodule.add_eq_sup, top_sup_eq, Ideal.one_eq_top]⟩
  have hsieve_top : ∀ (side₁ side₂ : HeightOneSpectrum (𝓞 F) → Bool)
      (r₁ r₂ : HeightOneSpectrum (𝓞 F) → 𝓞 K),
      let Ω_star : ℝ := ∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p))
      let main : ℝ := (𝒜_box.card : ℝ) * Ω_star
      let surv := 𝒜_box.filter (fun v =>
        ∀ p ∈ T, ¬ localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v))
      |(surv.card : ℝ) - main| ≤ ε * main := by
    intro side₁ side₂ r₁ r₂
    have hs := hsieve_box_at hX_le_J a_box L_box hL_box_ge
      T side₁ side₂ r₁ r₂ ⊤ 0 hT_sieve hMert2 hMert3
      (hMert4 _ fun p hp => localBadProb_bounds K hconj p (hT_q4 p hp) _ _ _ _)
      htop_ne_bot htop_norm htop_cop
    have hvol : (∏ i : Fin (Module.finrank ℚ K), (L_box i : ℝ)) = (𝒜_box.card : ℝ) := by
      have hcard : 𝒜_box.card = ∏ i : Fin (Module.finrank ℚ K), L_box i := card_intBox a_box L_box
      rw [hcard, Nat.cast_prod]
    have hfilt : (intBox a_box L_box).filter (fun v => (boxElemOK K v - 0) ∈ (⊤ : Ideal (𝓞 K)) ∧
        ∀ p ∈ T, ¬ localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v)) =
        𝒜_box.filter (fun v =>
          ∀ p ∈ T, ¬ localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v)) := by
      apply Finset.filter_congr
      intro v _
      exact ⟨fun h => h.2, fun h => ⟨Submodule.mem_top, h⟩⟩
    dsimp only at hs ⊢
    rw [hfilt, hvol, ← Ideal.one_eq_top, map_one, Nat.cast_one, inv_one, mul_one] at hs
    exact hs
  -- Step 2: good pin z ∈ Z
  obtain ⟨z, hzZ, hS0_card⟩ :=
    tail_step2_good_pin K hconj Q₀ Z hZne T hT_q4 𝒜_box U_box (Finset.filter_subset _ _) h𝒜_ne
      c_U ε ε' hcU hε hε' hden_U' hsmall_ε hstep1_bound hsieve_top
  have hzP : z ∈ P := (Finset.mem_filter.mp (hZsub hzZ)).1
  have hzK : z ∈ K := (hZspec z hzZ).1
  have hzQ₀ : denomQ K ω z = Q₀ := (hZspec z hzZ).2.1
  have hzSlice := (Finset.mem_filter.mp (hZsub hzZ)).2
  let S₀ : Finset (Fin d → ℤ) := U_box.filter (survZAt K hconj Q₀ Z T z)
  have hS0_card' : (U_box.card : ℝ) * Ω / 2 ≤ (S₀.card : ℝ) := hS0_card
  let side_z : HeightOneSpectrum (𝓞 F) → Bool :=
    fun p => chosenSide Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z
  let rep_z : HeightOneSpectrum (𝓞 F) → 𝓞 K :=
    fun p => Quotient.out (resModP K Q₀ (splitPrimeSide K hconj p (side_z p)) z)
  -- Step 3(a): Archimedean discard
  let goodArch : (Fin d → ℤ) → Prop := fun v =>
    ∀ σ : K →+* ℂ,
      c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ ∧
      ‖σ ((boxElemOK K v : K) - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖
  let S₁ : Finset (Fin d → ℤ) := S₀.filter goodArch
  have hrB_ge4 : 4 ≤ r * B := by
    have hceil : (4 / r) ^ d ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn_sreq)
    rw [← hB_pow'] at hceil
    have h4r : 4 / r ≤ B :=
      (pow_le_pow_iff_left₀ (div_nonneg (by norm_num) hr_pos.le) (le_trans zero_le_one hB1') hd_pos.ne').mp hceil
    rw [mul_comm]
    exact (div_le_iff₀ hr_pos).mp h4r
  have h2r_le_B : 2 / r ≤ B := by
    rw [div_le_iff₀ hr_pos, mul_comm]
    linarith only [hrB_ge4]
  have hsieve_subbox : ∀ (a : Fin d → ℤ) (L : Fin d → ℕ),
      (∀ i : Fin d, (r / 2) * B ≤ (L i : ℝ)) →
      (((intBox a L).filter (survZAt K hconj Q₀ Z T z)).card : ℝ) ≤
        (1 + ε) * (∏ i : Fin d, (L i : ℝ)) * Ω := by
    intro a L hL_ge
    have hs := hsieve_slab_at hX_le_J a L hL_ge
      T side_z side_z rep_z rep_z ⊤ 0 hT_sieve hMert2 hMert3
      (hMert4 _ fun p hp => localBadProb_bounds K hconj p (hT_q4 p hp) _ _ _ _)
      htop_ne_bot htop_norm htop_cop
    have hΩeq : (∏ p ∈ T, (1 - localBadProb K hconj p (side_z p) (side_z p) (rep_z p) (rep_z p))) = Ω :=
      Finset.prod_congr rfl fun p _ => by rw [localBadProb_self]
    have hfilt : (intBox a L).filter (fun v => (boxElemOK K v - 0) ∈ (⊤ : Ideal (𝓞 K)) ∧
        ∀ p ∈ T, ¬ localBadAt K hconj p (side_z p) (side_z p) (rep_z p) (rep_z p) (boxElemOK K v)) =
        (intBox a L).filter (survZAt K hconj Q₀ Z T z) := by
      apply Finset.filter_congr
      intro v _
      exact ⟨fun h => h.2, fun h => ⟨Submodule.mem_top, h⟩⟩
    dsimp only at hs
    rw [hfilt, hΩeq, ← Ideal.one_eq_top, map_one, Nat.cast_one, inv_one, mul_one] at hs
    have hhi : (((intBox a L).filter (survZAt K hconj Q₀ Z T z)).card : ℝ) -
        (∏ i : Fin d, (L i : ℝ)) * Ω ≤ ε * ((∏ i : Fin d, (L i : ℝ)) * Ω) := (abs_le.mp hs).2
    calc (((intBox a L).filter (survZAt K hconj Q₀ Z T z)).card : ℝ)
        ≤ (1 + ε) * ((∏ i : Fin d, (L i : ℝ)) * Ω) := by linarith only [hhi]
      _ = (1 + ε) * (∏ i : Fin d, (L i : ℝ)) * Ω := by ring
  have hS0_prop : ∀ v ∈ S₀,
      v ∈ intBox (fun _ => -(⌈C_A * B⌉₊ : ℤ)) (fun _ => 2 * ⌈C_A * B⌉₊ + 1) ∧
      survZAt K hconj Q₀ Z T z v ∧ ∀ σ : K →+* ℂ, ‖σ (boxElemOK K v : K)‖ ≤ M' * B := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    have hvU := Finset.mem_filter.mp hv'.1
    rcases hvU.2 with ⟨_, ⟨hxK, _, hσx⟩, _⟩
    refine ⟨hvU.1, hv'.2, fun σ => ?_⟩
    have hEq : (boxElemOK K v : K) = ⟨((boxElemOK K v : K) : ℂ), hxK⟩ := Subtype.ext rfl
    rw [hEq]
    exact hσx σ
  have h3a_discard : ((S₀.filter (fun v => ¬ goodArch v)).card : ℝ) ≤ (U_box.card : ℝ) * Ω / 8 :=
    tail_step3a_arch_discard K M' C_A C_slab ε r c_lo c_hi c₁ hM'1 hCslab hε hr_pos hclo_half hclo_r
      hc_hi hr_bd n B Ω hB1' hB_pow' hrB_ge4 hΩ_pos z hzK U_box S₀ (survZAt K hconj Q₀ Z T z)
      hU_card_ge' hS0_prop (hslab_at B h2r_le_B) hsieve_subbox
  have hS1_card : (U_box.card : ℝ) * Ω * (3 / 8 : ℝ) ≤ (S₁.card : ℝ) := by
    have hsplit : S₁.card + (S₀.filter (fun v => ¬ goodArch v)).card = S₀.card :=
      card_filter_add_card_filter_not S₀ goodArch
    have hreal : (S₁.card : ℝ) + ((S₀.filter (fun v => ¬ goodArch v)).card : ℝ) = (S₀.card : ℝ) := by
      exact_mod_cast hsplit
    linarith only [hreal, h3a_discard, hS0_card']
  -- Step 3(b): Small-prime valuation discard
  let 𝒟_base : Finset (HeightOneSpectrum (𝓞 F)) :=
    (TauCeti.primesLE F ((n : ℝ) ^ η)).filter (fun p => IsSplitPrime F K p ∧ p ∉ T)
  let 𝒟 : Finset (HeightOneSpectrum (𝓞 K)) :=
    𝒟_base.image (splitPrime₀ K) ∪ 𝒟_base.image (splitPrime₁ K hconj)
  have h𝒟_prop : ∀ P ∈ 𝒟, ∃ p ∈ 𝒟_base, ∃ b : Bool, P = splitPrimeSide K hconj p b := by
    intro P hP
    rcases Finset.mem_union.mp hP with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨p, hp, rfl⟩
      exact ⟨p, hp, false, rfl⟩
    · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
      exact ⟨p, hp, true, rfl⟩
  have h𝒟_small_or_Q0 : ∀ P ∈ 𝒟, (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ δ ∨ (Q₀ : 𝓞 K) ∈ P.asIdeal := by
    intro P hP
    rcases h𝒟_prop P hP with ⟨p, hp, b, rfl⟩
    have hp' := Finset.mem_filter.mp hp
    have hnotT : ¬ (IsSplitPrime F K p ∧ X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) ∧
        (Q₀ : 𝓞 F) ∉ p.asIdeal) := by
      intro hc
      exact hp'.2.2 (Finset.mem_filter.mpr ⟨hp'.1, hc⟩)
    by_cases hle : (Ideal.absNorm p.asIdeal : ℝ) ≤ X ^ δ
    · left
      rw [splitPrimeSide_absNorm K hconj p hdeg hp'.2.1 b]
      exact hle
    · push_neg at hle
      right
      have hQ₀p : (Q₀ : 𝓞 F) ∈ p.asIdeal := by
        by_contra hnot
        exact hnotT ⟨hp'.2.1, hle, hnot⟩
      have hmap : algebraMap (𝓞 F) (𝓞 K) (Q₀ : 𝓞 F) = (Q₀ : 𝓞 K) := map_natCast _ Q₀
      rw [← hmap]
      exact (splitPrimeSide_liesOver K hconj p b (Q₀ : 𝓞 F)).mpr hQ₀p
  let S₁_OK : Finset (𝓞 K) := S₁.image (boxElemOK K)
  have hS1_OK_card : S₁_OK.card = S₁.card :=
    Finset.card_image_of_injective S₁ (boxElemOK_injective_OK K)
  have hS1_ne_z : ∀ x ∈ S₁_OK, (x : K) ≠ ⟨z, hzK⟩ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    have harch := (Finset.mem_filter.mp hv).2 K.val.toRingHom
    intro heq
    rw [heq, sub_self, map_zero, norm_zero] at harch
    have hpos : 0 < c_lo * max B ‖K.val.toRingHom ⟨z, hzK⟩‖ :=
      mul_pos hclo (lt_of_lt_of_le (by linarith only [hB1']) (le_max_left B _))
    linarith only [harch.1, hpos]
  have hsieve_extra : ∀ P ∈ 𝒟, ∀ e : ℕ, 1 ≤ e →
      (Ideal.absNorm (P.asIdeal ^ e) : ℝ) ≤ X ^ ((d : ℝ) + 2) →
      ∀ x₀ : 𝓞 K,
      ((𝒜_box.filter (fun v => (boxElemOK K v - x₀) ∈ P.asIdeal ^ e ∧
          survZAt K hconj Q₀ Z T z v)).card : ℝ) ≤
        ((1 + ε) * (𝒜_box.card : ℝ) * Ω) / ((Ideal.absNorm P.asIdeal : ℝ) ^ e) := by
    intro P hP e _he hPe_norm x₀
    have hPe_ne_bot : P.asIdeal ^ e ≠ ⊥ := by
      have hex : ∃ a ∈ P.asIdeal, a ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply P.ne_bot
        rw [Submodule.eq_bot_iff]
        exact hall
      rcases hex with ⟨a, ha, ha0⟩
      intro hbot
      have hmem : a ^ e ∈ (⊥ : Ideal (𝓞 K)) := hbot ▸ Ideal.pow_mem_pow ha e
      rw [Submodule.mem_bot] at hmem
      exact pow_ne_zero e ha0 hmem
    have hPe_cop : ∀ q ∈ T, IsCoprime (P.asIdeal ^ e)
        (q.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))) := by
      intro q hqT
      rcases h𝒟_prop P hP with ⟨p, hp, b, rfl⟩
      have hp_ne_q : p ≠ q := fun heq => (Finset.mem_filter.mp hp).2.2 (heq ▸ hqT)
      have hsupF : p.asIdeal ⊔ q.asIdeal = ⊤ := by
        by_contra hne_top
        have hp_eq : p.asIdeal = p.asIdeal ⊔ q.asIdeal := p.isMaximal.eq_of_le hne_top le_sup_left
        have hq_eq : q.asIdeal = p.asIdeal ⊔ q.asIdeal := q.isMaximal.eq_of_le hne_top le_sup_right
        exact hp_ne_q (HeightOneSpectrum.ext (hp_eq.trans hq_eq.symm))
      have h1mem : (1 : 𝓞 F) ∈ p.asIdeal ⊔ q.asIdeal := hsupF ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp h1mem with ⟨a, ha, c, hc, hac⟩
      have h1K : (1 : 𝓞 K) ∈ (splitPrimeSide K hconj p b).asIdeal ⊔
          q.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) := by
        rw [← map_one (algebraMap (𝓞 F) (𝓞 K)), ← hac, map_add]
        exact Submodule.add_mem_sup
          ((splitPrimeSide_liesOver K hconj p b a).mpr ha)
          (Ideal.mem_map_of_mem _ hc)
      have hsupK : (splitPrimeSide K hconj p b).asIdeal ⊔
          q.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ h1K isUnit_one
      have hcop1 : IsCoprime (splitPrimeSide K hconj p b).asIdeal
          (q.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))) :=
        ⟨1, 1, by rw [one_mul, one_mul, Submodule.add_eq_sup, hsupK, Ideal.one_eq_top]⟩
      exact hcop1.pow_left
    have hs := hsieve_box_at hX_le_J a_box L_box hL_box_ge
      T side_z side_z rep_z rep_z (P.asIdeal ^ e) x₀ hT_sieve hMert2 hMert3
      (hMert4 _ fun p hp => localBadProb_bounds K hconj p (hT_q4 p hp) _ _ _ _)
      hPe_ne_bot hPe_norm hPe_cop
    have hvol : (∏ i : Fin (Module.finrank ℚ K), (L_box i : ℝ)) = (𝒜_box.card : ℝ) := by
      have hcard : 𝒜_box.card = ∏ i : Fin (Module.finrank ℚ K), L_box i := card_intBox a_box L_box
      rw [hcard, Nat.cast_prod]
    have hΩeq : (∏ p ∈ T, (1 - localBadProb K hconj p (side_z p) (side_z p) (rep_z p) (rep_z p))) = Ω :=
      Finset.prod_congr rfl fun p _ => by rw [localBadProb_self]
    have hfilt : (intBox a_box L_box).filter (fun v => (boxElemOK K v - x₀) ∈ P.asIdeal ^ e ∧
        ∀ p ∈ T, ¬ localBadAt K hconj p (side_z p) (side_z p) (rep_z p) (rep_z p) (boxElemOK K v)) =
        𝒜_box.filter (fun v => (boxElemOK K v - x₀) ∈ P.asIdeal ^ e ∧ survZAt K hconj Q₀ Z T z v) := by
      apply Finset.filter_congr
      intro v _
      rfl
    dsimp only at hs
    rw [hfilt, hvol, hΩeq, map_pow, Nat.cast_pow] at hs
    have hhi := (abs_le.mp hs).2
    calc ((𝒜_box.filter (fun v => (boxElemOK K v - x₀) ∈ P.asIdeal ^ e ∧
            survZAt K hconj Q₀ Z T z v)).card : ℝ)
        ≤ (1 + ε) * ((𝒜_box.card : ℝ) * ((Ideal.absNorm P.asIdeal : ℝ) ^ e)⁻¹ * Ω) := by
          linarith only [hhi]
      _ = ((1 + ε) * (𝒜_box.card : ℝ) * Ω) / ((Ideal.absNorm P.asIdeal : ℝ) ^ e) := by ring
  let goodSmall : 𝓞 K → Prop := fun x =>
    ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - ⟨z, hzK⟩)) : ℝ) *
      Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤ κ * Real.log X
  let S₂_OK : Finset (𝓞 K) := S₁_OK.filter goodSmall
  have hS1_prop : ∀ v ∈ S₁, v ∈ 𝒜_box ∧ survZAt K hconj Q₀ Z T z v := by
    intro v hv
    have hvS0 := (Finset.mem_filter.mp hv).1
    exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hvS0).1).1, (Finset.mem_filter.mp hvS0).2⟩
  have h3b_discard : ((S₁_OK.filter (fun x => ¬ goodSmall x)).card : ℝ) ≤ (U_box.card : ℝ) * Ω / 8 :=
    tail_step3b_small_discard K C_A ε c₁ C_K κ δ hCA1 hε hc₁ hCK hκ hκ_le1 hδ
      (by linarith only [hδ_le]) hδ_bd n Q₀ X Ω hX3 hQ₀1 hQ₀lt h2dX hX_3a hX_3b
      hΩ_pos z hzK 𝒜_box U_box S₁ (survZAt K hconj Q₀ Z T z) h𝒜_card_le' hU_card_ge' hS1_prop hS1_ne_z
      𝒟 h𝒟_small_or_Q0 (hsumK_at Q₀ hQ₀1 hQ₀lt 𝒟 h𝒟_small_or_Q0) hsieve_extra
  have hS2_card : (U_box.card : ℝ) * Ω / 4 ≤ (S₂_OK.card : ℝ) := by
    have hsplit : S₂_OK.card + (S₁_OK.filter (fun x => ¬ goodSmall x)).card = S₁_OK.card :=
      card_filter_add_card_filter_not S₁_OK goodSmall
    have hreal : (S₂_OK.card : ℝ) + ((S₁_OK.filter (fun x => ¬ goodSmall x)).card : ℝ) =
        (S₁_OK.card : ℝ) := by exact_mod_cast hsplit
    have h1 : (S₁_OK.card : ℝ) = (S₁.card : ℝ) := by exact_mod_cast hS1_OK_card
    linarith only [hreal, h1, h3b_discard, hS1_card]
  -- Step 4: apply step4_dist_multiplicity_bound to S := S₂_OK.image (fun x => ((x : K) : ℂ))
  let S : Finset ℂ := S₂_OK.image (fun x : 𝓞 K => ((x : K) : ℂ))
  have hS_card_eq : S.card = S₂_OK.card := by
    apply Finset.card_image_of_injective
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have hS_sub_P : S ⊆ P := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx).1 with ⟨v, hv, rfl⟩
    have hvU := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
    exact (Finset.mem_filter.mp hvU).2.1
  have hS_upper : (S.card : ℝ) ≤ (C_alloc : ℝ) * (D P : ℝ) := by
    apply hstep4_at hX_le_J z hzP hzK hzSlice.1 hzSlice.2 T side_z 𝒟 S
    · exact fun p hp => ⟨(hT_basic p hp).1, (hT_basic p hp).2.2⟩
    · intro p hp hsp hnotT
      have hmem : p ∈ 𝒟_base := Finset.mem_filter.mpr ⟨hp, hsp, hnotT⟩
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)⟩
    · exact hS_sub_P
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hxS2, rfl⟩
      have hxS1 := (Finset.mem_filter.mp hxS2).1
      have hxSmall := (Finset.mem_filter.mp hxS2).2
      rcases Finset.mem_image.mp hxS1 with ⟨v, hvS1, rfl⟩
      have hvS0 := (Finset.mem_filter.mp hvS1).1
      have hvArch := (Finset.mem_filter.mp hvS1).2
      have hvU := (Finset.mem_filter.mp hvS0).1
      have hvSurv := (Finset.mem_filter.mp hvS0).2
      have hvCore := (Finset.mem_filter.mp hvU).2
      refine ⟨(boxElemOK K v : K).2, hvCore, ?_, ?_, ?_⟩
      · exact hvArch
      · intro p hpT
        have hnotbad := hvSurv p hpT
        have hnotmem : (boxElemOK K v - rep_z p) ∉ (splitPrimeSide K hconj p (side_z p)).asIdeal :=
          fun hm => hnotbad (Or.inl hm)
        exact ordP_eq_zero_of_not_mem_bad K hconj ω hωK hωint hωim Q₀ z hzK hzQ₀ p
          (Finset.mem_filter.mp hpT).2.2.2 (side_z p) (boxElemOK K v) hnotmem
      · rw [← hκ_eq]; exact hxSmall
  have hΩ_lo : c_Ω * Real.sqrt (Real.log X / Real.log (2 * (n : ℝ))) ≤ Ω := by
    rw [hcΩ_eq]; exact hMert5
  have hS_lower_U : (U_box.card : ℝ) * Ω / 4 ≤ (S.card : ℝ) := by
    rw [hS_card_eq]; exact hS2_card
  exact tail_step4_finish C c₁ c_Ω C_alloc n X Ω hC hc₁ hcΩ hn14 hX3 hX_4c hΩ_lo
    U_box.card S.card (D P) hU_card_ge' hS_lower_U hS_upper hDB

private lemma thm_5_6_single_field_tail_coord
    (C : ℝ) (hC : 1 ≤ C)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (c₁ M : ℝ) (hc₁ : 0 < c₁) (useSecond : Bool) :
    ∃ (X₀ : ℝ) (n₁ : ℕ), 2 ≤ X₀ ∧ 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        c₁ * P.card ≤ (coreIntSet K ω M P).ncard →
        ∀ (X : ℝ), X₀ ≤ X →
          (((P.filter (fun z => X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z ∧
            (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X)).image
              (if useSecond then coord₂ ω else coord₁ ω)).card : ℝ) ≤
            Real.sqrt (P.card : ℝ) / X ^ 2 := by
  let d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := finrank_pos_K K
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hnr : Nonreal K := ⟨ω, hωK, hωim⟩
  let M' : ℝ := max 1 M
  have hM'1 : 1 ≤ M' := le_max_left 1 M
  have hMM' : M ≤ M' := le_max_right 1 M
  -- 1. Theorem 5.2 bound
  obtain ⟨J_raw, n52, h52⟩ := thm_5_2_bound C hC K hconj ω hωK hωint hωim c₁ M' hc₁
  let J : ℝ := max 1 J_raw
  have hJ1 : 1 ≤ J := le_max_left 1 J_raw
  -- 2. Integral basis box constant C_A
  obtain ⟨C_A, hCA1, hCA⟩ := basisOK_coord_bound K M' hM'1
  have h5CA_pos : (0 : ℝ) < (5 * C_A) ^ d := pow_pos (by linarith only [hCA1]) d
  let c_U : ℝ := c₁ / (5 * C_A) ^ d
  have hcU : 0 < c_U := div_pos hc₁ h5CA_pos
  -- 3. Mertens constants
  obtain ⟨C_m, C_M, hCm1, hCM1, hMert⟩ := mertens_split_constants K hconj ω hωK hωim
  -- 4. Choose ε, ε', r, c_lo, c_hi, κ, δ
  let ε : ℝ := min (1 / 10 : ℝ) (c_U / 24)
  let ε' : ℝ := min (1 / 10 : ℝ) (c_U / 24)
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hcU (by norm_num))
  have hε' : 0 < ε' := lt_min (by norm_num) (div_pos hcU (by norm_num))
  have hsmall_ε : 3 * ε + (1 + ε) * ε' ≤ c_U / 4 := by
    have hε1 : ε ≤ 1 / 10 := min_le_left _ _
    have hε2 : ε ≤ c_U / 24 := min_le_right _ _
    have hε'2 : ε' ≤ c_U / 24 := min_le_right _ _
    nlinarith only [hε1, hε2, hε'2, hε, hε']
  obtain ⟨C_slab, hCslab, hslab⟩ := archimedean_slab_subbox_cover K C_A hCA1
  let r : ℝ := min 1 (c₁ / (16 * (d : ℝ) * (1 + ε) * C_slab))
  have hr_pos : 0 < r :=
    lt_min (by norm_num) (div_pos hc₁ (mul_pos (mul_pos (mul_pos (by norm_num) hd_real) (by linarith only [hε])) hCslab))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_bd : r ≤ c₁ / (16 * (d : ℝ) * (1 + ε) * C_slab) := min_le_right _ _
  let c_lo : ℝ := min (1 / 2 : ℝ) (r / (2 * M'))
  have hclo : 0 < c_lo := lt_min (by norm_num) (div_pos hr_pos (by linarith only [hM'1]))
  have hclo_half : c_lo ≤ 1 / 2 := min_le_left _ _
  have hclo_r : c_lo ≤ r / (2 * M') := min_le_right _ _
  let c_hi : ℝ := 3 * M'
  have hchi : 1 ≤ c_hi := by dsimp [c_hi]; linarith only [hM'1]
  obtain ⟨C_K, hCK, hsumK⟩ := sum_log_div_pred_small_and_Q0 K
  let κ : ℝ := 1 / (4 * (d : ℝ))
  have hκ : 0 < κ := div_pos one_pos (by linarith only [hd_real])
  have hκ_le1 : κ ≤ 1 := by
    dsimp [κ]
    rw [div_le_one (by linarith only [hd_real])]
    linarith only [hd1]
  let δ : ℝ := min (1 / 2 : ℝ) (c₁ * κ / (32 * (1 + ε) * (5 * C_A) ^ d * C_K))
  have hδ : 0 < δ := lt_min (by norm_num)
    (div_pos (mul_pos hc₁ hκ) (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hε])) h5CA_pos) hCK))
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bd : δ ≤ c₁ * κ / (32 * (1 + ε) * (5 * C_A) ^ d * C_K) := min_le_right _ _
  -- 5. Step 1, Step 2 (box + slab), Step 4 thresholds
  obtain ⟨_k_s1, η₁, _hk_s1, hη₁, _, hstep1_all⟩ :=
    step1_overlap_exp_bound K hconj hnr ω hωK hωint hωim δ C_M ε' J hδ hCM1 hε' hJ1
  obtain ⟨_M₀, η₀, hη₀, _, hsieve_all⟩ :=
    block_sieve_intBox_OK K hconj hnr ε C_M ((d : ℝ) + 2) J hε hCM1 (by linarith only [hd1]) hJ1
  let η : ℝ := min 1 (min η₀ η₁)
  have hη : 0 < η := lt_min (by norm_num) (lt_min hη₀ hη₁)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_le0 : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le1' : η ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨X₁, n₁_s1, _hX₁, _hn₁_s1, hstep1⟩ := hstep1_all η hη hη_le1'
  obtain ⟨n₀_box, _hn₀_box, hsieve_box⟩ := hsieve_all η 1 hη hη_le0 (by norm_num)
  obtain ⟨n₀_slab, _hn₀_slab, hsieve_slab⟩ := hsieve_all η (r / 2) hη hη_le0 (div_pos hr_pos (by norm_num))
  obtain ⟨C_alloc, X₄, n₄, _hCalloc, _hX₄, _hn₄, hstep4⟩ :=
    step4_dist_multiplicity_bound K hconj ω hωK hωint hωim M' J η c_lo c_hi hM'1 hJ1 hη hclo hchi
  let c_Ω : ℝ := Real.sqrt δ * Real.exp (-(2 * C_m + 2 * C_M))
  have hcΩ : 0 < c_Ω := mul_pos (Real.sqrt_pos.mpr hδ) (Real.exp_pos _)
  -- 6. Final X₀ and n₁ (balanced max trees)
  let X_step3_a : ℝ := Real.exp (64 * (1 + ε) * (5 * C_A) ^ d * C_K / (c₁ * κ))
  let X_step3_b : ℝ := (256 * (d : ℝ) * (1 + ε) * (5 * C_A) ^ d / (c₁ * κ)) ^ (1 / δ)
  let X_step4_c : ℝ := Real.exp ((4 * (C_alloc : ℝ) * C / (c₁ * c_Ω) + 1) ^ 2)
  let X₀_a : ℝ := max (max 3 X₁) (max X₄ ((2 : ℝ) ^ d))
  let X₀_b : ℝ := max (max ((4 : ℝ) ^ (1 / δ)) X_step3_a) (max X_step3_b X_step4_c)
  let X₀ : ℝ := max X₀_a X₀_b
  have hX₀_3 : 3 ≤ X₀ := (le_max_left 3 X₁).trans ((le_max_left _ _).trans (le_max_left X₀_a X₀_b))
  have hX₀_X₁ : X₁ ≤ X₀ := (le_max_right 3 X₁).trans ((le_max_left _ _).trans (le_max_left X₀_a X₀_b))
  have hX₀_X₄ : X₄ ≤ X₀ := (le_max_left X₄ _).trans ((le_max_right _ _).trans (le_max_left X₀_a X₀_b))
  have hX₀_2d : (2 : ℝ) ^ d ≤ X₀ := (le_max_right X₄ _).trans ((le_max_right _ _).trans (le_max_left X₀_a X₀_b))
  have hX₀_4δ : (4 : ℝ) ^ (1 / δ) ≤ X₀ :=
    (le_max_left _ X_step3_a).trans ((le_max_left _ _).trans (le_max_right X₀_a X₀_b))
  have hX₀_3a : X_step3_a ≤ X₀ :=
    (le_max_right _ X_step3_a).trans ((le_max_left _ _).trans (le_max_right X₀_a X₀_b))
  have hX₀_3b : X_step3_b ≤ X₀ :=
    (le_max_left X_step3_b X_step4_c).trans ((le_max_right _ _).trans (le_max_right X₀_a X₀_b))
  have hX₀_4c : X_step4_c ≤ X₀ :=
    (le_max_right X_step3_b X_step4_c).trans ((le_max_right _ _).trans (le_max_right X₀_a X₀_b))
  let n_slab_req : ℕ := ⌈(4 / r) ^ d⌉₊
  let n_eta_req : ℕ := ⌈(J * Real.sqrt ((2 : ℝ) ^ η / η)) ^ (2 / η)⌉₊
  let n₁_a : ℕ := max (max 14 n52) (max n₁_s1 n₀_box)
  let n₁_b : ℕ := max (max n₀_slab n₄) (max n_slab_req n_eta_req)
  let n₁ : ℕ := max n₁_a n₁_b
  have hn₁_14 : 14 ≤ n₁ := (le_max_left 14 n52).trans ((le_max_left _ _).trans (le_max_left n₁_a n₁_b))
  have hn₁_52 : n52 ≤ n₁ := (le_max_right 14 n52).trans ((le_max_left _ _).trans (le_max_left n₁_a n₁_b))
  have hn₁_s1 : n₁_s1 ≤ n₁ := (le_max_left n₁_s1 n₀_box).trans ((le_max_right _ _).trans (le_max_left n₁_a n₁_b))
  have hn₁_box : n₀_box ≤ n₁ := (le_max_right n₁_s1 n₀_box).trans ((le_max_right _ _).trans (le_max_left n₁_a n₁_b))
  have hn₁_slab : n₀_slab ≤ n₁ := (le_max_left n₀_slab n₄).trans ((le_max_left _ _).trans (le_max_right n₁_a n₁_b))
  have hn₁_4 : n₄ ≤ n₁ := (le_max_right n₀_slab n₄).trans ((le_max_left _ _).trans (le_max_right n₁_a n₁_b))
  have hn₁_sreq : n_slab_req ≤ n₁ :=
    (le_max_left n_slab_req n_eta_req).trans ((le_max_right _ _).trans (le_max_right n₁_a n₁_b))
  have hn₁_ereq : n_eta_req ≤ n₁ :=
    (le_max_right n_slab_req n_eta_req).trans ((le_max_right _ _).trans (le_max_right n₁_a n₁_b))
  refine ⟨X₀, n₁, by linarith only [hX₀_3], by omega, ?_⟩
  intro P hnP hDB hcore X hX₀X
  by_contra hgt
  push_neg at hgt
  have hn14 : 14 ≤ P.card := le_trans hn₁_14 hnP
  have hX3 : 3 ≤ X := le_trans hX₀_3 hX₀X
  have hcore' : c₁ * (P.card : ℝ) ≤ ((coreIntSet K ω M' P).ncard : ℝ) := by
    have hfin : (coreIntSet K ω M' P).Finite := P.finite_toSet.subset fun _ h => h.1
    have hle : (coreIntSet K ω M P).ncard ≤ (coreIntSet K ω M' P).ncard :=
      Set.ncard_le_ncard (coreIntSet_mono K ω hMM' P) hfin
    exact hcore.trans (by exact_mod_cast hle)
  have hP52_raw := h52 P (le_trans hn₁_52 hnP) hDB hcore'
  have hP52 : ∀ z ∈ P, z ∈ K ∧
      (denomQ K ω z : ℝ) * heightH K ω P.card z ≤ J * Real.sqrt (Real.log (2 * (P.card : ℝ))) := by
    intro z hz
    refine ⟨(hP52_raw z hz).1, (hP52_raw z hz).2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right 1 J_raw) (Real.sqrt_nonneg _)
  exact tail_contradiction_core C hC K hconj ω hωK hωint hωim c₁ M' hc₁ hM'1
    J C_A c_U C_m C_M ε ε' C_slab r c_lo c_hi C_K κ δ η c_Ω C_alloc
    hJ1 hCA1 hcU rfl hε hε' hsmall_ε hCslab hr_pos hr_le1 hr_bd
    hclo hclo_half hclo_r rfl hCK hκ rfl hκ_le1 hδ hδ_le hδ_bd hη hη_le1 hcΩ rfl
    P X useSecond hn14 hX3 hDB hcore'
    (le_trans hX₀_2d hX₀X) (le_trans hX₀_4δ hX₀X) (le_trans hX₀_3a hX₀X)
    (le_trans hX₀_3b hX₀X) (le_trans hX₀_4c hX₀X)
    (le_trans hn₁_sreq hnP) (le_trans hn₁_ereq hnP) hCA hP52
    (hMert δ η X P.card hδ hη hη_le1 hn14 (by linarith only [hX3]))
    (fun hXJ Q₀ hQ₀1 hQ₀lt Z hZne =>
      hstep1 P.card (le_trans hn₁_s1 hnP) X (le_trans hX₀_X₁ hX₀X) hXJ Q₀ hQ₀1 hQ₀lt Z hZne useSecond)
    (hsieve_box P.card (le_trans hn₁_box hnP) X (by linarith only [hX3]))
    (hsieve_slab P.card (le_trans hn₁_slab hnP) X (by linarith only [hX3]))
    (fun B hB => hslab r B hr_pos hr_le1 hB)
    (hsumK δ X hδ (by linarith only [hX3]))
    (hstep4 P (le_trans hn₁_4 hnP) X (le_trans hX₀_X₄ hX₀X))
    hgt

/-- Theorem 5.6 (Coordinate projections), single-field dyadic tail bound `(5.13)`:
for fixed `C ≥ 1`, conjugation-stable number field `K ⊂ ℂ`, algebraic integer `ω ∈ K` with
`ω.im ≠ 0`, and core constants `c₁ > 0`, `M`, there exist `X₀ ≥ 2` and `n₁ ≥ 2` such that for every
`P : Finset ℂ` with `n₁ ≤ P.card`, `DistBound C P`, and `c₁ * P.card ≤ (coreIntSet K ω M P).ncard`,
and every `X ≥ X₀`, each coordinate projection `coord₁ ω` and `coord₂ ω` takes at most
`√(|P|) / X²` values on `{z ∈ P : X ≤ Q(z) H(z) < 2 X}`. -/
theorem thm_5_6_single_field_tail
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
            Real.sqrt (P.card : ℝ) / X ^ 2 := by
  obtain ⟨X₀₁, n₁₁, hX1, hn1, h1⟩ :=
    thm_5_6_single_field_tail_coord C hC K hconj ω hωK hωint hωim c₁ M hc₁ false
  obtain ⟨X₀₂, n₁₂, _hX2, _hn2, h2⟩ :=
    thm_5_6_single_field_tail_coord C hC K hconj ω hωK hωint hωim c₁ M hc₁ true
  refine ⟨max X₀₁ X₀₂, max n₁₁ n₁₂, le_trans hX1 (le_max_left _ _),
    le_trans hn1 (le_max_left _ _), ?_⟩
  intro P hnP hDB hcore X hX
  exact ⟨h1 P (le_trans (le_max_left _ _) hnP) hDB hcore X (le_trans (le_max_left _ _) hX),
    h2 P (le_trans (le_max_right _ _) hnP) hDB hcore X (le_trans (le_max_right _ _) hX)⟩

/-! ### Section 8: `thm_5_6_single_field_proj` -/

private lemma dyadic_image_tail (P : Finset ℂ) (W π : ℂ → ℝ) (X₀ R : ℝ)
    (hX₀ : 2 ≤ X₀) (hR : 0 ≤ R)
    (htail : ∀ X : ℝ, X₀ ≤ X →
      (((P.filter (fun z => X ≤ W z ∧ W z < 2 * X)).image π).card : ℝ) ≤ R / X ^ 2) :
    (((P.filter (fun z => X₀ ≤ W z)).image π).card : ℝ) ≤ (4 / 3 : ℝ) * R / X₀ ^ 2 := by
  have hind : ∀ k : ℕ, ∀ T : ℝ, X₀ ≤ T → (∀ z ∈ P, W z < 2 ^ k * T) →
      (((P.filter (fun z => T ≤ W z)).image π).card : ℝ) ≤ (4 / 3 : ℝ) * R / T ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro T hT hbound
      have hemp : P.filter (fun z => T ≤ W z) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have h1 := Finset.mem_filter.mp hz
        have h2 := hbound z h1.1
        simp only [pow_zero, one_mul] at h2
        linarith [h1.2]
      rw [hemp]; simp
      exact div_nonneg (mul_nonneg (by norm_num) hR) (sq_nonneg T)
    | succ k ih =>
      intro T hT hbound
      let S₁ := P.filter (fun z => T ≤ W z ∧ W z < 2 * T)
      let S₂ := P.filter (fun z => 2 * T ≤ W z)
      have hsub : P.filter (fun z => T ≤ W z) ⊆ S₁ ∪ S₂ := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        by_cases hlt : W z < 2 * T
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz'.1, hz'.2, hlt⟩)
        · push_neg at hlt
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz'.1, hlt⟩)
      have hcard : (((P.filter (fun z => T ≤ W z)).image π).card : ℝ) ≤
          ((S₁.image π).card : ℝ) + ((S₂.image π).card : ℝ) := by
        have hnat : ((P.filter (fun z => T ≤ W z)).image π).card ≤
            (S₁.image π).card + (S₂.image π).card := by
          calc ((P.filter (fun z => T ≤ W z)).image π).card
              ≤ ((S₁ ∪ S₂).image π).card := Finset.card_le_card (Finset.image_subset_image hsub)
            _ = (S₁.image π ∪ S₂.image π).card := by rw [Finset.image_union]
            _ ≤ (S₁.image π).card + (S₂.image π).card := Finset.card_union_le _ _
        exact_mod_cast hnat
      have h1 : ((S₁.image π).card : ℝ) ≤ R / T ^ 2 := htail T hT
      have h2 : ((S₂.image π).card : ℝ) ≤ (4 / 3 : ℝ) * R / (2 * T) ^ 2 :=
        ih (2 * T) (by linarith) fun z hz => by
          have := hbound z hz
          rw [pow_succ'] at this
          linarith
      have hsum : R / T ^ 2 + (4 / 3 : ℝ) * R / (2 * T) ^ 2 = (4 / 3 : ℝ) * R / T ^ 2 := by
        field_simp [show T ≠ 0 by linarith]
        ring
      linarith
  let M_W : ℝ := 1 + ∑ z ∈ P, |W z|
  let k : ℕ := ⌈M_W⌉₊ + 1
  have hbound : ∀ z ∈ P, W z < 2 ^ k * X₀ := by
    intro z hz
    have h1 : W z ≤ |W z| := le_abs_self _
    have h2 : |W z| ≤ ∑ w ∈ P, |W w| :=
      Finset.single_le_sum (f := fun w => |W w|) (fun _ _ => abs_nonneg _) hz
    have h3 : M_W ≤ (k : ℝ) :=
      (Nat.le_ceil M_W).trans (by exact_mod_cast Nat.le_succ _)
    have h4 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h5 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k * X₀ := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    linarith
  exact hind k X₀ le_rfl hbound

/-- Theorem 5.6 (Coordinate projections), single-field `O(√n)` total coordinate bound:
under the same hypotheses as `thm_5_6_single_field_tail`, each coordinate takes at most
`A₀ √(|P|)` distinct values on `P`. -/
theorem thm_5_6_single_field_proj
    (C : ℝ) (hC : 1 ≤ C)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (c₁ M : ℝ) (hc₁ : 0 < c₁) :
    ∃ (A₀ : ℝ) (n₁ : ℕ), 0 < A₀ ∧ 2 ≤ n₁ ∧
      ∀ (P : Finset ℂ), n₁ ≤ P.card → DistBound C P →
        c₁ * P.card ≤ (coreIntSet K ω M P).ncard →
        ((P.image (coord₁ ω)).card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) ∧
        ((P.image (coord₂ ω)).card : ℝ) ≤ A₀ * Real.sqrt (P.card : ℝ) := by
  let F := realSubfield K
  let d : ℕ := Module.finrank ℚ K
  let m : ℕ := Module.finrank ℚ F
  have hdm : d = 2 * m := finrank_eq_two_mul_realSubfield K hconj ω hωK hωim
  have hm_pos : 0 < m := Module.finrank_pos
  obtain ⟨X₀, n_tail, hX₀, hn_tail, htail⟩ :=
    thm_5_6_single_field_tail C hC K hconj ω hωK hωint hωim c₁ M hc₁
  obtain ⟨_J, n_52, h52⟩ := thm_5_2_bound C hC K hconj ω hωK hωint hωim c₁ M hc₁
  obtain ⟨c_F_raw, hlem53⟩ := lem_5_3 F
  let c_F : ℝ := max 1 c_F_raw
  have hcF1 : 1 ≤ c_F := le_max_left 1 c_F_raw
  let A₀ : ℝ := (⌈X₀⌉₊ : ℝ) * c_F * X₀ ^ m + 1
  have hA₀ : 0 < A₀ :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (pow_nonneg (by linarith) m))
      zero_lt_one
  let n₁ : ℕ := max 2 (max n_tail n_52)
  refine ⟨A₀, n₁, hA₀, le_max_left _ _, ?_⟩
  intro P hnP hDB hcore
  set n : ℕ := P.card
  set B : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hnP
  have hn1 : 1 ≤ n := by omega
  have hB1 : 1 ≤ B :=
    Real.one_le_rpow (by exact_mod_cast hn1) (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hBm : B ^ m = Real.sqrt (n : ℝ) := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
    congr 1
    rw [hdm]
    push_cast
    have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (mul_ne_zero (by norm_num) hmne) (by norm_num)]
    ring
  have hPK : ∀ z ∈ P, z ∈ K := fun z hz =>
    (h52 P (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnP) hDB hcore z hz).1
  let W : ℂ → ℝ := fun z => (denomQ K ω z : ℝ) * heightH K ω n z
  let P_small := P.filter (fun z => W z < X₀)
  let P_big := P.filter (fun z => X₀ ≤ W z)
  have hcoord_bound : ∀ (useSecond : Bool),
      let π := if useSecond then coord₂ ω else coord₁ ω
      ((P.image π).card : ℝ) ≤ A₀ * Real.sqrt (n : ℝ) := by
    intro useSecond π
    have hsplit : ((P.image π).card : ℝ) ≤ ((P_small.image π).card : ℝ) + ((P_big.image π).card : ℝ) := by
      have hsub : P ⊆ P_small ∪ P_big := by
        intro z hz
        by_cases hlt : W z < X₀
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hlt⟩)
        · push_neg at hlt
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hlt⟩)
      have hnat : (P.image π).card ≤ (P_small.image π).card + (P_big.image π).card := by
        calc (P.image π).card ≤ ((P_small ∪ P_big).image π).card :=
              Finset.card_le_card (Finset.image_subset_image hsub)
          _ = (P_small.image π ∪ P_big.image π).card := by rw [Finset.image_union]
          _ ≤ (P_small.image π).card + (P_big.image π).card := Finset.card_union_le _ _
      exact_mod_cast hnat
    have hbig : ((P_big.image π).card : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h := dyadic_image_tail P W π X₀ (Real.sqrt (n : ℝ)) hX₀ (Real.sqrt_nonneg _)
        (fun X hX => by
          have ht := htail P (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnP)
            hDB hcore X hX
          cases useSecond with
          | false => exact ht.1
          | true => exact ht.2)
      have hdiv : (4 / 3 : ℝ) * Real.sqrt (n : ℝ) / X₀ ^ 2 ≤ Real.sqrt (n : ℝ) := by
        have hXsq : (4 : ℝ) ≤ X₀ ^ 2 := by nlinarith
        rw [div_le_iff₀ (pow_pos (by linarith) 2)]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      exact h.trans hdiv
    let Qs : Finset ℕ := Finset.Ico 1 (⌈X₀⌉₊ + 1)
    have hPsmall_cov : P_small ⊆ Qs.biUnion (fun q => P_small.filter (fun z => denomQ K ω z = q)) := by
      intro z hz
      have h1 := (denomQ_pos_and_mem K ω z).1
      have hH1 := heightH_ge_one K ω n z
      have hlt : W z < X₀ := (Finset.mem_filter.mp hz).2
      have hq_lt : (denomQ K ω z : ℝ) < X₀ := by
        have : (denomQ K ω z : ℝ) * 1 ≤ W z := mul_le_mul_of_nonneg_left hH1 (Nat.cast_nonneg _)
        linarith
      have hq_le : denomQ K ω z ≤ ⌈X₀⌉₊ := by
        exact_mod_cast le_trans hq_lt.le (Nat.le_ceil X₀)
      exact Finset.mem_biUnion.mpr ⟨denomQ K ω z, Finset.mem_Ico.mpr ⟨h1, by omega⟩,
        Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
    have hsmall_q : ∀ q ∈ Qs,
        (((P_small.filter (fun z => denomQ K ω z = q)).image π).card : ℝ) ≤
          c_F * X₀ ^ m * Real.sqrt (n : ℝ) := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      let Pq := P_small.filter (fun z => denomQ K ω z = q)
      let g : ℂ → F := fun z =>
        (q : F) * (if useSecond then (phiCoords K ω z).2 else (phiCoords K ω z).1)
      have hπ_factor : Pq.image π ⊆ (Pq.image g).image (fun y : F => ((y : ℂ).re) / (q : ℝ)) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
        refine Finset.mem_image.mpr ⟨g z, Finset.mem_image_of_mem g hz, ?_⟩
        have hzK := hPK z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
        have hphi := phiCoords_coe K hconj ω hωK hωim hzK
        have hgz : ((g z : F) : ℂ) = (q : ℂ) * (π z : ℂ) := by
          dsimp [g, π]
          cases useSecond with
          | false => simp [hphi.1]
          | true => simp [hphi.2]
        rw [hgz]
        have hre : ((q : ℂ) * (π z : ℂ)).re = (q : ℝ) * π z := by simp
        rw [hre]
        exact mul_div_cancel_left₀ (π z) (ne_of_gt hq_pos)
      have hcard_le : ((Pq.image π).card : ℝ) ≤ ((Pq.image g).card : ℝ) := by
        have hnat := (Finset.card_le_card hπ_factor).trans Finset.card_image_le
        exact_mod_cast hnat
      let boxF : Set F := {x : F | x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        ∀ w : InfinitePlace F, w x ≤ X₀ * B}
      have hsub_box : (↑(Pq.image g) : Set F) ⊆ boxF := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        have hzs := (Finset.mem_filter.mp hz).1
        have hzq : denomQ K ω z = q := (Finset.mem_filter.mp hz).2
        have hqmem : (q : 𝓞 F) ∈ denomIdealOf K ω z := hzq ▸ (denomQ_pos_and_mem K ω z).2
        refine ⟨?_, ?_⟩
        · have hintC : IsIntegral ℤ ((g z : F) : ℂ) := by
            dsimp [g]
            cases useSecond with
            | false => simpa using hqmem.1
            | true => simpa using hqmem.2
          have hintF : IsIntegral ℤ (g z) :=
            (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := ℂ)).1 hintC
          rw [← FractionalIdeal.coeIdeal_top, FractionalIdeal.mem_coeIdeal]
          exact ⟨⟨g z, hintF⟩, Submodule.mem_top, rfl⟩
        · intro w
          have hgz_w : w (g z) = (q : ℝ) * w (if useSecond then (phiCoords K ω z).2 else (phiCoords K ω z).1) := by
            dsimp [g]
            rw [map_mul, infinitePlace_natCast]
          have hpn : w (if useSecond then (phiCoords K ω z).2 else (phiCoords K ω z).1) ≤
              placeNorm w (phiCoords K ω z) := by
            cases useSecond with
            | false => exact le_max_left _ _
            | true => exact le_max_right _ _
          have hBht := placeNorm_le_B_mul_heightH K ω n hn1 z w
          have hWlt : W z < X₀ := (Finset.mem_filter.mp hzs).2
          rw [hgz_w]
          calc (q : ℝ) * w (if useSecond then (phiCoords K ω z).2 else (phiCoords K ω z).1)
              ≤ (q : ℝ) * (B * heightH K ω n z) :=
                mul_le_mul_of_nonneg_left (hpn.trans hBht) hq_pos.le
            _ = W z * B := by dsimp [W]; rw [hzq]; ring
            _ ≤ X₀ * B := mul_le_mul_of_nonneg_right hWlt.le (le_trans zero_le_one hB1)
      have hs1 : ∀ w : InfinitePlace F, 1 ≤ X₀ * B := fun _ => by nlinarith
      obtain ⟨hfin_box, hncard_box⟩ := hlem53 1 le_rfl (fun _ => X₀ * B) hs1
      have hprod_mult : ∏ w : InfinitePlace F, (X₀ * B) ^ w.mult = X₀ ^ m * Real.sqrt (n : ℝ) := by
        rw [Finset.prod_pow_eq_pow_sum, infinitePlace_sum_mult F]
        change (X₀ * B) ^ m = X₀ ^ m * Real.sqrt (n : ℝ)
        rw [mul_pow, hBm]
      rw [map_one, Rat.cast_one, inv_one, mul_one, hprod_mult] at hncard_box
      have hncard_le : ((Pq.image g).card : ℝ) ≤ (boxF.ncard : ℝ) := by
        rw [← Set.ncard_coe_finset]
        exact_mod_cast Set.ncard_le_ncard hsub_box hfin_box
      have hXmsqrt_nn : 0 ≤ X₀ ^ m * Real.sqrt (n : ℝ) :=
        mul_nonneg (pow_nonneg (by linarith) m) (Real.sqrt_nonneg _)
      calc ((Pq.image π).card : ℝ)
          ≤ ((Pq.image g).card : ℝ) := hcard_le
        _ ≤ (boxF.ncard : ℝ) := hncard_le
        _ ≤ c_F_raw * (X₀ ^ m * Real.sqrt (n : ℝ)) := hncard_box
        _ ≤ c_F * (X₀ ^ m * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right 1 c_F_raw) hXmsqrt_nn
        _ = c_F * X₀ ^ m * Real.sqrt (n : ℝ) := by ring
    have hsmall : ((P_small.image π).card : ℝ) ≤ (⌈X₀⌉₊ : ℝ) * c_F * X₀ ^ m * Real.sqrt (n : ℝ) := by
      have hnat : (P_small.image π).card ≤
          ∑ q ∈ Qs, ((P_small.filter (fun z => denomQ K ω z = q)).image π).card := by
        calc (P_small.image π).card
            ≤ ((Qs.biUnion (fun q => P_small.filter (fun z => denomQ K ω z = q))).image π).card :=
              Finset.card_le_card (Finset.image_subset_image hPsmall_cov)
          _ = (Qs.biUnion (fun q => (P_small.filter (fun z => denomQ K ω z = q)).image π)).card := by
              congr 1; ext y
              simp only [Finset.mem_image, Finset.mem_biUnion]
              exact ⟨fun ⟨z, ⟨q, hq, hz⟩, hy⟩ => ⟨q, hq, z, hz, hy⟩,
                     fun ⟨q, hq, z, hz, hy⟩ => ⟨z, ⟨q, hq, hz⟩, hy⟩⟩
          _ ≤ _ := Finset.card_biUnion_le
      have hreal : ((P_small.image π).card : ℝ) ≤
          ∑ q ∈ Qs, (((P_small.filter (fun z => denomQ K ω z = q)).image π).card : ℝ) := by
        exact_mod_cast hnat
      calc ((P_small.image π).card : ℝ)
          ≤ ∑ _q ∈ Qs, (c_F * X₀ ^ m * Real.sqrt (n : ℝ)) := hreal.trans (Finset.sum_le_sum hsmall_q)
        _ = (Qs.card : ℝ) * (c_F * X₀ ^ m * Real.sqrt (n : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (⌈X₀⌉₊ : ℝ) * c_F * X₀ ^ m * Real.sqrt (n : ℝ) := by
            have : Qs.card = ⌈X₀⌉₊ := by simp [Qs]
            rw [this]; ring
    have hA₀_mul : A₀ * Real.sqrt (n : ℝ) =
        (⌈X₀⌉₊ : ℝ) * c_F * X₀ ^ m * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by
      dsimp [A₀]; ring
    linarith
  exact ⟨hcoord_bound false, hcoord_bound true⟩

/-! ### Section 9: §5.1 Homothety and `thm_5_6_of_thmA1` -/

private lemma isIntegral_natCast_ring {A : Type*} [CommRing A] (n : ℕ) :
    IsIntegral ℤ (n : A) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := A) (x := (n : ℤ)))

private lemma isIntegral_aeval_int (α : ℂ) (hα : IsIntegral ℤ α) (q : Polynomial ℤ) :
    IsIntegral ℤ (Polynomial.aeval α q) := by
  refine Polynomial.induction_on' q ?_ ?_
  · intro p₁ p₂ h₁ h₂
    rw [map_add]
    exact h₁.add h₂
  · intro k a
    rw [Polynomial.aeval_monomial]
    exact isIntegral_algebraMap.mul (hα.pow k)

private lemma exists_nat_div_isIntegral (α : ℂ) (hα0 : α ≠ 0) (hα : IsIntegral ℤ α) :
    ∃ f : ℕ, 1 ≤ f ∧ IsIntegral ℤ ((f : ℂ) / α) := by
  have hmain : ∀ (n : ℕ) (p : Polynomial ℤ), p.natDegree = n → p.Monic →
      Polynomial.aeval α p = 0 → ∃ f : ℕ, 1 ≤ f ∧ IsIntegral ℤ ((f : ℂ) / α) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hdeg hpM hpeval
      let q : Polynomial ℤ :=
        ∑ i ∈ Finset.range p.natDegree, Polynomial.monomial i (p.coeff (i + 1))
      have hqcoeff : ∀ k, q.coeff k = if k < p.natDegree then p.coeff (k + 1) else 0 := by
        intro k
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
      have hXp : Polynomial.X * q + Polynomial.C (p.coeff 0) = p := by
        ext k
        cases k with
        | zero => simp
        | succ k =>
          rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_succ, add_zero, hqcoeff]
          split_ifs with hk
          · rfl
          · symm
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      by_cases hp0 : p.coeff 0 = 0
      · have hdeg_pos : 0 < p.natDegree := by
          by_contra h0
          have hd0 : p.natDegree = 0 := by omega
          have hlead : p.coeff 0 = 1 := by
            have := hpM.leadingCoeff
            rwa [Polynomial.leadingCoeff, hd0] at this
          omega
        have hqdeg : q.natDegree = p.natDegree - 1 := by
          apply le_antisymm
          · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro m hm
            rw [hqcoeff]
            split_ifs with h <;> [omega; rfl]
          · apply Polynomial.le_natDegree_of_ne_zero
            rw [hqcoeff, if_pos (by omega)]
            have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
            rw [h1, ← Polynomial.leadingCoeff, hpM.leadingCoeff]
            norm_num
        have hqM : q.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hqdeg, hqcoeff, if_pos (by omega)]
          have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
          rw [h1]
          exact hpM.leadingCoeff
        have hqeval : Polynomial.aeval α q = 0 := by
          have h1 : Polynomial.X * q = p := by simpa [hp0] using hXp
          have h2 := congrArg (Polynomial.aeval α) h1
          simp only [map_mul, Polynomial.aeval_X, hpeval] at h2
          exact (mul_eq_zero.mp h2).resolve_left hα0
        exact ih (p.natDegree - 1) (by omega) q hqdeg hqM hqeval
      · have heval_eq : α * Polynomial.aeval α q + (p.coeff 0 : ℂ) = 0 := by
          have h := congrArg (Polynomial.aeval α) hXp
          simpa [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hpeval] using h
        have hdiv_eq : (-(p.coeff 0 : ℂ)) / α = Polynomial.aeval α q := by
          rw [div_eq_iff hα0]
          linear_combination -heval_eq
        have hint_q : IsIntegral ℤ (Polynomial.aeval α q) := isIntegral_aeval_int α hα q
        refine ⟨(p.coeff 0).natAbs, Int.natAbs_pos.mpr hp0, ?_⟩
        rcases Int.natAbs_eq (p.coeff 0) with hpos | hneg
        · have hC : ((p.coeff 0).natAbs : ℂ) / α = -(Polynomial.aeval α q) := by
            rw [← hdiv_eq]
            have h1 : ((p.coeff 0).natAbs : ℂ) = (p.coeff 0 : ℂ) := by
              simpa [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℂ) hpos.symm
            rw [h1]; ring
          rw [hC]
          exact hint_q.neg
        · have hC : ((p.coeff 0).natAbs : ℂ) / α = Polynomial.aeval α q := by
            rw [← hdiv_eq]
            have h1 : ((p.coeff 0).natAbs : ℂ) = -(p.coeff 0 : ℂ) := by
              have h0 : (p.coeff 0 : ℂ) = -((p.coeff 0).natAbs : ℂ) := by
                simpa [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℂ) hneg
              rw [h0, neg_neg]
            rw [h1]
          rw [hC]
          exact hint_q
  rcases hα with ⟨p, hpM, hpeval⟩
  exact hmain p.natDegree p rfl hpM hpeval

private lemma exists_homothety_intCoords
    (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0) :
    ∃ f₀ : ℕ, 1 ≤ f₀ ∧
      ∀ x : ℂ, ∀ hxK : x ∈ K, IsIntegral ℤ (⟨x, hxK⟩ : K) →
        HasIntCoords K ω ((f₀ : ℂ) * x) := by
  have hα0 : ω - conj ω ≠ 0 := by
    intro h
    have him : (ω - conj ω).im = 0 := by rw [h]; simp
    simp [Complex.conj_im] at him
    exact hωim him
  have hαint : IsIntegral ℤ (ω - conj ω) :=
    hωint.sub (hωint.map (starRingEnd ℂ).toIntAlgHom)
  obtain ⟨f₀, hf₀1, hf₀int⟩ := exists_nat_div_isIntegral (ω - conj ω) hα0 hαint
  refine ⟨f₀, hf₀1, ?_⟩
  intro x hxK hxint
  have hxintC : IsIntegral ℤ x := hxint.map K.val.toRingHom.toIntAlgHom
  have hyK : (f₀ : ℂ) * x ∈ K := K.mul_mem (K.natCast_mem f₀) hxK
  have hphi := phiCoords_coe K hconj ω hωK hωim hyK
  have hc2_eq : (coord₂ ω ((f₀ : ℂ) * x) : ℂ) =
      ((f₀ : ℂ) / (ω - conj ω)) * (x - conj x) := by
    rw [coord₂_eq_sub_conj_div ω hωim]
    simp only [map_mul, map_natCast]
    ring
  have hc2_int : IsIntegral ℤ (coord₂ ω ((f₀ : ℂ) * x) : ℂ) := by
    rw [hc2_eq]
    exact hf₀int.mul (hxintC.sub (hxintC.map (starRingEnd ℂ).toIntAlgHom))
  have hc1_eq : (coord₁ ω ((f₀ : ℂ) * x) : ℂ) =
      (f₀ : ℂ) * x - (coord₂ ω ((f₀ : ℂ) * x) : ℂ) * ω := by
    have := coord_decomp ω hωim ((f₀ : ℂ) * x)
    linear_combination -this
  have hc1_int : IsIntegral ℤ (coord₁ ω ((f₀ : ℂ) * x) : ℂ) := by
    rw [hc1_eq]
    exact ((isIntegral_natCast_ring f₀).mul hxintC).sub (hc2_int.mul hωint)
  exact ⟨by rw [hphi.1]; exact hc1_int, by rw [hphi.2]; exact hc2_int⟩

private lemma boxPt_mul_nat (K : IntermediateField ℚ ℂ) (R : ℝ) (f : ℕ) {x : ℂ}
    (hx : BoxPt K R x) : BoxPt K ((f : ℝ) * R) ((f : ℂ) * x) := by
  rcases hx with ⟨hxK, hxint, hσ⟩
  have hfxK : (f : ℂ) * x ∈ K := K.mul_mem (K.natCast_mem f) hxK
  refine ⟨hfxK, ?_, ?_⟩
  · have hEq : (⟨(f : ℂ) * x, hfxK⟩ : K) = (f : K) * ⟨x, hxK⟩ := Subtype.ext (by simp)
    rw [hEq]
    exact (isIntegral_natCast_ring f).mul hxint
  · intro σ
    have hEq : (⟨(f : ℂ) * x, hfxK⟩ : K) = (f : K) * ⟨x, hxK⟩ := Subtype.ext (by simp)
    simpa [hEq, map_mul, map_natCast, norm_mul] using
      mul_le_mul_of_nonneg_left (hσ σ) (Nat.cast_nonneg f)

private lemma simil_injective {γ : ℂ} (hγ : γ ≠ 0) (β : ℂ) :
    Function.Injective (simil γ β) := by
  intro x y h
  dsimp [simil] at h
  exact mul_left_cancel₀ hγ (add_right_cancel h)

/-- Theorem 5.6 (Coordinate projections), full uniform form from `ThmA1`:
for a fixed choice of integral nonreal generators `ω K` on the finite list `𝒦` of Theorem 4.10(1),
there exist `A₀ > 0`, `X₀ ≥ 2`, `n₁ ≥ 2` such that for every `P : Finset ℂ` with `n₁ ≤ P.card` and
`DistBound C P`, after a direct similarity `P' = P.image (simil γ β)` (combining Theorem 4.10(1)
with the §5.1 homothety `f₀`) placing `P'` in some `K ∈ 𝒦`:
1. each coordinate `coord₁ (ω K)` and `coord₂ (ω K)` takes at most `A₀ √n` values on `P'`, and
2. for every `X ≥ X₀`, each coordinate takes at most `√n / X²` values on
   `{z ∈ P' : X ≤ Q(z) H(z) < 2 X}`. -/
theorem thm_5_6_of_thmA1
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
                (coord₂ (ω K))).card : ℝ) ≤ Real.sqrt (P.card : ℝ) / X ^ 2 := by
  have hperK : ∀ K ∈ 𝒦,
      ∃ (f₀ : ℕ) (A₀_K X₀_K : ℝ) (n_K : ℕ),
        1 ≤ f₀ ∧ 0 < A₀_K ∧ 2 ≤ X₀_K ∧ 2 ≤ n_K ∧
        (∀ x : ℂ, ∀ hxK : x ∈ K, IsIntegral ℤ (⟨x, hxK⟩ : K) →
          HasIntCoords K (ω K) ((f₀ : ℂ) * x)) ∧
        ∃ (_ : FiniteDimensional ℚ K),
          ∀ (P' : Finset ℂ), n_K ≤ P'.card → DistBound C P' →
            c₁ * P'.card ≤ (coreIntSet K (ω K) ((f₀ : ℝ) * M) P').ncard →
            (∀ z ∈ P', z ∈ K) ∧
            ((P'.image (coord₁ (ω K))).card : ℝ) ≤ A₀_K * Real.sqrt (P'.card : ℝ) ∧
            ((P'.image (coord₂ (ω K))).card : ℝ) ≤ A₀_K * Real.sqrt (P'.card : ℝ) ∧
            ∀ (X : ℝ), X₀_K ≤ X →
              (((P'.filter (fun z => X ≤ (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z ∧
                (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z < 2 * X)).image
                  (coord₁ (ω K))).card : ℝ) ≤ Real.sqrt (P'.card : ℝ) / X ^ 2 ∧
              (((P'.filter (fun z => X ≤ (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z ∧
                (denomQ K (ω K) z : ℝ) * heightH K (ω K) P'.card z < 2 * X)).image
                  (coord₂ (ω K))).card : ℝ) ≤ Real.sqrt (P'.card : ℝ) / X ^ 2 := by
    intro K hK
    rcases h1.1 K hK with ⟨hfd, hconj, _hnr⟩
    haveI : FiniteDimensional ℚ K := hfd
    rcases hω K hK with ⟨hωK, hωint, hωim⟩
    obtain ⟨f₀, hf₀1, hf₀⟩ := exists_homothety_intCoords K hconj (ω K) hωK hωint hωim
    obtain ⟨A₀_K, n_proj, hA₀K, hn_proj, hproj⟩ :=
      thm_5_6_single_field_proj C hC K hconj (ω K) hωK hωint hωim c₁ ((f₀ : ℝ) * M) hc₁
    obtain ⟨X₀_K, n_tail, hX₀K, hn_tail, htail⟩ :=
      thm_5_6_single_field_tail C hC K hconj (ω K) hωK hωint hωim c₁ ((f₀ : ℝ) * M) hc₁
    obtain ⟨_J, n_52, h52⟩ :=
      thm_5_2_bound C hC K hconj (ω K) hωK hωint hωim c₁ ((f₀ : ℝ) * M) hc₁
    refine ⟨f₀, A₀_K, X₀_K, max n_proj (max n_tail n_52), hf₀1, hA₀K, hX₀K,
      le_trans hn_proj (le_max_left _ _), hf₀, hfd, ?_⟩
    intro P' hnP' hDB' hcore'
    have hK' : ∀ z ∈ P', z ∈ K := fun z hz =>
      (h52 P' (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnP') hDB' hcore' z hz).1
    have hpr := hproj P' (le_trans (le_max_left _ _) hnP') hDB' hcore'
    have htl := htail P' (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnP') hDB' hcore'
    exact ⟨hK', hpr.1, hpr.2, htl⟩
  let A_fn : IntermediateField ℚ ℂ → ℝ := fun K =>
    if hK : K ∈ 𝒦 then Classical.choose (Classical.choose_spec (hperK K hK)) else 0
  let X_fn : IntermediateField ℚ ℂ → ℝ := fun K =>
    if hK : K ∈ 𝒦 then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hperK K hK)))
    else 0
  let n_fn : IntermediateField ℚ ℂ → ℕ := fun K =>
    if hK : K ∈ 𝒦 then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hperK K hK))))
    else 0
  let A₀ : ℝ := 1 + ∑ K ∈ 𝒦, A_fn K
  let X₀ : ℝ := 2 + ∑ K ∈ 𝒦, X_fn K
  let n₁ : ℕ := 2 + ∑ K ∈ 𝒦, n_fn K
  have hA_nn : ∀ K ∈ 𝒦, 0 ≤ A_fn K := by
    intro K hK
    dsimp [A_fn]; rw [dif_pos hK]
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hperK K hK))))).2.1.le
  have hX_nn : ∀ K ∈ 𝒦, 0 ≤ X_fn K := by
    intro K hK
    dsimp [X_fn]; rw [dif_pos hK]
    linarith [(Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hperK K hK))))).2.2.1]
  have hA₀_pos : 0 < A₀ := by
    dsimp [A₀]
    have : 0 ≤ ∑ K ∈ 𝒦, A_fn K := Finset.sum_nonneg hA_nn
    linarith
  have hX₀_ge2 : 2 ≤ X₀ := by
    dsimp [X₀]
    have : 0 ≤ ∑ K ∈ 𝒦, X_fn K := Finset.sum_nonneg hX_nn
    linarith
  have hn₁_ge2 : 2 ≤ n₁ := Nat.le_add_right 2 _
  refine ⟨A₀, X₀, n₁, hA₀_pos, hX₀_ge2, hn₁_ge2, ?_⟩
  intro P hnP hDB
  obtain ⟨K, hK, γ, β, hγ, hboxcard⟩ := h1.2 P hDB
  let f₀ := Classical.choose (hperK K hK)
  let A₀_K := Classical.choose (Classical.choose_spec (hperK K hK))
  let X₀_K := Classical.choose (Classical.choose_spec (Classical.choose_spec (hperK K hK)))
  let n_K := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hperK K hK))))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (hperK K hK))))
  rcases hspec with ⟨hf₀1, _hA₀K, _hX₀K, _hnK, hf₀_coords, hfd, hK_prop⟩
  have hA_le : A₀_K ≤ A₀ := by
    have h1' : A_fn K ≤ ∑ K' ∈ 𝒦, A_fn K' := Finset.single_le_sum (f := A_fn) hA_nn hK
    have h2' : A_fn K = A₀_K := by dsimp [A_fn, A₀_K]; rw [dif_pos hK]
    dsimp [A₀]; linarith
  have hX_le : X₀_K ≤ X₀ := by
    have h1' : X_fn K ≤ ∑ K' ∈ 𝒦, X_fn K' := Finset.single_le_sum (f := X_fn) hX_nn hK
    have h2' : X_fn K = X₀_K := by dsimp [X_fn, X₀_K]; rw [dif_pos hK]
    dsimp [X₀]; linarith
  have hn_le : n_K ≤ n₁ := by
    have h1' : n_fn K ≤ ∑ K' ∈ 𝒦, n_fn K' :=
      Finset.single_le_sum (f := n_fn) (fun _ _ => Nat.zero_le _) hK
    have h2' : n_fn K = n_K := by dsimp [n_fn, n_K]; rw [dif_pos hK]
    dsimp [n₁]; omega
  let γ' : ℂ := (f₀ : ℂ) * γ
  let β' : ℂ := (f₀ : ℂ) * β
  have hf₀C : (f₀ : ℂ) ≠ 0 := by exact_mod_cast (by omega : f₀ ≠ 0)
  have hγ' : γ' ≠ 0 := mul_ne_zero hf₀C hγ
  let P' : Finset ℂ := P.image (simil γ' β')
  have hP'_card : P'.card = P.card :=
    Finset.card_image_of_injective P (simil_injective hγ' β')
  have hDB' : DistBound C P' := by
    unfold DistBound at hDB ⊢
    rw [hP'_card]
    have hDle : (D P' : ℝ) ≤ (D P : ℝ) := by exact_mod_cast h8_D_image_simil_le γ' β' P
    exact hDle.trans hDB
  have hcore' : c₁ * P'.card ≤ (coreIntSet K (ω K) ((f₀ : ℝ) * M) P').ncard := by
    let S_old : Set ℂ := {z | z ∈ P ∧
      BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)}
    have hsub : (simil γ' β') '' S_old ⊆ coreIntSet K (ω K) ((f₀ : ℝ) * M) P' := by
      intro w hw
      rcases hw with ⟨z, ⟨hzP, hbox⟩, rfl⟩
      have hsim : simil γ' β' z = (f₀ : ℂ) * simil γ β z := by dsimp [simil, γ', β']; ring
      refine ⟨Finset.mem_image_of_mem _ hzP, ?_, ?_⟩
      · rw [hsim, hP'_card, mul_assoc]
        exact boxPt_mul_nat K _ f₀ hbox
      · rw [hsim]
        rcases hbox with ⟨hxK, hxint, _⟩
        exact hf₀_coords (simil γ β z) hxK hxint
    have hfin : (coreIntSet K (ω K) ((f₀ : ℝ) * M) P').Finite :=
      P'.finite_toSet.subset fun _ h => h.1
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_image_of_injective S_old (simil_injective hγ' β')] at hle
    rw [hP'_card]
    exact hboxcard.trans (by exact_mod_cast hle)
  have hres := hK_prop P' (by rw [hP'_card]; exact le_trans hn_le hnP) hDB' hcore'
  refine ⟨K, hK, hfd, γ', β', hγ', hres.1, ?_, ?_, ?_⟩
  · rw [← hP'_card]
    exact hres.2.1.trans (mul_le_mul_of_nonneg_right hA_le (Real.sqrt_nonneg _))
  · rw [← hP'_card]
    exact hres.2.2.1.trans (mul_le_mul_of_nonneg_right hA_le (Real.sqrt_nonneg _))
  · intro X hX
    rw [← hP'_card]
    exact hres.2.2.2 X (le_trans hX_le hX)

end

end PlanarDistinctDistances
