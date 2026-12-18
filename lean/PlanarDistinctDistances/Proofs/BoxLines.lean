-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Box
import PlanarDistinctDistances.Proofs.Lines
import PlanarDistinctDistances.Proofs.Box
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Sizes and sections of arithmetic boxes

For a nonempty section we subtract one of its own points. Differences then
belong both to the ring of integers and to the direction subgroup, even if
the translating vector lies outside the field.
-/

open NumberField Module
open scoped ComplexConjugate

namespace PlanarDistinctDistances

noncomputable section

variable {K : IntermediateField ℚ ℂ}

private def embedInt (K : IntermediateField ℚ ℂ) : 𝓞 K →ₗ[ℤ] ℂ :=
  (K.val.toRingHom.comp (algebraMap (𝓞 K) K)).toAddMonoidHom.toIntLinearMap

private theorem embedInt_injective (K : IntermediateField ℚ ℂ) :
    Function.Injective (embedInt K) :=
  K.val.injective.comp RingOfIntegers.coe_injective

/-- Lift a bounded family in the plane to the submodule of algebraic integers
whose images lie in `U`. The rank of this submodule controls the count. -/
private theorem count_in_module [NumberField K]
    (U : Submodule ℤ ℂ) (R : ℝ) (hR : 0 ≤ R) (A : Set ℂ)
    (f : A → ℂ) (hf : Function.Injective f)
    (hm : ∀ x, f x ∈ U) (hb : ∀ x, BoxPt K R (f x)) :
    A.Finite ∧ (A.ncard : ℝ) ≤ (1 + 2 * R) ^ finrank ℤ (U.comap (embedInt K)) := by
  let S := U.comap (embedInt K)
  choose hK hi hb' using hb
  let g : A → S := fun x => ⟨⟨⟨f x, hK x⟩, hi x⟩, hm x⟩
  have hg : Function.Injective g := by
    intro x y e
    exact hf (congrArg (fun z : S => embedInt K z.val) e)
  have h := bounded_integer_count S R hR g hg hb'
  exact ⟨Set.finite_coe_iff.mp h.1, h.2⟩

private theorem count_translate [FiniteDimensional ℚ K] (U : Submodule ℤ ℂ)
    (k : ℕ) (hk : Module.rank ℤ U ≤ k) (R : ℝ) (hR : 0 ≤ R) (A : Set ℂ)
    (hm : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ U) (hb : ∀ x ∈ A, BoxPt K R x) :
    (A.ncard : ℝ) ≤ (1 + 4 * R) ^ k := by
  let : NumberField K := @NumberField.mk _ _ inferInstance inferInstance
  rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp only [Set.ncard_empty, Nat.cast_zero]
    positivity
  let S := U.comap (embedInt K)
  have hS : finrank ℤ S ≤ k := by
    apply finrank_le_of_rank_le
    have e := Submodule.equivMapOfInjective (embedInt K) (embedInt_injective K) S
    rw [e.rank_eq]
    exact (Submodule.rank_mono (Submodule.map_comap_le _ _)).trans hk
  let f : A → ℂ := fun x => x.val - y
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (sub_left_inj.mp e)
  have h := (count_in_module (K := K) U (2 * R) (by positivity) A f hf
    (fun x => hm x x.prop y hy) (fun x => box_sub_double (hb x x.prop) (hb y hy))).2
  rw [show 2 * (2 * R) = 4 * R by ring] at h
  exact h.trans (pow_le_pow_right₀ (by linarith) hS)

private theorem scale_bound {A N d k : ℝ} (hA : 0 ≤ A) (hN : 1 ≤ N)
    (hd : 0 < d) (hk : 0 ≤ k) :
    (1 + A * N ^ (1 / d)) ^ k ≤ (1 + A) ^ k * N ^ (k / d) := by
  have hN' : 0 ≤ N := by linarith
  have h := Real.one_le_rpow hN (show 0 ≤ 1 / d by positivity)
  calc
    _ ≤ ((1 + A) * N ^ (1 / d)) ^ k := by
      apply Real.rpow_le_rpow (by positivity) _ hk
      rw [add_mul, one_mul]
      exact add_le_add_left h _
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN',
        show 1 / d * k = k / d by ring]

/-- Packing in the full ring of integers gives finiteness as well as the bound. -/
public theorem thm_7_1_card_upper_proof (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (M : ℝ) (hM : 1 ≤ M) :
    ∃ c : ℝ, ∀ N : ℝ, 2 ≤ N → (boxSet K N M).Finite ∧ ((boxSet K N M).ncard : ℝ) ≤ c * N := by
  let : NumberField K := @NumberField.mk _ _ inferInstance inferInstance
  let d : ℝ := finrank ℚ K
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  refine ⟨(1 + 2 * M) ^ d, fun N hN => ?_⟩
  have hM' : 0 ≤ M := by linarith
  have hN' : 1 ≤ N := by linarith
  let R := M * N ^ (1 / d)
  have hR : 0 ≤ R := by unfold R; positivity
  let S := (⊤ : Submodule ℤ ℂ).comap (embedInt K)
  have hS : finrank ℤ S ≤ finrank ℚ K := S.finrank_le.trans_eq (RingOfIntegers.rank K)
  obtain ⟨hfin, hb⟩ := count_in_module (K := K) ⊤ R hR (boxSet K N M)
    Subtype.val Subtype.val_injective (fun _ => Submodule.mem_top) (fun x => x.prop)
  refine ⟨hfin, hb.trans ?_⟩
  calc
    _ ≤ (1 + 2 * R) ^ finrank ℚ K := pow_le_pow_right₀ (by linarith) hS
    _ = (1 + 2 * M * N ^ (1 / d)) ^ d := by
      rw [← Real.rpow_natCast, mul_assoc]
    _ ≤ _ := by
      simpa only [div_self hd.ne', Real.rpow_one] using
        scale_bound (A := 2 * M) (by positivity) hN' hd hd.le

/-- Along any one line containing two distinct field points, conjugation
acts on all differences from a fixed point by the same nonzero scalar. -/
private theorem line_scalar (h : ConjStable K) {a θ x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hxy : x ≠ y) (hx' : x ∈ line a θ) (hy' : y ∈ line a θ) :
    ∃ c : K, c ≠ 0 ∧ ∀ z ∈ line a θ, conj (z - y) = (c : ℂ) * (z - y) := by
  have h0 := sub_ne_zero.mpr hxy
  let c : K := ⟨conj (x - y) / (x - y), K.div_mem (h _ (K.sub_mem hx hy)) (K.sub_mem hx hy)⟩
  refine ⟨c, ?_, fun z hz => ?_⟩
  · have hc : (c : ℂ) ≠ 0 := div_ne_zero ((map_ne_zero _).mpr h0) h0
    exact fun e => hc (by rw [e]; rfl)
  · change conj (z - y) = conj (x - y) / (x - y) * (z - y)
    rw [div_mul_eq_mul_div, eq_div_iff h0]
    obtain ⟨u, rfl⟩ := hx'
    obtain ⟨v, rfl⟩ := hy'
    obtain ⟨w, rfl⟩ := hz
    simp only [map_sub, map_add, map_mul, Complex.conj_ofReal]
    ring

private theorem line_bound [FiniteDimensional ℚ K] (h : ConjStable K) (hnr : Nonreal K)
    (R : ℝ) (hR : 0 ≤ R) (A : Set ℂ) (hb : ∀ z ∈ A, BoxPt K R z)
    (a θ : ℂ) (hl : ∀ z ∈ A, z ∈ line a θ) :
    (A.ncard : ℝ) ≤ (1 + 4 * Real.sqrt (finrank ℚ K) * R) ^ ((finrank ℚ K : ℝ) / 2) := by
  by_cases hA : A.Subsingleton
  · have : Finite A := hA.finite
    have h1 : (A.ncard : ℝ) ≤ 1 := by
      exact_mod_cast Set.ncard_le_one_iff_subsingleton.mpr hA
    exact h1.trans (Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity))
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hA
  obtain ⟨c, hc, he⟩ := line_scalar h (hb x hx).choose (hb y hy).choose hxy (hl x hx) (hl y hy)
  let f : A → ℂ := fun z => z.val - y
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (sub_left_inj.mp e)
  have H := card_axis h hnr c hc R 1 hR zero_le_one f hf (fun z => he z (hl z z.prop))
    (fun z => by rw [mul_one]; exact box_sub_double (hb z z.prop) (hb y hy))
  simpa only [Nat.card_coe_set_eq, mul_one] using H

/-- This estimate is uniform in the direction and the base point of the line. -/
public theorem rem_7_6_proof (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (hnr : Nonreal K) (M : ℝ) (hM : 1 ≤ M) :
    ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ a θ : ℂ, θ ≠ 0 →
      (({z | z ∈ boxSet K N M ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤ c * Real.sqrt N := by
  let d : ℝ := finrank ℚ K
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  have hm : 0 ≤ M := by linarith
  let B := 4 * Real.sqrt d * M
  refine ⟨(1 + B) ^ (d / 2), fun N hN a θ _ => ?_⟩
  let R := M * N ^ (1 / d)
  have hR : 0 ≤ R := by unfold R; positivity
  let A := {z | z ∈ boxSet K N M ∧ z ∈ line a θ}
  have hb := line_bound hconj hnr R hR A (fun _ hz => hz.1) a θ (fun _ hz => hz.2)
  refine hb.trans ?_
  change (1 + 4 * Real.sqrt d * (M * N ^ (1 / d))) ^ (d / 2) ≤ _
  rw [← mul_assoc, Real.sqrt_eq_rpow N]
  have hs := scale_bound (A := B) (by unfold B; positivity) hN hd
    (show 0 ≤ d / 2 by positivity)
  rwa [show d / 2 / d = 1 / 2 by field_simp] at hs

private theorem quartic_bound (hd : finrank ℚ K5 = 4)
    (N : ℝ) (hN : 1 ≤ N) (U : Submodule ℤ ℂ) (k : ℕ)
    (hk : Module.rank ℤ U ≤ k) (hk4 : k ≤ 4)
    (A : Set ℂ) (hA : A ⊆ boxSet K5 N 1)
    (hm : ∀ x ∈ A, ∀ y ∈ A, x - y ∈ U) :
    (A.ncard : ℝ) ≤ 5 ^ (4 : ℕ) * N ^ ((k : ℝ) / 4) := by
  have : FiniteDimensional ℚ K5 := Module.finite_of_finrank_eq_succ hd
  have hbox : ∀ x ∈ A, BoxPt K5 (N ^ ((1 : ℝ) / 4)) x := by
    intro x hx
    have hb : BoxPt K5 (1 * N ^ ((1 : ℝ) / finrank ℚ K5)) x := hA hx
    simpa only [hd, one_mul, Nat.cast_ofNat] using hb
  refine (count_translate U k hk _ (by positivity) A hm hbox).trans ?_
  rw [← Real.rpow_natCast]
  refine (scale_bound (A := 4) (by norm_num) hN (by norm_num) (by positivity)).trans ?_
  rw [Real.rpow_natCast, show (1 : ℝ) + 4 = 5 by norm_num]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk4) (by positivity)

/-- Restricting a rational subspace to integral scalars preserves its rank. -/
public theorem ex_7_5_a_proof : ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ (U : Submodule ℚ K5) (x₀ : K5),
    (({z | z ∈ boxSet K5 N 1 ∧ ∃ h : z ∈ K5, (⟨z, h⟩ : K5) - x₀ ∈ U} : Set ℂ).ncard : ℝ) ≤
      c * N ^ ((Module.finrank ℚ U : ℝ) / 4) := by
  have hd := ex_7_5_field_proof.2.2
  have : FiniteDimensional ℚ K5 := Module.finite_of_finrank_eq_succ hd
  refine ⟨5 ^ (4 : ℕ), fun N hN U x₀ => ?_⟩
  let V := U.map K5.val.toLinearMap
  have hv : Module.rank ℤ (V.restrictScalars ℤ) ≤ finrank ℚ U := by
    change Module.rank ℤ V ≤ _
    rw [← IsFractionRing.rank_right_eq ℤ ℚ V, finrank_eq_rank]
    exact rank_map_le _ _
  refine quartic_bound hd N hN _ _ hv (U.finrank_le.trans_eq hd) _ (fun _ hx => hx.1) ?_
  intro x hx y hy
  obtain ⟨px, hpx⟩ := hx.2
  obtain ⟨py, hpy⟩ := hy.2
  refine ⟨(⟨x, px⟩ : K5) - ⟨y, py⟩, ?_, rfl⟩
  simpa only [sub_sub_sub_cancel_right] using! U.sub_mem hpx hpy

/-- Intersect the group directly with the ring of integers. This works
without any finite generation condition on the original group. -/
public theorem ex_7_5_b_proof : ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ (Γ : AddSubgroup ℂ), Module.rank ℤ Γ ≤ 2 → ∀ t : ℂ,
    (({z | z ∈ boxSet K5 N 1 ∧ z - t ∈ Γ} : Set ℂ).ncard : ℝ) ≤ c * Real.sqrt N := by
  refine ⟨5 ^ (4 : ℕ), fun N hN Γ hΓ t => ?_⟩
  rw [Real.sqrt_eq_rpow, show (1 : ℝ) / 2 = (↑(2 : ℕ) : ℝ) / 4 by norm_num]
  refine quartic_bound ex_7_5_field_proof.2.2 N hN Γ.toIntSubmodule 2 ?_ (by norm_num)
    _ (fun _ hx => hx.1) ?_
  · simpa only [Nat.cast_ofNat] using! hΓ
  · intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using! Γ.sub_mem hx.2 hy.2

/-- Specialization of the uniform line estimate. -/
public theorem ex_7_5_c_proof : ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ a θ : ℂ, θ ≠ 0 →
    (({z | z ∈ boxSet K5 N 1 ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤ c * Real.sqrt N := by
  have : FiniteDimensional ℚ K5 := Module.finite_of_finrank_eq_succ ex_7_5_field_proof.2.2
  exact rem_7_6_proof K5 ex_7_5_field_proof.1 ex_7_5_field_proof.2.1 1 le_rfl

end

end PlanarDistinctDistances
