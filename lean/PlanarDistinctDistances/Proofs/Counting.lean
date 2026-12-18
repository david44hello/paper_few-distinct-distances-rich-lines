-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting in a fractional ideal

Reduce directly modulo an integer multiple of the fractional ideal. The
product formula bounds the norm of a difference using all side lengths,
so the count does not require the box to be balanced.
-/

open NumberField Module
open scoped nonZeroDivisors

namespace PlanarDistinctDistances

noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- For nonzero `x ∈ I`, the ideal `(x) I⁻¹` is integral and has norm at least one. -/
private theorem norm_lower {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0)
    {x : F} (hx : x ∈ I) (h0 : x ≠ 0) :
    FractionalIdeal.absNorm I ≤ |Algebra.norm ℚ x| := by
  let J := FractionalIdeal.spanSingleton (𝓞 F)⁰ x
  have hJ : J ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr h0
  have hle : J * I⁻¹ ≤ 1 := by
    rw [← mul_inv_cancel₀ hI]
    exact mul_left_mono (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx)
  obtain ⟨A, hA⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have ha : (A : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [hA]
    exact mul_ne_zero hJ (inv_ne_zero hI)
  have hn : 1 ≤ (Ideal.absNorm A : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr (FractionalIdeal.coeIdeal_ne_zero.mp ha))
  have he : (A : FractionalIdeal (𝓞 F)⁰ F) * I = J := by
    rw [hA, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F)]
  change _ ≤ FractionalIdeal.absNorm J
  rw [← he, map_mul, FractionalIdeal.coeIdeal_absNorm]
  exact le_mul_of_one_le_left (FractionalIdeal.absNorm_nonneg _) hn

/-- Choose the first integer above twice the geometric mean of the
radii, adjusted for the norm of the ideal. -/
private theorem choose_modulus (d : ℕ) (hd : 0 < d) (A S : ℝ)
    (hA : 0 < A) (hle : A ≤ S) :
    ∃ n : ℕ, 0 < n ∧ 2 ^ d * S < (n : ℝ) ^ d * A ∧
      (n : ℝ) ^ d ≤ 3 ^ d * A⁻¹ * S := by
  let r := (S / A) ^ (d : ℝ)⁻¹
  have hr : 1 ≤ r := Real.one_le_rpow ((one_le_div hA).mpr hle) (by positivity)
  have hp : r ^ d = S / A :=
    Real.rpow_inv_natCast_pow (div_nonneg (hA.le.trans hle) hA.le) hd.ne'
  let n := ⌊2 * r⌋₊ + 1
  have hn : 2 * r < n := by simpa [n] using Nat.lt_floor_add_one (2 * r)
  have hn' : (n : ℝ) ≤ 3 * r := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * r by linarith)]
  refine ⟨n, Nat.succ_pos _, ?_, ?_⟩
  · rw [← div_lt_iff₀ hA, mul_div_assoc, ← hp, ← mul_pow]
    exact pow_lt_pow_left₀ hn (by linarith) hd.ne'
  · refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' d).trans_eq ?_
    rw [mul_pow, hp, div_eq_mul_inv]
    ring

private theorem diff_norm_le (s : InfinitePlace F → ℝ) {x y : F}
    (hx : ∀ w : InfinitePlace F, w x ≤ s w) (hy : ∀ w : InfinitePlace F, w y ≤ s w) :
    (↑|Algebra.norm ℚ (x - y)| : ℝ) ≤ 2 ^ finrank ℚ F * ∏ w, s w ^ w.mult := by
  rw [← InfinitePlace.prod_eq_abs_norm]
  calc
    _ ≤ ∏ w : InfinitePlace F, (2 * s w) ^ w.mult := by
      refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) ?_
      intro w _
      apply pow_le_pow_left₀ (apply_nonneg w _)
      rw [← w.norm_embedding_eq, map_sub, two_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [w.norm_embedding_eq, w.norm_embedding_eq]
      exact add_le_add (hx w) (hy w)
    _ = _ := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq]

private theorem same_residue {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0)
    (s : InfinitePlace F → ℝ) (n : ℕ)
    (hn : 2 ^ finrank ℚ F * (∏ w, s w ^ w.mult) <
      (n : ℝ) ^ finrank ℚ F * (FractionalIdeal.absNorm I : ℝ))
    (x y : I.coeToSubmodule) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ s w)
    (hy : ∀ w : InfinitePlace F, w (y : F) ≤ s w)
    (he : ModN.mkQ n x = ModN.mkQ n y) : x = y := by
  obtain ⟨u, hu⟩ := (Submodule.Quotient.eq (LinearMap.range (LinearMap.lsmul ℤ I.coeToSubmodule n))).mp he
  rw [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul] at hu
  by_contra hxy
  have hu0 : (u : F) ≠ 0 := by
    intro h
    have hz : u = 0 := Subtype.ext h
    rw [hz, smul_zero] at hu
    exact hxy (sub_eq_zero.mp hu.symm)
  have hdiff := congrArg I.coeToSubmodule.subtype hu
  rw [map_nsmul, map_sub, nsmul_eq_mul] at hdiff
  have hle := diff_norm_le s hx hy
  change (n : F) * (u : F) = (x : F) - (y : F) at hdiff
  rw [← hdiff, map_mul, Algebra.norm_natCast, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (n : ℚ) ^ finrank ℚ F), Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] at hle
  exact hn.not_ge ((mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (norm_lower hI u.prop hu0))
    (by positivity)).trans hle)

/-- The number of points is bounded by the volume factor divided by the
ideal norm, with constant `3 ^ [F : ℚ]`. -/
public theorem lem_5_3_proof (F : Type*) [Field F] [NumberField F] :
    ∃ c : ℝ, ∀ 𝔞 : FractionalIdeal (𝓞 F)⁰ F, 1 ≤ 𝔞 →
      ∀ s : InfinitePlace F → ℝ, (∀ w, 1 ≤ s w) →
        ({x : F | x ∈ 𝔞 ∧ ∀ w, w x ≤ s w} : Set F).Finite ∧
        (({x : F | x ∈ 𝔞 ∧ ∀ w, w x ≤ s w} : Set F).ncard : ℝ) ≤
          c * ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ)⁻¹ * ∏ w, s w ^ w.mult := by
  refine ⟨3 ^ finrank ℚ F, fun I hI s hs => ?_⟩
  have hI0 : I ≠ 0 := (lt_of_lt_of_le zero_lt_one hI).ne'
  have hpos : 0 < (FractionalIdeal.absNorm I : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hI0))
  have hle : (FractionalIdeal.absNorm I : ℝ) ≤ 1 := by
    have h1 := norm_lower hI0 (hI (FractionalIdeal.one_mem_one _)) one_ne_zero
    simpa using (Rat.cast_le (K := ℝ)).mpr h1
  have hS : 1 ≤ ∏ w, s w ^ w.mult :=
    Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hs w)
  obtain ⟨n, hn0, hn, hn'⟩ := choose_modulus (finrank ℚ F) finrank_pos _ _ hpos (hle.trans hS)
  have : NeZero n := ⟨hn0.ne'⟩
  let U := {x : F | x ∈ I ∧ ∀ w, w x ≤ s w}
  let f : U → ModN I.coeToSubmodule n := fun x => ModN.mkQ n (⟨x.val, x.prop.1⟩ : I.coeToSubmodule)
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : I.coeToSubmodule => (z : F))
      (same_residue hI0 s n hn ⟨x.val, x.prop.1⟩ ⟨y.val, y.prop.1⟩ x.prop.2 y.prop.2 he))
  have hr : finrank ℤ I.coeToSubmodule = finrank ℚ F :=
    (fractionalIdeal_rank F (Units.mk0 I hI0)).trans (RingOfIntegers.rank F)
  have hc := Nat.card_le_card_of_injective f hf
  rw [ModN.natCard_eq, hr] at hc
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective _ hf),
    le_trans (by exact_mod_cast hc) hn'⟩

end

end PlanarDistinctDistances
