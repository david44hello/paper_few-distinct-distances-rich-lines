-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.PriceBox
import PlanarDistinctDistances.Proofs.Hermite

/-!
# Normalizing a box by a single application of Minkowski's theorem

For radii `R σ` of a box using the fractional ideal `I`, apply the convex
body theorem to `I⁻¹` with radii inversely proportional to `R σ`. The norm
of `I` in the box volume cancels the norm of `I⁻¹` in the lattice covolume.
A nonzero element of the resulting body controls all conjugates at once.
A common integer factor then clears the remaining pointwise denominators.
-/

open NumberField Module MeasureTheory
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped nonZeroDivisors NNReal ENNReal

namespace PlanarDistinctDistances

noncomputable section

section Multiplier

variable {F : Type*} [Field F] [NumberField F]

omit [NumberField F] in
private theorem radius_mk (R : (F →+* ℂ) → ℝ)
    (hc : ∀ σ, R ((starRingEnd ℂ).comp σ) = R σ) (σ : F →+* ℂ) :
    R (InfinitePlace.mk σ).embedding = R σ := by
  rcases InfinitePlace.embedding_mk_eq σ with h | h
  · rw [h]
  · rw [h]
    exact hc σ

/-- Convert a product over embeddings to one over infinite places. -/
private theorem radius_prod (R : (F →+* ℂ) → ℝ)
    (hc : ∀ σ, R ((starRingEnd ℂ).comp σ) = R σ) :
    (∏ w : InfinitePlace F, R w.embedding ^ w.mult) = ∏ σ, R σ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk R]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun σ hσ => ?_
  rw [← (Finset.mem_filter.mp hσ).2]
  exact radius_mk R hc σ

/-- Test Minkowski's volume inequality using real-valued bounds. -/
private theorem multiplier_exists (I : FractionalIdeal (𝓞 F)⁰ F) (hi : I ≠ 0)
    (D : ℝ≥0) (hD : minkowskiBound F 1 < D)
    (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w)
    (hvol : ((FractionalIdeal.absNorm I : ℝ)⁻¹ * D) < ∏ w, f w ^ w.mult) :
    ∃ a ∈ I⁻¹, a ≠ 0 ∧ ∀ w : InfinitePlace F, w a < f w := by
  classical
  let J := Units.mk0 I⁻¹ (inv_ne_zero hi)
  let g : InfinitePlace F → ℝ≥0 := fun w => ⟨f w, (hf w).le⟩
  have hi' : 0 ≤ (FractionalIdeal.absNorm I : ℝ) :=
    Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
  have he : minkowskiBound F J =
      ENNReal.ofReal (FractionalIdeal.absNorm I : ℝ)⁻¹ * minkowskiBound F 1 := by
    unfold minkowskiBound
    rw [volume_fundamentalDomain_fractionalIdealLatticeBasis F J,
      volume_fundamentalDomain_fractionalIdealLatticeBasis F 1,
      Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one,
      one_mul, mul_assoc]
    simp only [J, Units.val_mk0, map_inv₀, Rat.cast_inv]
  have hprod : ENNReal.ofReal (∏ w, f w ^ w.mult) = ↑(∏ w, g w ^ w.mult) := by
    have hfg : ∀ w, f w = (g w : ℝ) := fun _ => rfl
    simp_rw [hfg, ← NNReal.coe_pow, ← NNReal.coe_prod, ENNReal.ofReal_coe_nnreal]
  apply exists_ne_zero_mem_ideal_lt F (f := g) J
  rw [he, convexBodyLT_volume]
  calc
    _ ≤ ENNReal.ofReal ((FractionalIdeal.absNorm I : ℝ)⁻¹ * D) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hi'), ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right hD.le _
    _ < ENNReal.ofReal (∏ w, f w ^ w.mult) :=
      (ENNReal.ofReal_lt_ofReal_iff (Finset.prod_pos fun w _ => pow_pos (hf w) _)).mpr hvol
    _ ≤ _ := by
      rw [hprod]
      apply le_mul_of_one_le_left (by exact bot_le)
      exact_mod_cast one_le_convexBodyLTFactor F

/-- A single constant suffices for all degrees and discriminants at this parameter. -/
private def scale (T : ℝ) : ℝ :=
  1 + (boundOfDiscBdd ⌈Real.exp T⌉₊ : ℝ) * Real.exp T

private theorem one_le_scale (T : ℝ) : 1 ≤ scale T :=
  le_add_of_nonneg_right (by positivity)

private theorem normalized_volume (T : ℝ) (R : (F →+* ℂ) → ℝ) (hR : ∀ σ, 0 < R σ)
    (hc : ∀ σ, R ((starRingEnd ℂ).comp σ) = R σ) (m A : ℝ)
    (hm : 0 < m) (ha : 0 < A) (hv : ∏ σ, R σ ≤ m * Real.exp T * A) :
    A⁻¹ * (boundOfDiscBdd ⌈Real.exp T⌉₊ : ℝ) <
      ∏ w : InfinitePlace F, (scale T * m ^ (1 / (finrank ℚ F : ℝ)) / R w.embedding) ^ w.mult := by
  let B : ℝ := boundOfDiscBdd ⌈Real.exp T⌉₊
  have hd : finrank ℚ F ≠ 0 := finrank_pos.ne'
  have hscale : B * Real.exp T < scale T ^ finrank ℚ F :=
    lt_of_lt_of_le (lt_add_of_pos_left _ zero_lt_one) (le_self_pow₀ (one_le_scale T) hd)
  simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    radius_prod R hc, mul_pow, one_div, Real.rpow_inv_natCast_pow hm.le hd]
  rw [lt_div_iff₀ (Finset.prod_pos fun σ _ => hR σ)]
  change A⁻¹ * B * _ < _
  calc
    _ ≤ A⁻¹ * B * (m * Real.exp T * A) :=
      mul_le_mul_of_nonneg_left hv (by unfold B; positivity)
    _ = B * Real.exp T * m := by field_simp
    _ < _ := mul_lt_mul_of_pos_right hscale hm

private theorem small_inverse (T : ℝ) (hdisc : Real.log |(NumberField.discr F : ℝ)| ≤ T)
    (I : FractionalIdeal (𝓞 F)⁰ F) (hi : I ≠ 0)
    (R : (F →+* ℂ) → ℝ) (hR : ∀ σ, 0 < R σ)
    (hc : ∀ σ, R ((starRingEnd ℂ).comp σ) = R σ)
    (m : ℝ) (hm : 0 < m) (hv : ∏ σ, R σ ≤ m * Real.exp T * (FractionalIdeal.absNorm I : ℝ)) :
    ∃ a ∈ I⁻¹, a ≠ 0 ∧ ∀ σ : F →+* ℂ,
      ‖σ a‖ * R σ ≤ scale T * m ^ (1 / (finrank ℚ F : ℝ)) := by
  have ha : 0 < (FractionalIdeal.absNorm I : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hi))
  have hs := zero_lt_one.trans_le (one_le_scale T)
  have hD := minkowskiBound_lt_boundOfDiscBdd (h2_abs_discr_le_ceil_exp F T hdisc)
  obtain ⟨a, hai, ha0, hal⟩ := multiplier_exists I hi _ hD _
    (fun w => div_pos (by positivity) (hR w.embedding))
    (normalized_volume T R hR hc m _ hm ha hv)
  refine ⟨a, hai, ha0, fun σ => ?_⟩
  have h := hal (InfinitePlace.mk σ)
  rw [radius_mk R hc, InfinitePlace.apply] at h
  exact ((lt_div_iff₀ (hR σ)).mp h).le

/-- The common denominator can be any positive common multiple of the
individual denominators. -/
private theorem integral_scaled {I : FractionalIdeal (𝓞 F)⁰ F} (hi : I ≠ 0)
    {a x : F} (ha : a ∈ I⁻¹) {m D : ℕ} (hm : (m : F) * x ∈ I) (hd : m ∣ D) :
    IsIntegral ℤ ((D : F) * a * x) := by
  have h := (FractionalIdeal.mem_inv_iff hi).mp ha _ hm
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp h
  have hint := b.isIntegral_coe
  rw [hb] at hint
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.cast_mul]
  convert (isIntegral_natCast k).mul hint using 1
  ring

end Multiplier

/-- A direct similarity simultaneously gives integral coordinates and
bounds all conjugates, uniformly in the field. -/
public theorem lem_4_8_norm_proof (T : ℝ) :
    ∃ M : ℝ, ∀ (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ), 2 ≤ V.card →
      PriceBoxIn V T K γ β →
      ∃ γ' β' : ℂ, γ' ≠ 0 ∧ ∀ z ∈ V,
        BoxPt K (M * (V.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ' β' z) := by
  let D := Nat.factorial ⌊Real.exp T⌋₊
  refine ⟨D * scale T, fun V K γ β hV hbox => ?_⟩
  obtain ⟨hK, hbox⟩ := hbox
  let : NumberField K := @NumberField.mk _ _ inferInstance hK
  obtain ⟨hγ, _, hdisc, I, hi, R, hR, hc, hv, hpts⟩ := hbox
  have hm : 0 < (V.card : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨a, hai, ha, hb⟩ := small_inverse T hdisc I hi R hR hc _ hm hv
  let u : K := (D : K) * a
  have hu0 : u ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne') ha
  have hu : (u : ℂ) ≠ 0 := fun e => hu0 (Subtype.ext e)
  refine ⟨(u : ℂ) * γ, (u : ℂ) * β, mul_ne_zero hu hγ, fun z hz => ?_⟩
  rw [show simil ((u : ℂ) * γ) ((u : ℂ) * β) z = (u : ℂ) * simil γ β z by
    unfold simil
    ring]
  obtain ⟨hzK, hzR, m, hm0, hmT, hmI⟩ := hpts z hz
  have hd : m ∣ D := Nat.dvd_factorial hm0 (Nat.le_floor hmT)
  refine ⟨K.mul_mem u.prop hzK, integral_scaled hi hai hmI hd, fun σ => ?_⟩
  let x : K := ⟨simil γ β z, hzK⟩
  change ‖σ ((D : K) * a * x)‖ ≤ _
  rw [map_mul, map_mul, map_natCast, norm_mul, norm_mul, Complex.norm_natCast,
    mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hzR σ) (norm_nonneg _)).trans (hb σ)) (Nat.cast_nonneg _)

end

end PlanarDistinctDistances
