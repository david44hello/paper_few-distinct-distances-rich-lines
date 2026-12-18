-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Lattice
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Balancing a vector of `F²` by a unit

For a number field `F` and a nonzero `v ∈ F²`, some unit `η` of `𝓞 F` makes all the place norms
`‖ρ (η v)‖` comparable to the geometric mean `R(v)`, with a constant depending only on `F`.

The proof is Dirichlet's unit theorem: the logarithmic embedding of the units is a full lattice in
the hyperplane `∑_w e_w x_w = 0` (coordinates at `w ≠ w₀`), so every point of that hyperplane is
within bounded distance of the log-vector of a unit.
-/

@[expose] public section

namespace PlanarDistinctDistances

open NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem

/-- Every real vector `x` over the infinite places with `∑_w e_w x_w = 0` is, up to a bounded
error, minus the log-vector of a unit. -/
theorem h10_exists_unit_near (F : Type*) [Field F] [NumberField F] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : InfinitePlace F → ℝ, ∑ w, (w.mult : ℝ) * x w = 0 →
      ∃ η : (𝓞 F)ˣ, ∀ w : InfinitePlace F, |Real.log (w (η : F)) + x w| ≤ B := by
  classical
  let bR := (basisUnitLattice F).ofZLatticeBasis ℝ (unitLattice F)
  set C : ℝ := ∑ i, ‖bR i‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨Fintype.card (InfinitePlace F) * C, by positivity, ?_⟩
  intro x hx
  let y : logSpace F := fun w => -((w.val.mult : ℝ) * x w.val)
  have hfl : (ZSpan.floor bR y : logSpace F) ∈ unitLattice F := by
    have hspan : Submodule.span ℤ (Set.range bR) = unitLattice F :=
      Module.Basis.ofZLatticeBasis_span ℝ (unitLattice F) (basisUnitLattice F)
    rw [← hspan]
    exact (ZSpan.floor bR y).2
  obtain ⟨u, -, hu⟩ := Submodule.mem_map.mp hfl
  refine ⟨Additive.toMul u, ?_⟩
  set η : (𝓞 F)ˣ := Additive.toMul u with hη
  have hnorm : ‖y - (ZSpan.floor bR y : logSpace F)‖ ≤ C := by
    rw [← ZSpan.fract_apply]; exact ZSpan.norm_fract_le bR y
  have hcomp : ∀ w : {w : InfinitePlace F // w ≠ w₀},
      |(w.val.mult : ℝ) * (Real.log (w.val (η : F)) + x w.val)| ≤ C := by
    intro w
    have h1 := (norm_le_pi_norm (y - (ZSpan.floor bR y : logSpace F)) w).trans hnorm
    rw [← hu] at h1
    have h2 : (y - (logEmbedding F).toIntLinearMap u) w
        = -((w.val.mult : ℝ) * (Real.log (w.val (η : F)) + x w.val)) := by
      have : u = Additive.ofMul η := rfl
      rw [this]
      simp only [y, Pi.sub_apply, AddMonoidHom.coe_toIntLinearMap, logEmbedding_component]
      ring
    rwa [h2, Real.norm_eq_abs, abs_neg] at h1
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (η : F)) + x w) = 0 := by
    simp only [mul_add, Finset.sum_add_distrib, hx, sum_mult_mul_log, add_zero]
  have hcard : (Fintype.card {w : InfinitePlace F // w ≠ w₀} : ℝ)
      ≤ Fintype.card (InfinitePlace F) := by
    exact_mod_cast Fintype.card_subtype_le _
  intro w
  have habs : |Real.log (w (η : F)) + x w| ≤ |(w.mult : ℝ) * (Real.log (w (η : F)) + x w)| := by
    rw [abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) one_le_mult
  refine habs.trans ?_
  by_cases hw : w = w₀
  · subst hw
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_eq_zero_iff_eq_neg] at hsum
    rw [hsum, abs_neg]
    calc |∑ w : {w : InfinitePlace F // w ≠ w₀},
            (w.val.mult : ℝ) * (Real.log (w.val (η : F)) + x w.val)|
        ≤ ∑ w : {w : InfinitePlace F // w ≠ w₀},
            |(w.val.mult : ℝ) * (Real.log (w.val (η : F)) + x w.val)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : {w : InfinitePlace F // w ≠ w₀}, C := Finset.sum_le_sum fun w _ => hcomp w
      _ = Fintype.card {w : InfinitePlace F // w ≠ w₀} * C := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ Fintype.card (InfinitePlace F) * C := mul_le_mul_of_nonneg_right hcard hC0
  · calc _ ≤ C := hcomp ⟨w, hw⟩
      _ ≤ Fintype.card (InfinitePlace F) * C := by
          refine le_mul_of_one_le_left hC0 ?_
          exact_mod_cast Fintype.card_pos

/-- The place norm of a nonzero vector is positive. -/
theorem h10_placeNorm_pos {F : Type*} [Field F] [NumberField F] (w : InfinitePlace F)
    {v : F × F} (hv : v ≠ 0) : 0 < placeNorm w v := by
  unfold placeNorm
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    exact lt_max_of_lt_right (pos_iff.mpr h2)
  · exact lt_max_of_lt_left (pos_iff.mpr h1)

/-- Scaling by `η` multiplies the place norm by `w η`. -/
theorem h10_placeNorm_smul {F : Type*} [Field F] (w : InfinitePlace F) (η : F) (v : F × F) :
    placeNorm w (η * v.1, η * v.2) = w η * placeNorm w v := by
  unfold placeNorm
  simp only [map_mul]
  exact (mul_max_of_nonneg _ _ (apply_nonneg _ _)).symm

/-- `R(v) = exp((1/m) ∑_w e_w log ‖ρ_w v‖)` for `v ≠ 0`. -/
theorem h10_sizeR_eq_exp {F : Type*} [Field F] [NumberField F] {v : F × F} (hv : v ≠ 0) :
    sizeR F v = Real.exp ((∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (placeNorm w v)) /
      Module.finrank ℚ F) := by
  unfold sizeR
  have hprod : ∏ w : InfinitePlace F, placeNorm w v ^ w.mult
      = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (placeNorm w v)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul, Real.exp_log (h10_placeNorm_pos w hv)]
  rw [hprod, ← Real.exp_mul, mul_one_div]

theorem lem_5_4_proof (F : Type*) [Field F] [NumberField F] :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ v : F × F, v ≠ 0 → ∃ η : (𝓞 F)ˣ, ∀ w : InfinitePlace F,
      κ⁻¹ * sizeR F v ≤ placeNorm w (((η : 𝓞 F) : F) * v.1, ((η : 𝓞 F) : F) * v.2) ∧
      placeNorm w (((η : 𝓞 F) : F) * v.1, ((η : 𝓞 F) : F) * v.2) ≤ κ * sizeR F v := by
  obtain ⟨B, hB0, hB⟩ := h10_exists_unit_near F
  refine ⟨Real.exp B, Real.one_le_exp_iff.mpr hB0, ?_⟩
  intro v hv
  set L : ℝ := (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (placeNorm w v)) /
    Module.finrank ℚ F with hL
  have hm : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast sum_mult_eq
  have hzero : ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (placeNorm w v) - L) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, hL]
    field_simp
    ring
  obtain ⟨η, hη⟩ := hB (fun w => Real.log (placeNorm w v) - L) hzero
  refine ⟨η, fun w => ?_⟩
  have hR := h10_sizeR_eq_exp hv
  rw [← hL] at hR
  have hpn : placeNorm w (((η : 𝓞 F) : F) * v.1, ((η : 𝓞 F) : F) * v.2)
      = Real.exp (L + (Real.log (w (η : F)) + (Real.log (placeNorm w v) - L))) := by
    rw [h10_placeNorm_smul, show L + (Real.log (w (η : F)) + (Real.log (placeNorm w v) - L))
      = Real.log (w (η : F)) + Real.log (placeNorm w v) by ring, Real.exp_add,
      Real.exp_log (pos_at_place η w), Real.exp_log (h10_placeNorm_pos w hv)]
  have hb := abs_le.mp (hη w)
  rw [hpn, hR, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
  constructor
  · exact Real.exp_le_exp.mpr (by linarith [hb.1])
  · exact Real.exp_le_exp.mpr (by linarith [hb.2])

end PlanarDistinctDistances
