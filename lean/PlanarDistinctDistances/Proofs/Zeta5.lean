-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Rotation by a primitive fifth root of unity

Let `ζ = exp(2πi/5)` and `K = ℚ(ζ)`. Since `ζ⁵ = 1`, `ζ` is an algebraic integer of `K`, and every
embedding `σ : K →+* ℂ` sends `ζ` to a fifth root of unity, so `|σ ζ| = 1`. Hence multiplication by
`ζ` preserves the property "algebraic integer of `K` with all conjugates of modulus at most `R`".
-/

@[expose] public section

namespace PlanarDistinctDistances

/-- `exp(2πi/5)` is a fifth root of unity. -/
theorem h4_zeta5_pow : Complex.exp (2 * Real.pi * Complex.I / 5) ^ 5 = 1 := by
  have h := (Complex.isPrimitiveRoot_exp 5 (by norm_num)).pow_eq_one
  simpa using h

/-- Multiplication by `ζ = exp(2πi/5)` maps the box points of `ℚ(ζ)` of radius `N^{1/4}` to
themselves. -/
theorem ex_7_5_rotation_proof (N : ℝ) (z : ℂ)
    (hz : BoxPt (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 5)})
      (N ^ ((1 : ℝ) / 4)) z) :
    BoxPt (IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 5)})
      (N ^ ((1 : ℝ) / 4)) (Complex.exp (2 * Real.pi * Complex.I / 5) * z) := by
  obtain ⟨hzK, hzint, hzbd⟩ := hz
  have hζK : Complex.exp (2 * Real.pi * Complex.I / 5) ∈
      IntermediateField.adjoin ℚ {Complex.exp (2 * Real.pi * Complex.I / 5)} :=
    IntermediateField.mem_adjoin_simple_self ℚ _
  have hpow : (⟨_, hζK⟩ : IntermediateField.adjoin ℚ
      {Complex.exp (2 * Real.pi * Complex.I / 5)}) ^ 5 = 1 :=
    Subtype.ext (by simpa using h4_zeta5_pow)
  refine ⟨mul_mem hζK hzK, ?_, ?_⟩
  · have hint : IsIntegral ℤ (⟨_, hζK⟩ : IntermediateField.adjoin ℚ
        {Complex.exp (2 * Real.pi * Complex.I / 5)}) :=
      IsIntegral.of_pow (by norm_num : 0 < 5) (by rw [hpow]; exact isIntegral_one)
    exact hint.mul hzint
  · intro σ
    have hσpow : (σ ⟨_, hζK⟩) ^ 5 = 1 := by rw [← map_pow, hpow, map_one]
    have hnorm : ‖σ ⟨_, hζK⟩‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hσpow (by norm_num)
    have hmul : σ ⟨_, mul_mem hζK hzK⟩ = σ ⟨_, hζK⟩ * σ ⟨z, hzK⟩ := by
      rw [← map_mul]; rfl
    rw [hmul, norm_mul, hnorm, one_mul]
    exact hzbd σ

end PlanarDistinctDistances
