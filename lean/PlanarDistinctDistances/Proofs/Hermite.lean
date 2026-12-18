-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finiteness of number fields of bounded discriminant

Hermite's theorem: inside `ℂ`, only finitely many number fields have `log |disc K| ≤ T`.
Since `disc K ≠ 0`, the bound `log |disc K| ≤ T` gives `|disc K| ≤ exp T ≤ ⌈exp T⌉`, so the set
is contained in the finite set of number fields with `|disc K| ≤ ⌈exp T⌉` provided by Mathlib.
-/

@[expose] public section

namespace PlanarDistinctDistances

/-- A number field with `log |disc K| ≤ T` has `|disc K| ≤ ⌈exp T⌉`. -/
theorem h2_abs_discr_le_ceil_exp (K : Type*) [Field K] [NumberField K] (T : ℝ)
    (hlog : Real.log |(NumberField.discr K : ℝ)| ≤ T) :
    |NumberField.discr K| ≤ ((⌈Real.exp T⌉₊ : ℕ) : ℤ) := by
  have hpos : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast NumberField.discr_ne_zero K
  have h1 : |(NumberField.discr K : ℝ)| ≤ Real.exp T := by
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog
  have h2 : ((|NumberField.discr K| : ℤ) : ℝ) ≤ (((⌈Real.exp T⌉₊ : ℕ) : ℤ) : ℝ) := by
    push_cast
    exact h1.trans (Nat.le_ceil _)
  exact_mod_cast h2

/-- Hermite: the conjugation-stable number fields `K ⊂ ℂ` with `log |disc K| ≤ T` form a
finite set. -/
theorem lem_4_8_finite_proof (T : ℝ) :
    {K : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} |
      haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
      ConjStable K.1 ∧ Real.log |(NumberField.discr K : ℝ)| ≤ T}.Finite := by
  refine (NumberField.finite_of_discr_bdd ℂ ⌈Real.exp T⌉₊).subset ?_
  rintro ⟨K, hK⟩ ⟨-, hlog⟩
  let _ : NumberField K := @NumberField.mk _ _ inferInstance hK
  exact h2_abs_discr_le_ceil_exp K T hlog

end PlanarDistinctDistances
