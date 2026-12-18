-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The size of a vector of `F²` over the infinite places

For a number field `F` of degree `m`, the infinite places `w` of `F` are the embeddings `ρ : F → ℂ` up to
complex conjugation, with `w x = |ρ x|` and weight `w.mult` (`1` for a real place, `2` for a complex one).
For `v = (v₁, v₂) ∈ F²`, `‖ρ v‖ = max (w v₁) (w v₂)` and
`R(v) = (∏_w ‖ρ v‖^{e_w})^{1/m}`.
-/

@[expose] public section

namespace PlanarDistinctDistances

open NumberField

/-- `‖ρ v‖ = max(|ρ v₁|, |ρ v₂|)` at the infinite place `w`. -/
noncomputable def placeNorm {F : Type*} [Field F] (w : InfinitePlace F) (v : F × F) : ℝ :=
  max (w v.1) (w v.2)

/-- `R(v) = (∏_w ‖ρ v‖^{e_w})^{1/m}`, `m = [F : ℚ]`. -/
noncomputable def sizeR (F : Type*) [Field F] [NumberField F] (v : F × F) : ℝ :=
  (∏ w : InfinitePlace F, placeNorm w v ^ w.mult) ^ ((1 : ℝ) / Module.finrank ℚ F)

end PlanarDistinctDistances
