-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic

/-!
# Arithmetic boxes

* `boxSet K N M`: the box `𝓑_K(N, M)` of algebraic integers `x ∈ 𝒪_K` with `|σ x| ≤ M N^{1/d}` for every
  embedding `σ : K → ℂ`, `d = [K : ℚ]`.
* `ζ₅ = e^{2πi/5}` and the field `K₅ = ℚ(ζ₅) ⊂ ℂ`.
-/

@[expose] public section

namespace PlanarDistinctDistances

/-- The arithmetic box `𝓑_K(N, M)`. -/
def boxSet (K : IntermediateField ℚ ℂ) (N M : ℝ) : Set ℂ :=
  {x | BoxPt K (M * N ^ ((1 : ℝ) / Module.finrank ℚ K)) x}

/-- `ζ₅ = e^{2πi/5}`. -/
noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The field `ℚ(ζ₅) ⊂ ℂ`. -/
noncomputable def K5 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zeta5}

end PlanarDistinctDistances
