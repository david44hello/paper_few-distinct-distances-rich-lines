-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.PriceBox

/-!
# Propositions 3.9 and 4.5 as predicates

Here `L = log(2n)` and `W = log L` for the size `n` of the original set.

* `Prop39 C δ`: Proposition 3.9 (Fixed-coefficient Assertion B) for the distance constant `C` and the fixed
  `δ`, with the subset constant `c_B = 1/5` that the paper allows.
* `Prop45 C`: Proposition 4.5 (Assertion `C_C`) for the distance constant `C`, without its last two sentences
  (the field of the new box and the form of the coordinate change), which a weaker premise does not need.
-/

@[expose] public section

namespace PlanarDistinctDistances

/-- Proposition 3.9 for `C` and `δ`: for all sufficiently large `n`, every `P` with `|P| = n` and
`D(P) ≤ C n/√L` has a subset of size at least `n/5` admitting a box of parameter `L^δ` and degree at most
`100 W²`, with `L = log 2n`, `W = log L` of the original size. -/
def Prop39 (C δ : ℝ) : Prop :=
  ∃ nB : ℕ, ∀ P : Finset ℂ, nB ≤ P.card → DistBound C P →
    ∃ P' ⊆ P, (P.card : ℝ) / 5 ≤ P'.card ∧ ∃ (K : IntermediateField ℚ ℂ) (γ β : ℂ),
      PriceBoxIn P' (Real.log (2 * P.card) ^ δ) K γ β ∧
      (Module.finrank ℚ K : ℝ) ≤ 100 * Real.log (Real.log (2 * P.card)) ^ 2

/-- Proposition 4.5 for `C`: there are `δ₀ > 0`, `C₀ ≥ 0` and `T₃` such that if `D(P) ≤ C n/√L` and `P` admits a
box of parameter `T` and degree `d ≤ (log T)³` with `T₃ ≤ T ≤ L^{δ₀}`, then a subset of size at least
`n (1 - C₀/(log T)⁴)` admits a box of parameter `√T` and degree at most `(log √T)³`. -/
def Prop45 (C : ℝ) : Prop :=
  ∃ δ₀ C₀ T₃ : ℝ, 0 < δ₀ ∧ 0 ≤ C₀ ∧
    ∀ (P : Finset ℂ) (T : ℝ) (K : IntermediateField ℚ ℂ) (γ β : ℂ),
      DistBound C P → PriceBoxIn P T K γ β → (Module.finrank ℚ K : ℝ) ≤ Real.log T ^ 3 →
      T₃ ≤ T → T ≤ Real.log (2 * P.card) ^ δ₀ →
      ∃ P' ⊆ P, (P.card : ℝ) * (1 - C₀ / Real.log T ^ 4) ≤ P'.card ∧
        ∃ (K' : IntermediateField ℚ ℂ) (γ' β' : ℂ), PriceBoxIn P' (Real.sqrt T) K' γ' β' ∧
          (Module.finrank ℚ K' : ℝ) ≤ Real.log (Real.sqrt T) ^ 3

end PlanarDistinctDistances
