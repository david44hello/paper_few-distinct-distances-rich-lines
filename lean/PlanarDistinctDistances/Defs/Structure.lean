-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic

/-!
# The structural conclusions of Theorem 4.10

* `ThmA1 C c₁ M 𝒦`: the conclusion of Theorem 4.10 (1) for the distance constant `C`, with
  constants `c₁, M` and a finite list `𝒦` of nonreal conjugation-stable number fields.
* `ThmA23 c P`: the conclusions of Theorem 4.10 (2) and (3) for the set `P` with constant `c`.
-/

@[expose] public section

namespace PlanarDistinctDistances

/-- The distance hypothesis `D(P) ≤ C n / √(log (2n))`, `n = |P|`. -/
def DistBound (C : ℝ) (P : Finset ℂ) : Prop :=
  (D P : ℝ) ≤ C * P.card / Real.sqrt (Real.log (2 * P.card))

/-- Theorem 4.10 (1): every finite `P` with `D(P) ≤ C n/√(log 2n)` has, after a direct similarity
`z ↦ γ z + β`, at least `c₁ n` points in `𝒪_K` for some `K ∈ 𝒦`, all conjugates of modulus at most
`M n^{1/d}`, `d = [K : ℚ]`; every `K ∈ 𝒦` is a nonreal conjugation-stable number field. -/
def ThmA1 (C c₁ M : ℝ) (𝒦 : Finset (IntermediateField ℚ ℂ)) : Prop :=
  (∀ K ∈ 𝒦, FiniteDimensional ℚ K ∧ ConjStable K ∧ Nonreal K) ∧
  ∀ P : Finset ℂ, DistBound C P →
    ∃ K ∈ 𝒦, ∃ γ β : ℂ, γ ≠ 0 ∧
      c₁ * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard

/-- Theorem 4.10 (2) and (3) for `P` with constant `c`: some line contains at least `c √n` points
of `P`; and for each of two non-parallel directions there are at least `c √n` distinct parallel lines,
each containing at least `c √n` points of `P`. -/
def ThmA23 (c : ℝ) (P : Finset ℂ) : Prop :=
  (∃ a θ : ℂ, θ ≠ 0 ∧ c * Real.sqrt P.card ≤ ({z | z ∈ P ∧ z ∈ line a θ} : Set ℂ).ncard) ∧
  ∃ θ₁ θ₂ : ℂ, θ₁ ≠ 0 ∧ θ₂ ≠ 0 ∧ (θ₂ / θ₁).im ≠ 0 ∧
    ∀ θ ∈ ({θ₁, θ₂} : Set ℂ), ∃ S : Set (Set ℂ), S.Finite ∧
      (∀ ℓ ∈ S, ∃ a : ℂ, ℓ = line a θ) ∧ c * Real.sqrt P.card ≤ S.ncard ∧
      ∀ ℓ ∈ S, c * Real.sqrt P.card ≤ ({z | z ∈ P ∧ z ∈ ℓ} : Set ℂ).ncard

end PlanarDistinctDistances
