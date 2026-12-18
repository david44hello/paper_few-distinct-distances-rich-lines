-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Structure
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Price's boxes

Price's Definition 1.2 (L. Price, *A proof of the planar Erdős distinct distances conjecture*, preprint,
hexagon:2612.03581v1, Definition 1.2 "Box"): a box of parameter `T` and degree `d` for a point set of size `n`
consists, after a direct similarity, of a conjugation-stable field `K ⊂ ℂ` of degree `d`, a fractional ideal
`𝔞 ≠ 0` of `K`, and positive radii `R_σ`, the same at conjugate embeddings, satisfying `log |disc K| ≤ T` and
`∏_σ R_σ ≤ n e^T N_K 𝔞`. Every point `z` in the new coordinates belongs to `K`, satisfies `|σ z| ≤ R_σ` for each
`σ : K → ℂ`, and has an integer `1 ≤ m_z ≤ e^T` with `m_z z ∈ 𝔞`.

* `PriceBoxIn V T K γ β`: the set `V` admits a box of parameter `T` with field `K` after the direct similarity
  `z ↦ γ z + β` (the degree is `[K : ℚ]`).
* `Prop47 C`: the conclusion of Proposition 4.7 (Bounded box) for the distance constant `C`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors
open NumberField

namespace PlanarDistinctDistances

/-- `V` admits a box of parameter `T` (Price's Definition 1.2) with field `K`, after the direct similarity
`z ↦ γ z + β`. -/
def PriceBoxIn (V : Finset ℂ) (T : ℝ) (K : IntermediateField ℚ ℂ) (γ β : ℂ) : Prop :=
  ∃ hK : FiniteDimensional ℚ K,
    haveI : NumberField K := @NumberField.mk _ _ inferInstance hK
    γ ≠ 0 ∧ ConjStable K ∧ Real.log |(NumberField.discr K : ℝ)| ≤ T ∧
    ∃ 𝔞 : FractionalIdeal (𝓞 K)⁰ K, 𝔞 ≠ 0 ∧
    ∃ R : (K →+* ℂ) → ℝ, (∀ σ, 0 < R σ) ∧ (∀ σ, R ((starRingEnd ℂ).comp σ) = R σ) ∧
      ∏ σ, R σ ≤ V.card * Real.exp T * ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) ∧
      ∀ z ∈ V, ∃ h : simil γ β z ∈ K,
        (∀ σ : K →+* ℂ, ‖σ ⟨simil γ β z, h⟩‖ ≤ R σ) ∧
        ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧ (m : K) * ⟨simil γ β z, h⟩ ∈ 𝔞

/-- Proposition 4.7 (Bounded box) for the distance constant `C`: there are `T_*`, `c_* > 0` and `n_*` such that
every `P` with `|P| ≥ n_*` and `D(P) ≤ C n/√(log 2n)` has a subset `P_*`, `|P_*| ≥ c_* |P|`, that admits, after a
direct similarity, a box of parameter `T_*` and degree at most `(log T_*)^3`. -/
def Prop47 (C : ℝ) : Prop :=
  ∃ Tstar cstar : ℝ, 0 < cstar ∧ ∃ nstar : ℕ, ∀ P : Finset ℂ, nstar ≤ P.card → DistBound C P →
    ∃ Pstar ⊆ P, cstar * P.card ≤ Pstar.card ∧
      ∃ (K : IntermediateField ℚ ℂ) (γ β : ℂ), PriceBoxIn Pstar Tstar K γ β ∧
        (Module.finrank ℚ K : ℝ) ≤ Real.log Tstar ^ 3

end PlanarDistinctDistances
