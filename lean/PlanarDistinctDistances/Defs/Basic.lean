-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Basic definitions

The plane is `ℂ`. A planar point set is a `Finset ℂ`.

* `distSet P`, `D P`: the distinct positive distances of `P` and their number.
* Number fields `K ⊂ ℂ` are `IntermediateField ℚ ℂ` with `FiniteDimensional ℚ K`.
* `ConjStable K`, `Nonreal K`: `K` is mapped to itself by complex conjugation; `K ⊄ ℝ`.
* `BoxPt K R z`: `z ∈ 𝒪_K` and every conjugate `σ z` (`σ : K →+* ℂ`) has modulus at most `R`.
* `line a θ`: the line `{a + tθ : t ∈ ℝ}` through `a` with direction `θ`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace PlanarDistinctDistances

/-- The set of distinct positive distances `|p - q|`, `p ≠ q`, determined by `P`. -/
noncomputable def distSet (P : Finset ℂ) : Finset ℝ := by
  classical
  exact ((P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)).image (fun pq => dist pq.1 pq.2)

/-- `D(P)`: the number of distinct positive distances determined by `P`. -/
noncomputable def D (P : Finset ℂ) : ℕ := (distSet P).card

/-- `K ⊂ ℂ` is stable under complex conjugation. -/
def ConjStable (K : IntermediateField ℚ ℂ) : Prop := ∀ z ∈ K, conj z ∈ K

/-- `K ⊄ ℝ`. -/
def Nonreal (K : IntermediateField ℚ ℂ) : Prop := ∃ z ∈ K, z.im ≠ 0

/-- `z` is an algebraic integer of `K` all of whose conjugates `σ z`, `σ : K →+* ℂ`, have
modulus at most `R`. -/
def BoxPt (K : IntermediateField ℚ ℂ) (R : ℝ) (z : ℂ) : Prop :=
  ∃ h : z ∈ K, IsIntegral ℤ (⟨z, h⟩ : K) ∧ ∀ σ : K →+* ℂ, ‖σ ⟨z, h⟩‖ ≤ R

/-- The line through `a` with direction `θ` (a line when `θ ≠ 0`). -/
def line (a θ : ℂ) : Set ℂ := {z | ∃ t : ℝ, z = a + (t : ℂ) * θ}

/-- The direct similarity `z ↦ γ z + β`. -/
def simil (γ β : ℂ) (z : ℂ) : ℂ := γ * z + β

end PlanarDistinctDistances
