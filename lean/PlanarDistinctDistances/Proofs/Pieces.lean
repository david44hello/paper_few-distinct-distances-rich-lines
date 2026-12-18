-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import PlanarDistinctDistances.Defs.Box
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# The box of `ℚ(ζ₅)` is not a union of few translated lattice pieces

Let `𝓑 = 𝓑_{ℚ(ζ₅)}(N, 1)`. Assume every translate `t + Γ` of a subgroup `Γ ⊂ ℂ` of rank at most two
meets `𝓑` in at most `c_b √N` points, and `|𝓑| ≥ c_l N` for `N ≥ 2`. If `𝓑` is covered by the pieces
`t + Γ` indexed by a finite family `F`, then `𝓑` is the union of its intersections with these pieces,
so `c_l N ≤ |𝓑| ≤ Σ_{p ∈ F} |𝓑 ∩ (t_p + Γ_p)| ≤ |F| max(c_b, 1) √N`, and dividing by `√N > 0` gives
`|F| ≥ (c_l / max(c_b, 1)) √N`.
-/

@[expose] public section

namespace PlanarDistinctDistances

/-- A set covered by the pieces `{z ∈ B | z - p.2 ∈ p.1}`, `p ∈ F`, has at most
`Σ_{p ∈ F} |{z ∈ B | z - p.2 ∈ p.1}|` elements. -/
theorem h9_ncard_le_sum_pieces (B : Set ℂ) (F : Finset (AddSubgroup ℂ × ℂ))
    (hcov : ∀ z ∈ B, ∃ p ∈ F, z - p.2 ∈ p.1) :
    B.ncard ≤ ∑ p ∈ F, ({z | z ∈ B ∧ z - p.2 ∈ p.1} : Set ℂ).ncard := by
  have heq : B = ⋃ p ∈ F, ({z | z ∈ B ∧ z - p.2 ∈ p.1} : Set ℂ) := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨p, hp, hzp⟩ := hcov z hz
      exact Set.mem_biUnion hp ⟨hz, hzp⟩
    · intro z hz
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hz
      obtain ⟨_, _, hzB, _⟩ := hz
      exact hzB
  exact (congrArg Set.ncard heq).le.trans (F.set_ncard_biUnion_le _)

/-- From `c N ≤ |F| C √N` with `C > 0`, `N > 0`, deduce `(c / C) √N ≤ |F|`. -/
theorem h9_div_bound (c C N k : ℝ) (hC : 0 < C) (hN : 0 < N) (h : c * N ≤ k * (C * Real.sqrt N)) :
    c / C * Real.sqrt N ≤ k := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hss : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  have h1 : c * Real.sqrt N * Real.sqrt N ≤ k * C * Real.sqrt N := by
    rw [mul_assoc c, hss, mul_assoc k]; exact h
  have h2 : c * Real.sqrt N ≤ k * C := le_of_mul_le_mul_right h1 hs
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  exact h2

theorem ex_7_5_pieces_of
    (hb : ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ (Γ : AddSubgroup ℂ), Module.rank ℤ Γ ≤ 2 → ∀ t : ℂ,
      (({z | z ∈ boxSet K5 N 1 ∧ z - t ∈ Γ} : Set ℂ).ncard : ℝ) ≤ c * Real.sqrt N)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, 2 ≤ N → c * N ≤ ((boxSet K5 N 1).ncard : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, 2 ≤ N →
      ∀ F : Finset (AddSubgroup ℂ × ℂ), (∀ p ∈ F, Module.rank ℤ p.1 ≤ 2) →
        (∀ z ∈ boxSet K5 N 1, ∃ p ∈ F, z - p.2 ∈ p.1) → c * Real.sqrt N ≤ F.card := by
  obtain ⟨cb, hcb⟩ := hb
  obtain ⟨cl, hcl, hlowN⟩ := hlow
  have hC : (0 : ℝ) < max cb 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨cl / max cb 1, div_pos hcl hC, ?_⟩
  intro N hN F hF hcov
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hsum : ((boxSet K5 N 1).ncard : ℝ) ≤ (F.card : ℝ) * (max cb 1 * Real.sqrt N) := by
    have h1 := h9_ncard_le_sum_pieces (boxSet K5 N 1) F hcov
    have h1' : ((boxSet K5 N 1).ncard : ℝ) ≤
        ∑ p ∈ F, (({z | z ∈ boxSet K5 N 1 ∧ z - p.2 ∈ p.1} : Set ℂ).ncard : ℝ) := by
      exact_mod_cast h1
    have h2 : ∀ p ∈ F, (({z | z ∈ boxSet K5 N 1 ∧ z - p.2 ∈ p.1} : Set ℂ).ncard : ℝ) ≤
        max cb 1 * Real.sqrt N := fun p hp =>
      (hcb N hN1 p.1 (hF p hp) p.2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg N))
    calc ((boxSet K5 N 1).ncard : ℝ)
        ≤ ∑ p ∈ F, (({z | z ∈ boxSet K5 N 1 ∧ z - p.2 ∈ p.1} : Set ℂ).ncard : ℝ) := h1'
      _ ≤ F.card • (max cb 1 * Real.sqrt N) := Finset.sum_le_card_nsmul _ _ _ h2
      _ = (F.card : ℝ) * (max cb 1 * Real.sqrt N) := by rw [nsmul_eq_mul]
  exact h9_div_bound cl (max cb 1) N F.card hC (by linarith) ((hlowN N hN).trans hsum)

end PlanarDistinctDistances
