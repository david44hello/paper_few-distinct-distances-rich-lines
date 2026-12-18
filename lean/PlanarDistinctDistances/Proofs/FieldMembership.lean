-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Set.Card

/-!
# Points of a set with few distances lie in a conjugation-stable field

* If `x, y, w` are three distinct points of a conjugation-stable field `K ⊂ ℂ` and `z` is
  equidistant from them, then `z ∈ K`: with `q = z - x`, `a = y - x`, `b = w - x`, the relations
  `|q| = |q - a|`, `|q| = |q - b|` read `q ā + a q̄ = a ā`, `q b̄ + b q̄ = b b̄`; eliminating `q̄`
  gives `q (b ā - a b̄) = a b (ā - b̄)`, and the coefficient `b ā - a b̄` is nonzero since `a ≠ b`.
* If more than `2 D(P)` points of `P` lie in `K`, a point `z ∈ P \ K` would, by pigeonhole on
  the distances from `z`, be equidistant from three of them, hence lie in `K`.
* Given the structure theorem, for large `n` the `≥ c₁ n` points it places in `K` (after a direct
  similarity, which does not increase `D`) exceed `2 D(P)`, so every point of `P` lies in `K`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace PlanarDistinctDistances

/-- Membership in the distance set. -/
theorem h8_dist_mem_distSet {P : Finset ℂ} {z w : ℂ} (hz : z ∈ P) (hw : w ∈ P) (hzw : z ≠ w) :
    dist z w ∈ distSet P := by
  classical
  simp only [distSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨(z, w), ⟨⟨hz, hw⟩, hzw⟩, rfl⟩

/-- `|q| = |q - a|` is the linear relation `q ā + a q̄ = a ā`. -/
theorem h8_perp_bisector {q a : ℂ} (h : ‖q‖ = ‖q - a‖) :
    q * conj a + a * conj q = a * conj a := by
  have h2 : q * conj q = (q - a) * conj (q - a) := by
    rw [Complex.mul_conj', Complex.mul_conj', h]
  rw [map_sub] at h2
  linear_combination h2

/-- The point `q` equidistant from `0, a, b` (distinct) is `a b (ā - b̄) / (b ā - a b̄)`. -/
theorem h8_center_formula {q a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (h1 : ‖q‖ = ‖q - a‖) (h2 : ‖q‖ = ‖q - b‖) :
    b * conj a - a * conj b ≠ 0 ∧
      q = a * b * (conj a - conj b) / (b * conj a - a * conj b) := by
  have e1 := h8_perp_bisector h1
  have e2 := h8_perp_bisector h2
  have key : q * (b * conj a - a * conj b) = a * b * (conj a - conj b) := by
    linear_combination b * e1 - a * e2
  have hD : b * conj a - a * conj b ≠ 0 := by
    intro hD
    rw [hD, mul_zero] at key
    have hc : conj a - conj b = 0 := by
      rcases mul_eq_zero.1 key.symm with h | h
      · exact absurd h (mul_ne_zero ha hb)
      · exact h
    exact hab ((starRingEnd ℂ).injective (sub_eq_zero.1 hc))
  exact ⟨hD, eq_div_of_mul_eq hD key⟩

/-- A point equidistant from three distinct points of a conjugation-stable field lies in it. -/
theorem h8_mem_of_equidistant (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) {x y w z : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) (hw : w ∈ K) (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (h1 : dist z x = dist z y) (h2 : dist z x = dist z w) : z ∈ K := by
  have ha : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have hb : w - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxw)
  have hab : y - x ≠ w - x := fun h => hyw (sub_left_inj.1 h)
  have hq1 : ‖z - x‖ = ‖z - x - (y - x)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm]
    exact h1
  have hq2 : ‖z - x‖ = ‖z - x - (w - x)‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm]
    exact h2
  obtain ⟨-, hq⟩ := h8_center_formula ha hb hab hq1 hq2
  have hA : y - x ∈ K := sub_mem hy hx
  have hB : w - x ∈ K := sub_mem hw hx
  have hA' : conj (y - x) ∈ K := hconj _ hA
  have hB' : conj (w - x) ∈ K := hconj _ hB
  have hzx : z - x ∈ K := by
    rw [hq]
    exact div_mem (mul_mem (mul_mem hA hB) (sub_mem hA' hB'))
      (sub_mem (mul_mem hB hA') (mul_mem hA hB'))
  have hsum := add_mem hx hzx
  rwa [add_sub_cancel] at hsum

theorem thm_5_2_field_proof (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) (P U : Finset ℂ)
    (hUP : U ⊆ P) (hUK : ∀ x ∈ U, x ∈ K) (hU : 2 * D P < U.card) : ∀ z ∈ P, z ∈ K := by
  classical
  intro z hz
  by_contra hzK
  have hmaps : ∀ x ∈ U, dist z x ∈ distSet P := fun x hx =>
    h8_dist_mem_distSet hz (hUP hx) (fun h => hzK (h ▸ hUK x hx))
  have hn : (distSet P).card * 2 < U.card := by
    rw [mul_comm]
    exact hU
  obtain ⟨r, -, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hn
  obtain ⟨x, hx, y, hy, w, hw, hxy, hxw, hyw⟩ := Finset.two_lt_card.1 hr
  simp only [Finset.mem_filter] at hx hy hw
  exact hzK (h8_mem_of_equidistant K hconj (hUK x hx.1) (hUK y hy.1) (hUK w hw.1) hxy hxw hyw
    (hx.2.trans hy.2.symm) (hx.2.trans hw.2.symm))

/-- A direct similarity does not increase the number of distinct distances. -/
theorem h8_D_image_simil_le (γ β : ℂ) (P : Finset ℂ) : D (P.image (simil γ β)) ≤ D P := by
  classical
  unfold D
  calc (distSet (P.image (simil γ β))).card
      ≤ ((distSet P).image (fun r => ‖γ‖ * r)).card := by
        apply Finset.card_le_card
        intro r hr
        simp only [distSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hr ⊢
        obtain ⟨⟨p', q'⟩, ⟨⟨hp', hq'⟩, hne⟩, rfl⟩ := hr
        obtain ⟨p, hp, rfl⟩ := hp'
        obtain ⟨q, hq, rfl⟩ := hq'
        refine ⟨dist p q, ⟨(p, q), ⟨⟨hp, hq⟩, fun h => hne (congrArg (simil γ β) h)⟩, rfl⟩, ?_⟩
        simp only [simil, dist_eq_norm]
        rw [show γ * p + β - (γ * q + β) = γ * (p - q) by ring, norm_mul]
    _ ≤ (distSet P).card := Finset.card_image_le

/-- For `n ≥ ⌈exp ((2C/c₁)²)⌉ + 1` one has `2 C n / √(log 2n) < c₁ n`. -/
theorem h8_threshold (C c₁ : ℝ) (hc₁ : 0 < c₁) (n : ℕ)
    (hn : ⌈Real.exp ((2 * C / c₁) ^ 2)⌉₊ + 1 ≤ n) :
    2 * C * n / Real.sqrt (Real.log (2 * n)) < c₁ * n := by
  have h2 : ((⌈Real.exp ((2 * C / c₁) ^ 2)⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hceil : Real.exp ((2 * C / c₁) ^ 2) ≤ ⌈Real.exp ((2 * C / c₁) ^ 2)⌉₊ := Nat.le_ceil _
  have hexp_pos := Real.exp_pos ((2 * C / c₁) ^ 2)
  have hnpos : (0 : ℝ) < n := by linarith
  have hexp : Real.exp ((2 * C / c₁) ^ 2) < 2 * n := by linarith
  have hlog : (2 * C / c₁) ^ 2 < Real.log (2 * n) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact hexp
  have hs : |2 * C / c₁| < Real.sqrt (Real.log (2 * n)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlog
  have hspos : 0 < Real.sqrt (Real.log (2 * n)) := lt_of_le_of_lt (abs_nonneg _) hs
  have hC : 2 * C < c₁ * Real.sqrt (Real.log (2 * n)) := by
    have h := lt_of_le_of_lt (le_abs_self _) hs
    rw [div_lt_iff₀ hc₁] at h
    linarith
  rw [div_lt_iff₀ hspos]
  have := mul_lt_mul_of_pos_right hC hnpos
  linarith

theorem thm_5_2_field_of_thmA1_proof (C c₁ M : ℝ) (hc₁ : 0 < c₁)
    (𝒦 : Finset (IntermediateField ℚ ℂ)) (h1 : ThmA1 C c₁ M 𝒦) :
    ∃ n₁ : ℕ, ∀ P : Finset ℂ, n₁ ≤ P.card → DistBound C P →
      ∃ K ∈ 𝒦, ∃ γ β : ℂ, γ ≠ 0 ∧
        c₁ * P.card ≤ ({z | z ∈ P ∧
          BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard ∧
        ∀ z ∈ P, simil γ β z ∈ K := by
  classical
  refine ⟨⌈Real.exp ((2 * C / c₁) ^ 2)⌉₊ + 1, fun P hn hP => ?_⟩
  obtain ⟨K, hK, γ, β, hγ, hgood⟩ := h1.2 P hP
  refine ⟨K, hK, γ, β, hγ, hgood, ?_⟩
  set G := P.filter (fun z =>
    BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)) with hG
  have hGset : ({z | z ∈ P ∧
      BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ) =
      ↑G := by
    ext z
    simp [G]
  rw [hGset, Set.ncard_coe_finset] at hgood
  have hinj : Function.Injective (simil γ β) := fun p q h => by
    simp only [simil] at h
    exact mul_left_cancel₀ hγ (add_right_cancel h)
  have hcardU : (G.image (simil γ β)).card = G.card := Finset.card_image_of_injective _ hinj
  have hbound := h8_threshold C c₁ hc₁ P.card hn
  have hDle := h8_D_image_simil_le γ β P
  have hlt : 2 * D (P.image (simil γ β)) < (G.image (simil γ β)).card := by
    rw [hcardU]
    have hD : (D P : ℝ) ≤ C * P.card / Real.sqrt (Real.log (2 * P.card)) := hP
    have hr : 2 * (C * P.card / Real.sqrt (Real.log (2 * P.card))) =
        2 * C * P.card / Real.sqrt (Real.log (2 * P.card)) := by ring
    have h2 : ((2 * D P : ℕ) : ℝ) < G.card := by
      push_cast
      linarith
    have h3 : 2 * D P < G.card := by exact_mod_cast h2
    omega
  intro z hz
  refine thm_5_2_field_proof K (h1.1 K hK).2.1 (P.image (simil γ β)) (G.image (simil γ β))
    (Finset.image_subset_image (Finset.filter_subset _ _)) ?_ hlt _ (Finset.mem_image_of_mem _ hz)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨hyK, -⟩ := (Finset.mem_filter.1 hy).2
  exact hyK

end PlanarDistinctDistances
