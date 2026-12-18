-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic

/-!
# Almost all points in one box from dyadic projection bounds

The weight `W` represents the denominator times the height. On a slice
`X ≤ W < 2X`, the product of the two projection bounds controls the number
of points. Summing the slices and clearing the remaining denominators gives
a single integer dilation, uniform in the point set and the field.
-/

namespace PlanarDistinctDistances

noncomputable section

open Finset

private theorem projection_product (U : Finset ℂ) (s t : ℂ → ℝ)
    (hinj : Set.InjOn (fun z => (s z, t z)) (↑U : Set ℂ)) (n X : ℝ) (hn : 0 ≤ n)
    (hs : ((U.image s).card : ℝ) ≤ Real.sqrt n / X ^ 2)
    (ht : ((U.image t).card : ℝ) ≤ Real.sqrt n / X ^ 2) :
    (U.card : ℝ) ≤ n / X ^ 4 := by
  have hp : U.card ≤ ((U.image s) ×ˢ (U.image t)).card :=
    card_le_card_of_injOn (fun z => (s z, t z))
      (fun _ hz => mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩) hinj
  rw [card_product] at hp
  calc
    _ ≤ ((U.image s).card : ℝ) * (U.image t).card := by exact_mod_cast hp
    _ ≤ Real.sqrt n / X ^ 2 * (Real.sqrt n / X ^ 2) :=
      mul_le_mul hs ht (by positivity) (by positivity)
    _ = _ := by rw [← sq, div_pow, Real.sq_sqrt hn, ← pow_mul]

/-- Finite induction on the number of remaining scales. The constant two
is uniform because doubling the threshold divides the bound by sixteen. -/
private theorem tail_count (P : Finset ℂ) (W : ℂ → ℝ) (X₀ : ℝ)
    (h : ∀ X : ℝ, X₀ ≤ X →
      ((P.filter (fun z => X ≤ W z ∧ W z < 2 * X)).card : ℝ) ≤ (P.card : ℝ) / X ^ 4)
    (T : ℝ) (hT : 0 < T) (hT₀ : X₀ ≤ T) :
    ((P.filter (fun z => T ≤ W z)).card : ℝ) ≤ 2 * P.card / T ^ 4 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ z ∈ P, W z < 2 ^ k * T := by
    rcases P.eq_empty_or_nonempty with rfl | hP
    · exact ⟨0, by simp⟩
    obtain ⟨x, _, hx⟩ := P.exists_max_image W hP
    obtain ⟨k, hpow⟩ := pow_unbounded_of_one_lt (W x / T) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨k, fun z hz => (hx z hz).trans_lt ((div_lt_iff₀ hT).mp hpow)⟩
  induction k generalizing T with
  | zero =>
    rw [card_filter_eq_zero_iff.mpr (fun z hz => not_le.mpr (by simpa using hk z hz)),
      Nat.cast_zero]
    positivity
  | succ k ih =>
    let U := P.filter (fun z => T ≤ W z ∧ W z < 2 * T)
    let V := P.filter (fun z => 2 * T ≤ W z)
    have hsub : P.filter (fun z => T ≤ W z) ⊆ U ∪ V := by
      intro z hz
      obtain ⟨hp, hw⟩ := mem_filter.mp hz
      rcases lt_or_ge (W z) (2 * T) with hl | hh
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, hw, hl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, hh⟩)
    have hv : (V.card : ℝ) ≤ 2 * P.card / (2 * T) ^ 4 :=
      ih _ (by positivity) (by linarith) (fun z hz => by
        rw [← mul_assoc, ← pow_succ]
        exact hk z hz)
    calc
      _ ≤ (U.card : ℝ) + V.card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le U V)
      _ ≤ (P.card : ℝ) / T ^ 4 + 2 * P.card / (2 * T) ^ 4 := add_le_add (h T hT₀) hv
      _ ≤ _ := by field_simp; linarith

private theorem clear_multiple {K : IntermediateField ℚ ℂ} {q m : ℕ} {z : ℂ}
    {B W T R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hw : W ≤ T) (hd : q ∣ m)
    (hb : BoxPt K (q * B * W * R) (q * z)) :
    BoxPt K (m * B * T * R) (m * z) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.cast_mul (α := ℂ), mul_comm (q : ℂ), mul_assoc (k : ℂ)]
  obtain ⟨hz, hi, he⟩ := hb
  let a : K := ⟨q * z, hz⟩
  refine ⟨K.mul_mem (K.natCast_mem _) hz, ?_, ?_⟩
  · change IsIntegral ℤ ((k : K) * a)
    exact (isIntegral_natCast k).mul hi
  · intro σ
    change ‖σ ((k : K) * a)‖ ≤ _
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    calc
      _ ≤ (k : ℝ) * (q * B * W * R) := mul_le_mul_of_nonneg_left (he σ) (by positivity)
      _ = (q : ℝ) * k * B * W * R := by ring
      _ ≤ _ := by gcongr

/-- The short deduction of the almost-all conclusion. Only the products
of the projection counts and the explicit denominator and size bounds enter. -/
public theorem thm_6_1_of_projections_proof (X₀ B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ M : ℝ, ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
      (P : Finset ℂ) (s t W : ℂ → ℝ),
      Set.InjOn (fun z => (s z, t z)) (↑P : Set ℂ) →
      (∀ z ∈ P, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ W z ∧
        BoxPt K (q * B * W z * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (q * z)) →
      (∀ X : ℝ, X₀ ≤ X →
        let S := P.filter (fun z => X ≤ W z ∧ W z < 2 * X)
        ((S.image s).card : ℝ) ≤ Real.sqrt P.card / X ^ 2 ∧
        ((S.image t).card : ℝ) ≤ Real.sqrt P.card / X ^ 2) →
      (1 - ε) * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (m * z)} : Set ℂ).ncard := by
  classical
  let T := max X₀ (max 1 (2 / ε))
  have hT₀ : X₀ ≤ T := le_max_left _ _
  have hT₁ : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 0 < T := by linarith
  have hεT : 2 ≤ ε * T ^ 4 := by
    have h₁ : 2 / ε ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    have h₂ : T ≤ T ^ 4 := by
      simpa using pow_le_pow_right₀ hT₁ (show 1 ≤ 4 by decide)
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (h₁.trans h₂)
  let m := Nat.factorial ⌊T⌋₊
  refine ⟨m, Nat.factorial_pos _, m * B * T, ?_⟩
  intro K _ P s t W hinj hbox hproj
  have ht := tail_count P W X₀ (fun X hX => by
    obtain ⟨hs, ht⟩ := hproj X hX
    exact projection_product _ s t (hinj.mono (filter_subset _ _)) _ _ (by positivity) hs ht)
    T hT hT₀
  have htail : ((P.filter (fun z => T ≤ W z)).card : ℝ) ≤ ε * P.card := by
    refine ht.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    rw [mul_right_comm ε]
    exact mul_le_mul_of_nonneg_right hεT (by positivity)
  let V := P.filter (fun z => ¬ T ≤ W z)
  have hsum : ((P.filter (fun z => T ≤ W z)).card : ℝ) + V.card = P.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := P) (fun z => T ≤ W z))
  refine le_trans (b := (V.card : ℝ)) (by linarith) ?_
  rw [← Set.ncard_coe_finset V]
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard ?_ (P.finite_toSet.subset (fun _ hx => hx.1))
  intro z hz
  obtain ⟨hp, hw⟩ := mem_filter.mp hz
  obtain ⟨q, hq, hqw, hb⟩ := hbox z hp
  have hwT := (lt_of_not_ge hw).le
  exact ⟨hp, clear_multiple hB (by positivity) hwT
    (Nat.dvd_factorial hq (Nat.le_floor (hqw.trans hwT))) hb⟩

end

end PlanarDistinctDistances
