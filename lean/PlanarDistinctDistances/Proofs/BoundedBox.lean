-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Assertions

/-!
# Iterating the box improvement

Write the parameter as `exp t` and halve `t` at each step. The allowed
cumulative loss, expressed as a fraction of the original set, is
`C₀ / (15 t^4)`. Halving `t` increases this allowance by exactly
`C₀ / t^4`, which covers the loss at the current step. This makes
the retained proportion and the distance bound available throughout
the induction, including the last step.
-/

open NumberField Real

namespace PlanarDistinctDistances

noncomputable section

/-- Enlarging the parameter preserves all the box conditions. -/
private theorem enlarge_box {P : Finset ℂ} {K : IntermediateField ℚ ℂ}
    {γ β : ℂ} {T U : ℝ} (h : PriceBoxIn P T K γ β) (htu : T ≤ U) :
    PriceBoxIn P U K γ β := by
  obtain ⟨hK, h⟩ := h
  let : NumberField K := @NumberField.mk _ _ inferInstance hK
  obtain ⟨hg, hc, hd, I, hi, R, hR, hconj, hv, hp⟩ := h
  refine ⟨hK, hg, hc, hd.trans htu, I, hi, R, hR, hconj, hv.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr htu) (Nat.cast_nonneg _))
      (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg I))
  · intro z hz
    obtain ⟨hzK, hb, m, hm, hmT, hmI⟩ := hp z hz
    exact ⟨hzK, hb, m, hm, hmT.trans (exp_le_exp.mpr htu), hmI⟩

private def sizeLog (P : Finset ℂ) : ℝ := log (2 * (P.card : ℝ))

/-- Taking a large subset changes the logarithmic scale by a bounded amount. -/
private theorem subset_log {P Q : Finset ℂ} (hlarge : 100 ≤ sizeLog P)
    (hQ : (P.card : ℝ) / 10 ≤ Q.card) :
    1 ≤ sizeLog Q ∧ sizeLog P ≤ sizeLog Q ^ 2 := by
  unfold sizeLog at *
  have hp : 0 < (P.card : ℝ) := by
    linarith [Real.log_le_self (show 0 ≤ 2 * (P.card : ℝ) by positivity)]
  have hq : 0 < (Q.card : ℝ) := by linarith
  have h := Real.log_le_log (show 0 < 2 * (P.card : ℝ) by positivity)
    (show 2 * (P.card : ℝ) ≤ 10 * (2 * (Q.card : ℝ)) by linarith)
  rw [Real.log_mul (x := 10) (by norm_num) (by positivity)] at h
  have h10 := Real.log_le_self (show (0 : ℝ) ≤ 10 by norm_num)
  have he : 90 ≤ log (2 * (Q.card : ℝ)) := by linarith
  exact ⟨by linarith, by nlinarith [sq_nonneg (log (2 * (Q.card : ℝ)) - 1)]⟩

private theorem subset_dist {C : ℝ} {P Q : Finset ℂ} (hC : 1 ≤ C) (hd : DistBound C P)
    (hsub : Q ⊆ P) (hQ : (P.card : ℝ) / 10 ≤ Q.card) (hlog : 1 ≤ sizeLog Q) :
    DistBound (10 * C) Q := by
  classical
  have hq : 0 < (Q.card : ℝ) := by
    unfold sizeLog at hlog
    linarith [Real.log_le_self (show 0 ≤ 2 * (Q.card : ℝ) by positivity)]
  have hd' : D Q ≤ D P := by
    unfold D distSet
    exact Finset.card_le_card (Finset.image_mono _
      (Finset.filter_subset_filter _ (Finset.product_subset_product hsub hsub)))
  have hm : (Q.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hsub
  have hl : sizeLog Q ≤ sizeLog P :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hm (by norm_num))
  refine (Nat.cast_le.mpr hd').trans (hd.trans ?_)
  have hC' : 0 ≤ C := by linarith
  exact div_le_div₀ (by positivity) (by nlinarith)
    (Real.sqrt_pos_of_pos (zero_lt_one.trans_le hlog)) (Real.sqrt_le_sqrt hl)

/-- The original parameter works for every subset retaining a tenth of the set. -/
private theorem admissible_parameter {P Q : Finset ℂ} {δ δ₀ t : ℝ} (hδ : 0 < δ)
    (hle : 2 * δ ≤ δ₀) (hlarge : 100 ≤ sizeLog P) (hQ : (P.card : ℝ) / 10 ≤ Q.card)
    (ht : t ≤ δ * log (sizeLog P)) :
    exp t ≤ sizeLog Q ^ δ₀ := by
  obtain ⟨hq, hs⟩ := subset_log hlarge hQ
  have hp : 0 < sizeLog P := by linarith
  have hw := Real.log_le_log hp hs
  rw [Real.log_pow, Nat.cast_ofNat] at hw
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hq)]
  apply exp_le_exp.mpr
  calc
    t ≤ δ * log (sizeLog P) := ht
    _ ≤ δ * (2 * log (sizeLog Q)) := mul_le_mul_of_nonneg_left hw hδ.le
    _ = log (sizeLog Q) * (2 * δ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.log_nonneg hq)

/-- Lower bound for the retained size at logarithmic parameter `t`. -/
private def retained (n C₀ t : ℝ) : ℝ :=
  n / 5 - n * (C₀ / t ^ 4) / 15

private theorem retained_lower {n C₀ t : ℝ} (hn : 0 ≤ n)
    (ht : 1 ≤ t) (hC : C₀ ≤ t) : n / 10 ≤ retained n C₀ t := by
  have hl : C₀ / t ^ 4 ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact hC.trans (le_self_pow₀ ht (by decide))
  unfold retained
  linarith [mul_le_mul_of_nonneg_left hl hn]

private theorem retained_step {n m C₀ t : ℝ} (hm : m ≤ n) (hc : 0 ≤ C₀)
    (hr : retained n C₀ t ≤ m) : retained n C₀ (t / 2) ≤ m * (1 - C₀ / t ^ 4) := by
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ C₀ / t ^ 4 by positivity)
  have he : C₀ / (t / 2) ^ 4 = 16 * (C₀ / t ^ 4) := by
    rw [div_pow, div_div_eq_mul_div]
    ring
  unfold retained at *
  rw [he]
  linarith

private def boxAt (Q : Finset ℂ) (t : ℝ) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (γ β : ℂ), PriceBoxIn Q (exp t) K γ β ∧
    (Module.finrank ℚ K : ℝ) ≤ t ^ 3

private theorem boxAt_mono {Q : Finset ℂ} {t b : ℝ}
    (hq : boxAt Q t) (ht : 0 ≤ t) (htb : t ≤ b) : boxAt Q b := by
  obtain ⟨K, γ, β, hbox, hd⟩ := hq
  exact ⟨K, γ, β, enlarge_box hbox (exp_le_exp.mpr htb),
    hd.trans (pow_le_pow_left₀ ht htb 3)⟩

/-- Induct on any natural upper bound for `t`. Above the threshold `b ≥ 2`
each step decreases this upper bound by at least one. -/
private theorem descend {P : Finset ℂ} {C₀ b t₀ : ℝ}
    (hc : 0 ≤ C₀) (hb : 2 ≤ b) (hcb : 2 * C₀ ≤ b)
    (step : ∀ Q ⊆ P, (P.card : ℝ) / 10 ≤ Q.card →
      ∀ t : ℝ, b < t → t ≤ t₀ → boxAt Q t →
        ∃ V ⊆ Q, (Q.card : ℝ) * (1 - C₀ / t ^ 4) ≤ V.card ∧ boxAt V (t / 2))
    (Q : Finset ℂ) (hQ : Q ⊆ P) (t : ℝ)
    (hret : retained P.card C₀ t ≤ Q.card) (hbox : boxAt Q t)
    (ht : b / 2 ≤ t) (ht₀ : t ≤ t₀) (k : ℕ) (hk : t ≤ k) :
    ∃ V ⊆ P, (P.card : ℝ) / 10 ≤ V.card ∧ boxAt V b := by
  induction k generalizing Q t with
  | zero =>
    rw [Nat.cast_zero] at hk
    linarith
  | succ k ih =>
    have ht1 : 1 ≤ t := by linarith
    have hq := (retained_lower (Nat.cast_nonneg _) ht1 (show C₀ ≤ t by linarith)).trans hret
    rcases le_or_gt t b with hle | hgt
    · exact ⟨Q, hQ, hq, boxAt_mono hbox (by linarith) hle⟩
    obtain ⟨V, hV, hcard, hv⟩ := step Q hQ hq t hgt ht₀ hbox
    have hm : (Q.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hQ
    rw [Nat.cast_succ] at hk
    exact ih V (hV.trans hQ) (t / 2) ((retained_step hm hc hret).trans hcard)
      hv (by linarith) (by linarith) (by linarith)

/-- The two initial requirements on `W = log log(2n)` hold for all sufficiently large sets. -/
private theorem initial_bounds {δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card →
      100 ≤ sizeLog P ∧ b ≤ δ * log (sizeLog P) ∧
        100 * log (sizeLog P) ^ 2 ≤ (δ * log (sizeLog P)) ^ 3 := by
  let Y := max (b / δ) (100 / δ ^ 3)
  let L := max 100 (exp Y)
  obtain ⟨n₀, hn⟩ := exists_nat_gt (exp L)
  refine ⟨n₀, fun P hP => ?_⟩
  have hm : exp L ≤ 2 * (P.card : ℝ) := by
    have h : (n₀ : ℝ) ≤ P.card := by exact_mod_cast hP
    linarith [Real.exp_pos L]
  have hL : L ≤ sizeLog P :=
    (le_log_iff_exp_le ((Real.exp_pos L).trans_le hm)).mpr hm
  have hY : exp Y ≤ sizeLog P := (le_max_right _ _).trans hL
  have hw : Y ≤ log (sizeLog P) :=
    (le_log_iff_exp_le ((Real.exp_pos Y).trans_le hY)).mpr hY
  have hb := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans hw)
  have hd := (div_le_iff₀ (pow_pos hδ 3)).mp ((le_max_right _ _).trans hw)
  refine ⟨(le_max_left _ _).trans hL, by linarith, ?_⟩
  calc
    _ ≤ (log (sizeLog P) * δ ^ 3) * log (sizeLog P) ^ 2 :=
      mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = _ := by ring

/-- The bounded-box assertion follows from the first box and the improvement
step. We keep the original logarithm for the starting parameter and use
the subset estimate to compare it to every subsequent logarithm. -/
public theorem prop_4_7_of_props_proof (C : ℝ) (hC : 1 ≤ C)
    (h39 : ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → Prop39 C δ) (h45 : Prop45 (10 * C)) : Prop47 C := by
  obtain ⟨δ₀, C₀, T₃, hδ₀, hc, hstep⟩ := h45
  let δ := min (δ₀ / 2) (1 / 200)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ' : δ < 1 / 100 := (min_le_right _ _).trans_lt (by norm_num)
  have hδδ : 2 * δ ≤ δ₀ := by linarith [show δ ≤ δ₀ / 2 from min_le_left _ _]
  let b := max 2 (max (2 * C₀) T₃)
  have hb : 2 ≤ b := le_max_left _ _
  have hcb : 2 * C₀ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb₃ : T₃ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨n₀, hn₀⟩ := initial_bounds hδ b
  obtain ⟨nB, hnB⟩ := h39 δ hδ hδ'
  refine ⟨exp b, 1 / 10, by norm_num, max n₀ nB, fun P hn hP => ?_⟩
  obtain ⟨hlarge, ht, hdeg⟩ := hn₀ P ((le_max_left _ _).trans hn)
  obtain ⟨U, hU, hu, K, γ, β, hbox, hd⟩ := hnB P ((le_max_right _ _).trans hn) hP
  let t₀ := δ * log (sizeLog P)
  have hstart : boxAt U t₀ := by
    have he : sizeLog P ^ δ = exp t₀ := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    refine ⟨K, γ, β, ?_, hd.trans hdeg⟩
    rw [← he]
    exact hbox
  have hret : retained P.card C₀ t₀ ≤ U.card :=
    (sub_le_self _ (by positivity)).trans hu
  have step : ∀ Q ⊆ P, (P.card : ℝ) / 10 ≤ Q.card →
      ∀ t : ℝ, b < t → t ≤ t₀ → boxAt Q t →
        ∃ V ⊆ Q, (Q.card : ℝ) * (1 - C₀ / t ^ 4) ≤ V.card ∧ boxAt V (t / 2) := by
    intro Q hQ hq t hgt hle hqt
    have hdist := subset_dist hC hP hQ hq (subset_log hlarge hq).1
    have hscale := admissible_parameter hδ hδδ hlarge hq hle
    obtain ⟨F, a, u, hF, hfd⟩ := hqt
    have ht₃ : T₃ ≤ exp t := by linarith [Real.add_one_le_exp t]
    have hs := hstep Q (exp t) F a u hdist hF (by rwa [Real.log_exp]) ht₃ hscale
    rw [Real.log_exp, ← Real.exp_half, Real.log_exp] at hs
    exact hs
  obtain ⟨V, hV, hv, F, a, u, hf, hfd⟩ := descend hc hb hcb step U hU t₀ hret hstart
    (by unfold t₀; linarith) le_rfl _ (Nat.le_ceil _)
  exact ⟨V, hV, by linarith, F, a, u, hf, by rwa [Real.log_exp]⟩

end

end PlanarDistinctDistances
