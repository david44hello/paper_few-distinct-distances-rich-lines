-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Side-Choice Overlap Exponential Moment (Theorem 5.6, Step 1)

Proves the pure finite-probability / combinatorial overlap bounds of Theorem 5.6 Step 1:
1. `card_heavy_pairs_le`: for a finite nonempty set `S` and two residue maps `r₀, r₁ : S → α`
   (representing the two split primes `𝔓, 𝔓̄` above `𝔭` of norm `q`), choosing at each `z ∈ S`
   the side whose residue is less frequent in `S` bounds the number of pairs whose chosen-side
   frequency exceeds `q^{-1/4}` by `q^{1/2}`.
2. `avg_sideOverlap_le_avg_chosenFreq`: the overlap expectation `E_{z,z' ∈ S} 1_{same side & same residue}`
   is bounded by `E_{z ∈ S} m(z)`.
3. `avg_pow_le_avg_rpow`: Hölder / Jensen bridge from a `k`-th moment bound on a block sum
   to its first-moment expectation.
4. `exp_sum_blocks_le_telescope`: telescoping `E[exp(2 ∑_{j < N} S_j)] - 1` over blocks with `0 ≤ S_j ≤ C_0`
   bounds `E[exp(2 ∑_{j < N} S_j)] ≤ 1 + ∑_{j < N} 2 * exp(2 * C_0 * (j + 1)) * E[S_j]`.
-/

@[expose] public section

namespace PlanarDistinctDistances

noncomputable section

/-- Frequency (proportion in `Z`) of the value `r z` under a map `r : Z → α`. -/
def resFreq {Z α : Type*} [DecidableEq α] (S : Finset Z) (r : Z → α) (z : Z) : ℝ :=
  ((S.filter (fun w => r w = r z)).card : ℝ) / (S.card : ℝ)

/-- Given two residue maps `r₀, r₁ : Z → α` on a finite set `S`, choose side `false` (`0`)
if `resFreq S r₀ z ≤ resFreq S r₁ z`, else side `true` (`1`). -/
def chosenSide {Z α : Type*} [DecidableEq α] (S : Finset Z) (r₀ r₁ : Z → α) (z : Z) : Bool :=
  decide (resFreq S r₁ z < resFreq S r₀ z)

/-- The frequency of the chosen side's residue at `z`. -/
def chosenFreq {Z α : Type*} [DecidableEq α] (S : Finset Z) (r₀ r₁ : Z → α) (z : Z) : ℝ :=
  min (resFreq S r₀ z) (resFreq S r₁ z)

/-- Indicator that `z` and `z'` choose the same side and have the same residue on that side. -/
def sideOverlap {Z α : Type*} [DecidableEq α] (S : Finset Z) (r₀ r₁ : Z → α) (z z' : Z) : ℝ :=
  if chosenSide S r₀ r₁ z = chosenSide S r₀ r₁ z' ∧
      (if chosenSide S r₀ r₁ z then r₁ z = r₁ z' else r₀ z = r₀ z')
  then 1 else 0

/-- Step 1 overlap bound: the average over `(z, z') ∈ S × S` of `sideOverlap` is at most
the average over `z ∈ S` of `chosenFreq`. -/
theorem avg_sideOverlap_le_avg_chosenFreq {Z α : Type*} [DecidableEq α]
    (S : Finset Z) (hS : S.Nonempty) (r₀ r₁ : Z → α) :
    (∑ z ∈ S, ∑ z' ∈ S, sideOverlap S r₀ r₁ z z') / ((S.card : ℝ) ^ 2) ≤
      (∑ z ∈ S, chosenFreq S r₀ r₁ z) / (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hinner : ∀ z ∈ S,
      ∑ z' ∈ S, sideOverlap S r₀ r₁ z z' ≤ (S.card : ℝ) * chosenFreq S r₀ r₁ z := by
    intro z _
    by_cases h : resFreq S r₁ z < resFreq S r₀ z
    · have hside : chosenSide S r₀ r₁ z = true := by
        unfold chosenSide
        exact decide_eq_true h
      have hfreq : chosenFreq S r₀ r₁ z = resFreq S r₁ z := min_eq_right (le_of_lt h)
      rw [hfreq, resFreq, mul_comm, div_mul_cancel₀ _ hcard_ne]
      calc
        ∑ z' ∈ S, sideOverlap S r₀ r₁ z z'
            ≤ ∑ z' ∈ S, (if r₁ z' = r₁ z then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun z' _ => ?_
              by_cases h2 : r₁ z' = r₁ z
              · rw [if_pos h2]
                by_cases hc : chosenSide S r₀ r₁ z = chosenSide S r₀ r₁ z' ∧
                    (if chosenSide S r₀ r₁ z then r₁ z = r₁ z' else r₀ z = r₀ z')
                · rw [sideOverlap, if_pos hc]
                · rw [sideOverlap, if_neg hc]; exact zero_le_one
              · rw [if_neg h2]
                have hnot : ¬ (chosenSide S r₀ r₁ z = chosenSide S r₀ r₁ z' ∧
                    (if chosenSide S r₀ r₁ z then r₁ z = r₁ z' else r₀ z = r₀ z')) := by
                  rintro ⟨_, hEq⟩
                  rw [hside] at hEq
                  simp at hEq
                  exact h2 hEq.symm
                rw [sideOverlap, if_neg hnot]
        _ = ((S.filter (fun z' => r₁ z' = r₁ z)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    · have hle : resFreq S r₀ z ≤ resFreq S r₁ z := not_lt.mp h
      have hside : chosenSide S r₀ r₁ z = false := by
        unfold chosenSide
        exact decide_eq_false h
      have hfreq : chosenFreq S r₀ r₁ z = resFreq S r₀ z := min_eq_left hle
      rw [hfreq, resFreq, mul_comm, div_mul_cancel₀ _ hcard_ne]
      calc
        ∑ z' ∈ S, sideOverlap S r₀ r₁ z z'
            ≤ ∑ z' ∈ S, (if r₀ z' = r₀ z then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun z' _ => ?_
              by_cases h2 : r₀ z' = r₀ z
              · rw [if_pos h2]
                by_cases hc : chosenSide S r₀ r₁ z = chosenSide S r₀ r₁ z' ∧
                    (if chosenSide S r₀ r₁ z then r₁ z = r₁ z' else r₀ z = r₀ z')
                · rw [sideOverlap, if_pos hc]
                · rw [sideOverlap, if_neg hc]; exact zero_le_one
              · rw [if_neg h2]
                have hnot : ¬ (chosenSide S r₀ r₁ z = chosenSide S r₀ r₁ z' ∧
                    (if chosenSide S r₀ r₁ z then r₁ z = r₁ z' else r₀ z = r₀ z')) := by
                  rintro ⟨_, hEq⟩
                  rw [hside] at hEq
                  simp at hEq
                  exact h2 hEq.symm
                rw [sideOverlap, if_neg hnot]
        _ = ((S.filter (fun z' => r₀ z' = r₀ z)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum : ∑ z ∈ S, ∑ z' ∈ S, sideOverlap S r₀ r₁ z z' ≤
      (S.card : ℝ) * ∑ z ∈ S, chosenFreq S r₀ r₁ z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hinner
  calc
    (∑ z ∈ S, ∑ z' ∈ S, sideOverlap S r₀ r₁ z z') / ((S.card : ℝ) ^ 2)
        ≤ ((S.card : ℝ) * ∑ z ∈ S, chosenFreq S r₀ r₁ z) / ((S.card : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = (∑ z ∈ S, chosenFreq S r₀ r₁ z) / (S.card : ℝ) := by
          rw [sq, mul_div_mul_left _ _ hcard_ne]

/-- Bad-set cardinality bound: for any threshold `t > 0`, the set of values `a ∈ α` with
`resFreq S r > t` has cardinality `< 1 / t`. Consequently, the set of pairs `(r₀ z, r₁ z)`
with `chosenFreq S r₀ r₁ z > q^(-1/4)` has cardinality at most `q^(1/2)` (in fact `< q^(1/2)`). -/
theorem card_heavy_pairs_le {Z α : Type*} [DecidableEq α]
    (S : Finset Z) (hS : S.Nonempty) (r₀ r₁ : Z → α) (q : ℝ) (hq : 0 < q) :
    let heavy := S.filter (fun z => q ^ (-(1 / 4 : ℝ)) < chosenFreq S r₀ r₁ z)
    ((heavy.image (fun z => (r₀ z, r₁ z))).card : ℝ) ≤ q ^ ((1 / 2 : ℝ)) := by
  intro heavy
  set t : ℝ := q ^ (-(1 / 4 : ℝ)) with ht_def
  have ht : 0 < t := Real.rpow_pos_of_pos hq _
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hA : ∀ r : Z → α,
      (((S.filter (fun z => t < resFreq S r z)).image r).card : ℝ) ≤ q ^ (1 / 4 : ℝ) := by
    intro r
    let A := (S.filter (fun z => t < resFreq S r z)).image r
    let f : α → Finset Z := fun a => S.filter (fun w => r w = a)
    have hfibre : ∀ a ∈ A, t * (S.card : ℝ) ≤ ((f a).card : ℝ) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨z, hz, rfl⟩
      have htz : t < resFreq S r z := (Finset.mem_filter.mp hz).2
      exact le_of_lt ((lt_div_iff₀ hcard_pos).mp htz)
    have hcard_sum : ∑ a ∈ A, (f a).card ≤ S.card := by
      classical
      have hdisj : (A : Set α).PairwiseDisjoint f := by
        intro a₁ _ a₂ _ hne
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ =>
          hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
      calc
        ∑ a ∈ A, (f a).card = (A.biUnion f).card := (Finset.card_biUnion hdisj).symm
        _ ≤ S.card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun a _ => Finset.filter_subset _ S)
    have hsum_le : (A.card : ℝ) * (t * (S.card : ℝ)) ≤ (S.card : ℝ) := by
      calc
        (A.card : ℝ) * (t * (S.card : ℝ))
            = ∑ _a ∈ A, (t * (S.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ A, ((f a).card : ℝ) := Finset.sum_le_sum hfibre
        _ = ((∑ a ∈ A, (f a).card : ℕ) : ℝ) := by rw [Nat.cast_sum]
        _ ≤ (S.card : ℝ) := Nat.cast_le.mpr hcard_sum
    have hAt : (A.card : ℝ) * t ≤ 1 := by
      apply le_of_mul_le_mul_right _ hcard_pos
      rw [mul_assoc, one_mul]
      exact hsum_le
    calc
      (A.card : ℝ) ≤ 1 / t := (le_div_iff₀ ht).mpr hAt
      _ = q ^ (1 / 4 : ℝ) := by
        rw [ht_def, one_div, Real.rpow_neg (le_of_lt hq), inv_inv]
  let A₀ := (S.filter (fun z => t < resFreq S r₀ z)).image r₀
  let A₁ := (S.filter (fun z => t < resFreq S r₁ z)).image r₁
  have hsub : heavy.image (fun z => (r₀ z, r₁ z)) ⊆ A₀ ×ˢ A₁ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    rcases Finset.mem_filter.mp hz with ⟨hzS, hzt⟩
    have h0 : t < resFreq S r₀ z := lt_of_lt_of_le hzt (min_le_left _ _)
    have h1 : t < resFreq S r₁ z := lt_of_lt_of_le hzt (min_le_right _ _)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, h0⟩, rfl⟩,
       Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, h1⟩, rfl⟩⟩
  calc
    ((heavy.image (fun z => (r₀ z, r₁ z))).card : ℝ)
        ≤ ((A₀ ×ˢ A₁).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = (A₀.card : ℝ) * (A₁.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
    _ ≤ q ^ (1 / 4 : ℝ) * q ^ (1 / 4 : ℝ) :=
      mul_le_mul (hA r₀) (hA r₁) (Nat.cast_nonneg _) (le_of_lt (Real.rpow_pos_of_pos hq _))
    _ = q ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hq]
      congr 1
      norm_num

/-- Jensen/power-mean passage from a `k`-th moment bound on a nonnegative random variable
`X : Z → ℝ` on a nonempty `Finset Z` to its first moment:
if `(∑_{z ∈ S} X z ^ k) / |S| ≤ M` (`k ≥ 1`, `X z ≥ 0`), then
`((∑_{z ∈ S} X z) / |S|) ^ k ≤ M`. -/
theorem avg_pow_le_avg_rpow {Z : Type*} (S : Finset Z) (hS : S.Nonempty)
    (X : Z → ℝ) (hX : ∀ z ∈ S, 0 ≤ X z) (k : ℕ) (hk : 1 ≤ k) :
    ((∑ z ∈ S, X z) / (S.card : ℝ)) ^ k ≤ (∑ z ∈ S, (X z) ^ k) / (S.card : ℝ) := by
  cases k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ n =>
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    set μ : ℝ := (∑ z ∈ S, X z) / (S.card : ℝ) with hμ_def
    have hμ : 0 ≤ μ := div_nonneg (Finset.sum_nonneg hX) (le_of_lt hcard_pos)
    have htang : ∀ (m : ℕ) (x : ℝ), 0 ≤ x →
        μ ^ (m + 1) + ((m : ℝ) + 1) * μ ^ m * (x - μ) ≤ x ^ (m + 1) := by
      intro m
      induction m with
      | zero =>
        intro x _
        simp
      | succ m ih =>
        intro x hx
        have hmul : x * (μ ^ (m + 1) + ((m : ℝ) + 1) * μ ^ m * (x - μ)) ≤
            x * x ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (ih x hx) hx
        have hsq : 0 ≤ ((m : ℝ) + 1) * μ ^ m * (x - μ) ^ 2 :=
          mul_nonneg
            (mul_nonneg (add_nonneg (Nat.cast_nonneg m) zero_le_one) (pow_nonneg hμ m))
            (sq_nonneg _)
        have hident :
            x * (μ ^ (m + 1) + ((m : ℝ) + 1) * μ ^ m * (x - μ)) -
              (μ ^ (m + 2) + (((m + 1 : ℕ) : ℝ) + 1) * μ ^ (m + 1) * (x - μ)) =
            ((m : ℝ) + 1) * μ ^ m * (x - μ) ^ 2 := by
          rw [Nat.cast_add, Nat.cast_one]
          ring
        have hstep : μ ^ (m + 2) + (((m + 1 : ℕ) : ℝ) + 1) * μ ^ (m + 1) * (x - μ) ≤
            x * (μ ^ (m + 1) + ((m : ℝ) + 1) * μ ^ m * (x - μ)) := by
          linarith
        calc
          μ ^ (m + 2) + (((m + 1 : ℕ) : ℝ) + 1) * μ ^ (m + 1) * (x - μ)
              ≤ x * (μ ^ (m + 1) + ((m : ℝ) + 1) * μ ^ m * (x - μ)) := hstep
          _ ≤ x * x ^ (m + 1) := hmul
          _ = x ^ (m + 2) := by ring
    have hsum : (S.card : ℝ) * μ ^ (n + 1) ≤ ∑ z ∈ S, (X z) ^ (n + 1) := by
      have h1 : ∑ z ∈ S, (μ ^ (n + 1) + ((n : ℝ) + 1) * μ ^ n * (X z - μ)) ≤
          ∑ z ∈ S, (X z) ^ (n + 1) :=
        Finset.sum_le_sum fun z hz => htang n (X z) (hX z hz)
      have hzero : ∑ z ∈ S, (X z - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hμ_def,
          mul_comm, div_mul_cancel₀ _ hcard_ne, sub_self]
      have h2 : ∑ z ∈ S, (μ ^ (n + 1) + ((n : ℝ) + 1) * μ ^ n * (X z - μ)) =
          (S.card : ℝ) * μ ^ (n + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero,
          mul_zero, add_zero]
      rw [h2] at h1
      exact h1
    refine (le_div_iff₀ hcard_pos).mpr ?_
    rw [mul_comm]
    exact hsum

/-- Telescoping exponential over `N` bounded nonnegative blocks `S : Fin N → Ω → ℝ`
with `0 ≤ S j ω ≤ C₀`:
`E[exp(2 ∑_j S_j)] ≤ 1 + ∑_{j < N} 2 * exp(2 * C₀ * (j + 1)) * E[S_j]`. -/
theorem exp_sum_blocks_le_telescope {Ω : Type*} (P : Finset Ω) (hP : P.Nonempty)
    (N : ℕ) (S : Fin N → Ω → ℝ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hS0 : ∀ j, ∀ ω ∈ P, 0 ≤ S j ω) (hSC : ∀ j, ∀ ω ∈ P, S j ω ≤ C₀) :
    (∑ ω ∈ P, Real.exp (2 * ∑ j : Fin N, S j ω)) / (P.card : ℝ) ≤
      1 + ∑ j : Fin N,
        2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) *
          ((∑ ω ∈ P, S j ω) / (P.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hcard_ne : (P.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hexp_sub : ∀ b : ℝ, Real.exp b - 1 ≤ b * Real.exp b := by
    intro b
    have h1 : (-b + 1) * Real.exp b ≤ 1 := by
      calc
        (-b + 1) * Real.exp b ≤ Real.exp (-b) * Real.exp b :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-b)) (le_of_lt (Real.exp_pos b))
        _ = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp b - b * Real.exp b = (-b + 1) * Real.exp b := by ring
    linarith
  have hpt : ∀ (n : ℕ) (f : Fin n → ℝ),
      (∀ j, 0 ≤ f j) → (∀ j, f j ≤ C₀) →
      Real.exp (2 * ∑ j : Fin n, f j) ≤
        1 + ∑ j : Fin n, 2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) * f j := by
    intro n
    induction n with
    | zero =>
      intro f _ _
      simp
    | succ n ih =>
      intro f hf0 hfC
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      set A : ℝ := 2 * ∑ j : Fin n, f j.castSucc
      set b : ℝ := 2 * f (Fin.last n)
      have hA_le : A ≤ 2 * C₀ * (n : ℝ) := by
        calc
          A = 2 * ∑ j : Fin n, f j.castSucc := rfl
          _ ≤ 2 * ∑ _j : Fin n, C₀ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hfC j.castSucc) (by norm_num)
          _ = 2 * C₀ * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      have hb0 : 0 ≤ b := mul_nonneg (by norm_num) (hf0 (Fin.last n))
      have hbC : b ≤ 2 * C₀ := mul_le_mul_of_nonneg_left (hfC (Fin.last n)) (by norm_num)
      have hAb : A + b ≤ 2 * C₀ * ((n : ℝ) + 1) := by
        rw [mul_add, mul_one]
        linarith
      have hexp_diff : Real.exp (A + b) - Real.exp A ≤ Real.exp (A + b) * b := by
        calc
          Real.exp (A + b) - Real.exp A
              = Real.exp A * (Real.exp b - 1) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp A * (b * Real.exp b) :=
              mul_le_mul_of_nonneg_left (hexp_sub b) (le_of_lt (Real.exp_pos A))
          _ = Real.exp (A + b) * b := by rw [Real.exp_add]; ring
      have hexp_mon : Real.exp (A + b) ≤ Real.exp (2 * C₀ * ((n : ℝ) + 1)) :=
        Real.exp_le_exp.mpr hAb
      have hterm : Real.exp (A + b) * b ≤
          2 * Real.exp (2 * C₀ * ((n : ℝ) + 1)) * f (Fin.last n) := by
        calc
          Real.exp (A + b) * b ≤ Real.exp (2 * C₀ * ((n : ℝ) + 1)) * b :=
            mul_le_mul_of_nonneg_right hexp_mon hb0
          _ = 2 * Real.exp (2 * C₀ * ((n : ℝ) + 1)) * f (Fin.last n) := by
            dsimp only [b]
            ring
      have hih : Real.exp A ≤
          1 + ∑ j : Fin n, 2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) * f j.castSucc :=
        ih (fun j => f j.castSucc) (fun j => hf0 j.castSucc) (fun j => hfC j.castSucc)
      have hmul_add : 2 * (∑ j : Fin n, f j.castSucc + f (Fin.last n)) = A + b := by
        dsimp only [A, b]
        ring
      rw [hmul_add]
      simp only [Fin.val_last, Fin.val_castSucc]
      linarith
  have hsum :
      ∑ ω ∈ P, Real.exp (2 * ∑ j : Fin N, S j ω) ≤
        ∑ ω ∈ P, (1 + ∑ j : Fin N, 2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) * S j ω) :=
    Finset.sum_le_sum fun ω hω =>
      hpt N (fun j => S j ω) (fun j => hS0 j ω hω) (fun j => hSC j ω hω)
  have hrhs :
      (∑ ω ∈ P, (1 + ∑ j : Fin N, 2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) * S j ω)) /
          (P.card : ℝ) =
        1 + ∑ j : Fin N,
          2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) * ((∑ ω ∈ P, S j ω) / (P.card : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, add_div,
      div_self hcard_ne, Finset.sum_comm, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  calc
    (∑ ω ∈ P, Real.exp (2 * ∑ j : Fin N, S j ω)) / (P.card : ℝ)
        ≤ (∑ ω ∈ P, (1 + ∑ j : Fin N, 2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) * S j ω)) /
            (P.card : ℝ) :=
          div_le_div_of_nonneg_right hsum (le_of_lt hcard_pos)
    _ = 1 + ∑ j : Fin N,
          2 * Real.exp (2 * C₀ * ((j : ℕ) + 1 : ℝ)) *
            ((∑ ω ∈ P, S j ω) / (P.card : ℝ)) := hrhs

end

end PlanarDistinctDistances
