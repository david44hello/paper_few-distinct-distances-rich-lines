-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
public import TauCeti.NumberTheory.Chebotarev.SplitsCompletely
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Mertens' Theorems for Number Fields and Split Primes in Quadratic Extensions

Proves the three prime-ideal Mertens estimates used in Theorem 5.6 (Coordinate projections):
1. `mertens_first_numberField`: `∑_{N(P) ≤ x} log N(P) / N(P) = log x + O_K(1)` (and the
   Step-3 Chebyshev corollary `∑_{N(P) ≤ x} log N(P) / (N(P) - 1) ≤ C (log x + 1)`).
2. `mertens_second_numberField`: `∑_{N(P) ≤ x} 1 / N(P) = log (log x) + M_K + O_K(1 / log x)`.
3. `mertens_split_primes_quad`: for a quadratic extension `K/F` (`Module.finrank F K = 2`),
   `∑_{p split, N(p) ≤ y} 1 / N(p) = (1/2) log (log y) + O_{F,K}(1)`.
-/

@[expose] public section

open NumberField IsDedekindDomain Filter Asymptotics
open scoped nonZeroDivisors Classical

namespace PlanarDistinctDistances

noncomputable section

private lemma absNorm_real_ge_two (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) :
    (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
  apply TauCeti.two_le_absNorm_asIdeal_real

private lemma mem_primesLE_iff (K : Type*) [Field K] [NumberField K]
    {x : ℝ} {P : HeightOneSpectrum (𝓞 K)} :
    P ∈ TauCeti.primesLE K x ↔ (Ideal.absNorm P.asIdeal : ℝ) ≤ x := by
  first
  | (simp; done)
  | (simp [TauCeti.primesLE]; done)
  | (simp [TauCeti.primesLE, TauCeti.idealsLE]; done)
  | (simp [TauCeti.primesLE]
     by_cases hx : 0 ≤ x
     · exact Nat.le_floor_iff hx
     · have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
       have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
       have h2n : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast h2
       constructor <;> intro h <;> first | linarith | omega)

private lemma mem_idealsLE_iff (K : Type*) [Field K] [NumberField K]
    {x : ℝ} {I : (Ideal (𝓞 K))⁰} :
    I ∈ TauCeti.idealsLE K x ↔ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ x := by
  first
  | (simp; done)
  | (simp [TauCeti.idealsLE]; done)
  | (simp [TauCeti.idealsLE]
     by_cases hx : 0 ≤ x
     · exact Nat.le_floor_iff hx
     · have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.2
       have h1n : 1 ≤ Ideal.absNorm (I : Ideal (𝓞 K)) :=
         Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
       have h1 : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast h1n
       have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
       constructor <;> intro h <;> first | linarith | omega)

private lemma primesLE_eq_empty_of_lt_two (K : Type*) [Field K] [NumberField K]
    {x : ℝ} (hx : x < 2) :
    TauCeti.primesLE K x = ∅ := by
  ext P
  simp only [Finset.notMem_empty, iff_false]
  intro hP
  have h1 : (Ideal.absNorm P.asIdeal : ℝ) ≤ x := (mem_primesLE_iff K).mp hP
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
  linarith

private lemma sum_by_parts_nat (a f : ℕ → ℝ) : ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Finset.Icc 1 N, a n * f n =
      (∑ k ∈ Finset.Icc 1 N, a k) * f N -
        ∑ n ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (f (n + 1) - f n) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem1 : m + 1 ∉ Finset.Icc 1 m := by simp
    have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem2 : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc]; omega
    have htail :
        ∑ n ∈ Finset.Icc 1 m, (∑ k ∈ Finset.Icc 1 n, a k) * (f (n + 1) - f n) =
          (∑ k ∈ Finset.Icc 1 m, a k) * (f (m + 1) - f m) +
            ∑ n ∈ Finset.Icc 1 (m - 1), (∑ k ∈ Finset.Icc 1 n, a k) * (f (n + 1) - f n) := by
      conv_lhs => rw [hIcc2]
      rw [Finset.sum_insert hnotmem2]
    rw [hIcc1, Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem1, ih]
    simp only [Nat.add_sub_cancel]
    rw [htail]
    ring

private lemma log_succ_sub_log_le_inv {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.log_div (ne_of_gt hn1) (ne_of_gt hn0)]
  have hle := Real.log_le_sub_one_of_pos (div_pos hn1 hn0)
  have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
    push_cast
    field_simp [ne_of_gt hn0]
    ring
  linarith

private lemma rpow_mul_log_le {t α : ℝ} (ht : 1 ≤ t) (hα : 0 < α) :
    t ^ (1 - α) * Real.log t ≤ t / α := by
  have ht0 : 0 < t := by linarith
  have hlog : α * Real.log t ≤ t ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 α)
    rw [Real.log_rpow ht0] at h1
    linarith
  have hlog' : Real.log t ≤ t ^ α / α := by
    rw [le_div_iff₀ hα]
    linarith
  have hpow_nonneg : 0 ≤ t ^ (1 - α) := (Real.rpow_pos_of_pos ht0 (1 - α)).le
  have hadd : (1 - α) + α = 1 := by ring
  calc t ^ (1 - α) * Real.log t
      ≤ t ^ (1 - α) * (t ^ α / α) := mul_le_mul_of_nonneg_left hlog' hpow_nonneg
    _ = (t ^ (1 - α) * t ^ α) / α := by ring
    _ = t ^ ((1 - α) + α) / α := by rw [← Real.rpow_add ht0]
    _ = t / α := by rw [hadd, Real.rpow_one]

private lemma sum_nat_mul_log_sub_le {a : ℕ → ℝ} {ρ B α : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hS : ∀ n : ℕ, 1 ≤ n →
      |(∑ k ∈ Finset.Icc 1 n, a k) - ρ * (n : ℝ)| ≤ B * (n : ℝ) ^ (1 - α))
    {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * Real.log (n : ℝ) - ρ * x * Real.log x| ≤
      (B / α + 2 * ρ + B) * x := by
  set N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN2 : 2 ≤ N := Nat.le_floor (by simpa using hx)
  have hN1 : 1 ≤ N := by omega
  have hN_real1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hparts := sum_by_parts_nat a (fun n => Real.log (n : ℝ)) N hN1
  rw [hparts]
  have hsplit :
      (∑ k ∈ Finset.Icc 1 N, a k) * Real.log (N : ℝ) -
        ∑ n ∈ Finset.Icc 1 (N - 1),
          (∑ k ∈ Finset.Icc 1 n, a k) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
        ρ * x * Real.log x =
      (((∑ k ∈ Finset.Icc 1 N, a k) - ρ * (N : ℝ)) * Real.log (N : ℝ) +
        ρ * ((N : ℝ) * Real.log (N : ℝ) - x * Real.log x)) +
      -(∑ n ∈ Finset.Icc 1 (N - 1),
          (∑ k ∈ Finset.Icc 1 n, a k) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) := by
    ring
  rw [hsplit]
  have htri1 := abs_add_le
    (((∑ k ∈ Finset.Icc 1 N, a k) - ρ * (N : ℝ)) * Real.log (N : ℝ) +
      ρ * ((N : ℝ) * Real.log (N : ℝ) - x * Real.log x))
    (-(∑ n ∈ Finset.Icc 1 (N - 1),
        (∑ k ∈ Finset.Icc 1 n, a k) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))))
  rw [abs_neg] at htri1
  have htri2 := abs_add_le
    (((∑ k ∈ Finset.Icc 1 N, a k) - ρ * (N : ℝ)) * Real.log (N : ℝ))
    (ρ * ((N : ℝ) * Real.log (N : ℝ) - x * Real.log x))
  have hp1 :
      |((∑ k ∈ Finset.Icc 1 N, a k) - ρ * (N : ℝ)) * Real.log (N : ℝ)| ≤ (B / α) * x := by
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_real1
    rw [abs_mul, abs_of_nonneg hlogN]
    calc |(∑ k ∈ Finset.Icc 1 N, a k) - ρ * (N : ℝ)| * Real.log (N : ℝ)
        ≤ (B * (N : ℝ) ^ (1 - α)) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (hS N hN1) hlogN
      _ = B * ((N : ℝ) ^ (1 - α) * Real.log (N : ℝ)) := by ring
      _ ≤ B * ((N : ℝ) / α) :=
          mul_le_mul_of_nonneg_left (rpow_mul_log_le hN_real1 hα0) hB
      _ = (B / α) * (N : ℝ) := by ring
      _ ≤ (B / α) * x := mul_le_mul_of_nonneg_left hN_le_x (div_nonneg hB hα0.le)
  have hp2 : |ρ * ((N : ℝ) * Real.log (N : ℝ) - x * Real.log x)| ≤ ρ * x := by
    have hlogN_le_logx : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN0 hN_le_x
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hle0 : (N : ℝ) * Real.log (N : ℝ) ≤ x * Real.log x := by
      have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_real1
      exact mul_le_mul hN_le_x hlogN_le_logx hlogN_nonneg (by linarith)
    rw [abs_mul, abs_of_pos hρ, abs_of_nonpos (by linarith), neg_sub]
    have hlogx_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    have hdiv_log : Real.log x - Real.log (N : ℝ) ≤ x / (N : ℝ) - 1 := by
      rw [← Real.log_div (ne_of_gt hx0) (ne_of_gt hN0)]
      exact Real.log_le_sub_one_of_pos (div_pos hx0 hN0)
    have hN_mul : (N : ℝ) * (Real.log x - Real.log (N : ℝ)) ≤ x - (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hdiv_log hN0.le
      have h2 : (N : ℝ) * (x / (N : ℝ) - 1) = x - (N : ℝ) := by
        field_simp [ne_of_gt hN0]
      linarith
    have hdiff_le : x * Real.log x - (N : ℝ) * Real.log (N : ℝ) ≤ x := by
      have hid : x * Real.log x - (N : ℝ) * Real.log (N : ℝ) =
          (x - (N : ℝ)) * Real.log x + (N : ℝ) * (Real.log x - Real.log (N : ℝ)) := by ring
      have h1 : (x - (N : ℝ)) * Real.log x ≤ 1 * (x - 1) := by nlinarith
      linarith
    nlinarith
  have hp3 :
      |∑ n ∈ Finset.Icc 1 (N - 1),
          (∑ k ∈ Finset.Icc 1 n, a k) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| ≤
        (B + ρ) * x := by
    calc |∑ n ∈ Finset.Icc 1 (N - 1),
            (∑ k ∈ Finset.Icc 1 n, a k) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
            |(∑ k ∈ Finset.Icc 1 n, a k) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 (N - 1), (B + ρ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          have hn1 : 1 ≤ n := hn.1
          have hn_real1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
          have hlog_nonneg : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
            have := Real.log_le_log hn0 (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
            linarith
          have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) :=
            log_succ_sub_log_le_inv hn1
          have hSn_abs : |∑ k ∈ Finset.Icc 1 n, a k| ≤ (B + ρ) * (n : ℝ) := by
            have h1 := hS n hn1
            have h2 := abs_add_le ((∑ k ∈ Finset.Icc 1 n, a k) - ρ * (n : ℝ)) (ρ * (n : ℝ))
            have heq : ((∑ k ∈ Finset.Icc 1 n, a k) - ρ * (n : ℝ)) + ρ * (n : ℝ) =
                ∑ k ∈ Finset.Icc 1 n, a k := by ring
            rw [heq, abs_of_pos (mul_pos hρ hn0)] at h2
            have hpow_le : (n : ℝ) ^ (1 - α) ≤ (n : ℝ) := by
              calc (n : ℝ) ^ (1 - α)
                  ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn_real1 (by linarith)
                _ = (n : ℝ) := Real.rpow_one _
            nlinarith
          rw [abs_mul, abs_of_nonneg hlog_nonneg]
          calc |∑ k ∈ Finset.Icc 1 n, a k| * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
              ≤ ((B + ρ) * (n : ℝ)) * (1 / (n : ℝ)) :=
                mul_le_mul hSn_abs hlog_le hlog_nonneg (mul_nonneg (by linarith) hn0.le)
            _ = B + ρ := by field_simp [ne_of_gt hn0]
      _ = ((Finset.Icc 1 (N - 1)).card : ℝ) * (B + ρ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (B + ρ) * x := by
          have hcard : (Finset.Icc 1 (N - 1)).card ≤ N := by
            rw [Nat.card_Icc]; omega
          have hcard_r : ((Finset.Icc 1 (N - 1)).card : ℝ) ≤ x :=
            le_trans (by exact_mod_cast hcard) hN_le_x
          nlinarith
  linarith

private lemma exists_pow_two_le_lt : ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by norm_num, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨j, hj1, hj2⟩ := ih
    by_cases h : k + 1 < 2 ^ (j + 1)
    · exact ⟨j, by omega, h⟩
    · refine ⟨j + 1, by omega, ?_⟩
      have hpow : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
      have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega

private lemma geom_sum_mul_sub_one (r : ℝ) : ∀ k : ℕ,
    (∑ j ∈ Finset.range k, r ^ j) * (r - 1) = r ^ k - 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private lemma sum_inv_pow_Icc_two_le {q : ℝ} (hq : 2 ≤ q) (N : ℕ) :
    ∑ k ∈ Finset.Icc 2 N, (q ^ k)⁻¹ ≤ 2 / q ^ 2 := by
  by_cases hN : N < 2
  · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · push_neg at hN
    have hq0 : 0 < q := by linarith
    have hshift : ∑ k ∈ Finset.Icc 2 N, (q ^ k)⁻¹ =
        (q ^ 2)⁻¹ * ∑ j ∈ Finset.range (N - 1), (q⁻¹) ^ j := by
      have h1 : Finset.Icc 2 N = (Finset.range (N - 1)).image (· + 2) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h2, hkN⟩; exact ⟨k - 2, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [h1, Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add, mul_inv, inv_pow, mul_comm]
    rw [hshift]
    have hgeom := geom_sum_mul_sub_one q⁻¹ (N - 1)
    have hinv_le : q⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hq0]; linarith
    have hpow_nn : 0 ≤ (q⁻¹) ^ (N - 1) := pow_nonneg (inv_nonneg.mpr hq0.le) _
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (N - 1), (q⁻¹) ^ j :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (inv_nonneg.mpr hq0.le) _
    have hsum_le : ∑ j ∈ Finset.range (N - 1), (q⁻¹) ^ j ≤ 2 := by
      nlinarith
    have hsq_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
    calc (q ^ 2)⁻¹ * ∑ j ∈ Finset.range (N - 1), (q⁻¹) ^ j
        ≤ (q ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hsq_pos.le)
      _ = 2 / q ^ 2 := by ring

private lemma sum_dyadic_rpow_neg_le {w : ℕ → ℝ} {C₁ η : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hC₁ : 0 ≤ C₁) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hsum : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, w n ≤ C₁ * (m : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, w n / (n : ℝ) ^ η ≤
      (2 * C₁ * (2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * (N : ℝ) ^ (1 - η) := by
  obtain ⟨m, hm1, hm2⟩ := exists_pow_two_le_lt N hN
  have hsub : Finset.Icc 1 N ⊆
      (Finset.range (m + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_biUnion]
    obtain ⟨j, hj1, hj2⟩ := exists_pow_two_le_lt n hn.1
    have hjm : j < m + 1 := by
      by_contra hge
      push_neg at hge
      have : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
      omega
    exact ⟨j, Finset.mem_range.mpr hjm, Finset.mem_Ico.mpr ⟨hj1, hj2⟩⟩
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hni hnj
    rw [Finset.mem_Ico] at hni hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hstep1 :
      ∑ n ∈ Finset.Icc 1 N, w n / (n : ℝ) ^ η ≤
        ∑ j ∈ Finset.range (m + 1),
          ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ η := by
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
    exact div_nonneg (hw n) (Real.rpow_nonneg (Nat.cast_nonneg n) η)
  have hstep2 : ∀ j ∈ Finset.range (m + 1),
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ η ≤
        2 * C₁ * ((2 : ℝ) ^ (1 - η)) ^ j := by
    intro j _
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (by norm_num))
    have hpow_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ η := Real.rpow_pos_of_pos h2j_pos η
    have hle1 :
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ η ≤
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n) / ((2 ^ j : ℕ) : ℝ) ^ η := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have hle_r : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hpow_le : ((2 ^ j : ℕ) : ℝ) ^ η ≤ (n : ℝ) ^ η :=
        Real.rpow_le_rpow h2j_pos.le hle_r hη0
      rw [div_le_iff₀ (lt_of_lt_of_le hpow_pos hpow_le)]
      have hmul : w n / ((2 ^ j : ℕ) : ℝ) ^ η * ((2 ^ j : ℕ) : ℝ) ^ η = w n :=
        div_mul_cancel₀ _ (ne_of_gt hpow_pos)
      have hdiv_nn : 0 ≤ w n / ((2 ^ j : ℕ) : ℝ) ^ η := div_nonneg (hw n) hpow_pos.le
      nlinarith
    have hsub_j : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_Icc]
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      omega
    have hle2 : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n ≤ C₁ * ((2 ^ (j + 1) : ℕ) : ℝ) := by
      calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n
          ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), w n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_j fun n _ _ => hw n
        _ ≤ C₁ * ((2 ^ (j + 1) : ℕ) : ℝ) := hsum (2 ^ (j + 1))
    have hle3 :
        (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n) / ((2 ^ j : ℕ) : ℝ) ^ η ≤
          (C₁ * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ η :=
      div_le_div_of_nonneg_right hle2 hpow_pos.le
    have heq :
        (C₁ * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ η =
          2 * C₁ * ((2 : ℝ) ^ (1 - η)) ^ j := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hc1 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by push_cast; ring
      have hc2 : ((2 ^ j : ℕ) : ℝ) ^ η = ((2 : ℝ) ^ η) ^ j := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul h2pos.le,
            mul_comm (j : ℝ) η, Real.rpow_mul h2pos.le, Real.rpow_natCast]
      have hc3 : ((2 : ℝ) ^ (1 - η)) ^ j = (2 : ℝ) ^ j / ((2 : ℝ) ^ η) ^ j := by
        rw [Real.rpow_sub h2pos, Real.rpow_one, div_pow]
      rw [hc1, hc2, hc3]
      ring
    linarith
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ (1 - η) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  have hgeom :
      ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (1 - η)) ^ j ≤
        ((2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * (N : ℝ) ^ (1 - η) := by
    have hden : 0 < (2 : ℝ) ^ (1 - η) - 1 := by linarith
    have hsum_eq :
        ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (1 - η)) ^ j =
          (((2 : ℝ) ^ (1 - η)) ^ (m + 1) - 1) / ((2 : ℝ) ^ (1 - η) - 1) := by
      rw [eq_div_iff (ne_of_gt hden)]
      exact geom_sum_mul_sub_one ((2 : ℝ) ^ (1 - η)) (m + 1)
    rw [hsum_eq]
    have hpow_le : ((2 : ℝ) ^ (1 - η)) ^ m ≤ (N : ℝ) ^ (1 - η) := by
      have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm1
      have heq_m : ((2 : ℝ) ^ (1 - η)) ^ m = ((2 ^ m : ℕ) : ℝ) ^ (1 - η) := by
        have h2pos : (0 : ℝ) < 2 := by norm_num
        push_cast
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - η)) m, ← Real.rpow_mul h2pos.le,
            mul_comm (1 - η) (m : ℝ), Real.rpow_mul h2pos.le, Real.rpow_natCast]
      rw [heq_m]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) h2m_le (by linarith)
    calc (((2 : ℝ) ^ (1 - η)) ^ (m + 1) - 1) / ((2 : ℝ) ^ (1 - η) - 1)
        ≤ ((2 : ℝ) ^ (1 - η)) ^ (m + 1) / ((2 : ℝ) ^ (1 - η) - 1) := by
          apply div_le_div_of_nonneg_right _ hden.le; linarith
      _ = ((2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * ((2 : ℝ) ^ (1 - η)) ^ m := by
          rw [pow_succ]; ring
      _ ≤ ((2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * (N : ℝ) ^ (1 - η) :=
          mul_le_mul_of_nonneg_left hpow_le (div_nonneg (by linarith) hden.le)
  calc ∑ n ∈ Finset.Icc 1 N, w n / (n : ℝ) ^ η
      ≤ ∑ j ∈ Finset.range (m + 1),
          ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ η := hstep1
    _ ≤ ∑ j ∈ Finset.range (m + 1), 2 * C₁ * ((2 : ℝ) ^ (1 - η)) ^ j :=
        Finset.sum_le_sum hstep2
    _ = 2 * C₁ * ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (1 - η)) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ 2 * C₁ * (((2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * (N : ℝ) ^ (1 - η)) :=
        mul_le_mul_of_nonneg_left hgeom (by linarith)
    _ = (2 * C₁ * (2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)) * (N : ℝ) ^ (1 - η) := by
        ring

private lemma sum_dyadic_sq_le {w : ℕ → ℝ} {C₁ : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hC₁ : 0 ≤ C₁)
    (hsum : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, w n ≤ C₁ * (m : ℝ))
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, w n / (n : ℝ) ^ 2 ≤ 4 * C₁ := by
  obtain ⟨m, hm1, hm2⟩ := exists_pow_two_le_lt N hN
  have hsub : Finset.Icc 1 N ⊆
      (Finset.range (m + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_biUnion]
    obtain ⟨j, hj1, hj2⟩ := exists_pow_two_le_lt n hn.1
    have hjm : j < m + 1 := by
      by_contra hge
      push_neg at hge
      have : 2 ^ (m + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
      omega
    exact ⟨j, Finset.mem_range.mpr hjm, Finset.mem_Ico.mpr ⟨hj1, hj2⟩⟩
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
      (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hni hnj
    rw [Finset.mem_Ico] at hni hnj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hstep1 :
      ∑ n ∈ Finset.Icc 1 N, w n / (n : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.range (m + 1),
          ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ 2 := by
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
    exact div_nonneg (hw n) (sq_nonneg _)
  have hstep2 : ∀ j ∈ Finset.range (m + 1),
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ 2 ≤
        2 * C₁ * ((1 / 2 : ℝ) ^ j) := by
    intro j _
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pow_pos (by norm_num))
    have hsq_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ 2 := sq_pos_of_pos h2j_pos
    have hle1 :
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ 2 ≤
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n) / ((2 ^ j : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have hle_r : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hsq_le : ((2 ^ j : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [div_le_iff₀ (lt_of_lt_of_le hsq_pos hsq_le)]
      have hmul : w n / ((2 ^ j : ℕ) : ℝ) ^ 2 * ((2 ^ j : ℕ) : ℝ) ^ 2 = w n :=
        div_mul_cancel₀ _ (ne_of_gt hsq_pos)
      have hdiv_nn : 0 ≤ w n / ((2 ^ j : ℕ) : ℝ) ^ 2 := div_nonneg (hw n) hsq_pos.le
      nlinarith
    have hsub_j : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_Icc]
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      omega
    have hle2 : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n ≤ C₁ * ((2 ^ (j + 1) : ℕ) : ℝ) := by
      calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n
          ≤ ∑ n ∈ Finset.Icc 1 (2 ^ (j + 1)), w n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_j fun n _ _ => hw n
        _ ≤ C₁ * ((2 ^ (j + 1) : ℕ) : ℝ) := hsum (2 ^ (j + 1))
    have hle3 :
        (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n) / ((2 ^ j : ℕ) : ℝ) ^ 2 ≤
          (C₁ * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hle2 hsq_pos.le
    have heq :
        (C₁ * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℕ) : ℝ) ^ 2 =
          2 * C₁ * ((1 / 2 : ℝ) ^ j) := by
      have hne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      push_cast
      rw [one_div, inv_pow, pow_succ]
      field_simp [hne]
    linarith
  have hgeom : ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    have h := geom_sum_mul_sub_one (1 / 2 : ℝ) (m + 1)
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
    linarith
  calc ∑ n ∈ Finset.Icc 1 N, w n / (n : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.range (m + 1),
          ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), w n / (n : ℝ) ^ 2 := hstep1
    _ ≤ ∑ j ∈ Finset.range (m + 1), 2 * C₁ * ((1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum hstep2
    _ = 2 * C₁ * ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ 2 * C₁ * 2 := mul_le_mul_of_nonneg_left hgeom (by linarith)
    _ = 4 * C₁ := by ring

private lemma coprime_prod_of_prime (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime)
    (a : ℕ) (ha : a.Prime) (hanot : a ∉ t) :
    Nat.Coprime a (∏ p ∈ t, p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [Finset.prod_insert hb]
    have hne : a ≠ b := fun h => hanot (h ▸ Finset.mem_insert_self b t)
    have hab : Nat.Coprime a b :=
      (Nat.coprime_primes ha (ht b (Finset.mem_insert_self b t))).mpr hne
    have hat : Nat.Coprime a (∏ p ∈ t, p) :=
      ih (fun p hp => ht p (Finset.mem_insert_of_mem hp))
        (fun h => hanot (Finset.mem_insert_of_mem h))
    exact hab.mul_right hat

private lemma prod_dvd_of_prime_dvd (s : Finset ℕ) (m : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime ∧ p ∣ m := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      coprime_prod_of_prime s (fun p hp => (hs' p hp).1) a ha'.1 ha
    exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 (ih hs')

private lemma sum_log_eq_log_prod_nat (s : Finset ℕ) (hs : ∀ p ∈ s, p ≠ 0) :
    ∑ p ∈ s, Real.log (p : ℝ) = Real.log ((∏ p ∈ s, p : ℕ) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    have hs0 : ∀ p ∈ s, p ≠ 0 := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hprod0 : ∏ p ∈ s, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hprod0), ih hs0]

private lemma prime_dvd_factorial_iff {p m : ℕ} (hp : p.Prime) :
    p ∣ m.factorial ↔ p ≤ m := by
  induction m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.dvd_one]
    have := hp.two_le
    omega
  | succ m ih =>
    rw [Nat.factorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (h | h)
      · exact Nat.le_of_dvd (Nat.succ_pos m) h
      · omega
    · intro h
      by_cases heq : p = m + 1
      · left; rw [heq]
      · right; omega

private lemma lt_two_pow : ∀ r : ℕ, r < 2 ^ r := by
  intro r
  induction r with
  | zero => norm_num
  | succ r ih => rw [pow_succ]; omega

private def chebyshevTheta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)

private lemma chebyshev_theta_le : ∀ n : ℕ, chebyshevTheta n ≤ (2 * Real.log 2) * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hn0 : n = 0
    · subst hn0
      unfold chebyshevTheta
      have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h0]; simp
    · by_cases hn1 : n = 1
      · subst hn1
        unfold chebyshevTheta
        have h1 : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            have : p = 1 := by omega
            subst this; exact (Nat.not_prime_one hp).elim
          · intro h; simp at h
        rw [h1, Finset.sum_empty]
        positivity
      · by_cases hn2 : n = 2
        · subst hn2
          unfold chebyshevTheta
          have h2 : (Finset.Icc 1 2).filter Nat.Prime = {2} := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨h1, h2⟩, hp⟩
              have := hp.two_le; omega
            · rintro rfl; exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
          rw [h2, Finset.sum_singleton]
          push_cast
          linarith
        · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hnotprime : ¬ n.Prime := by
              intro hp
              rcases hp.eq_two_or_odd with h2 | hodd <;> omega
            have hfilt : (Finset.Icc 1 n).filter Nat.Prime =
                (Finset.Icc 1 (n - 1)).filter Nat.Prime := by
              ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨h1, h2⟩, hp⟩
                refine ⟨⟨h1, ?_⟩, hp⟩
                by_contra hlt
                have : p = n := by omega
                exact hnotprime (this ▸ hp)
              · rintro ⟨⟨h1, h2⟩, hp⟩
                exact ⟨⟨h1, by omega⟩, hp⟩
            have heq : chebyshevTheta n = chebyshevTheta (n - 1) := by
              unfold chebyshevTheta; rw [hfilt]
            have hih := ih (n - 1) (by omega)
            have hle_r : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            rw [heq]
            nlinarith
          · have hk1 : 1 ≤ k := by omega
            set A := (Finset.Icc 1 (k + 1)).filter Nat.Prime
            set B := (Finset.Ioc (k + 1) (2 * k + 1)).filter Nat.Prime
            have hdisj : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro p hpA hpB
              simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hpA hpB
              omega
            have hunion : (Finset.Icc 1 n).filter Nat.Prime = A ∪ B := by
              ext p
              simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
              constructor
              · rintro ⟨⟨h1, h2⟩, hp⟩
                by_cases hle : p ≤ k + 1
                · left; exact ⟨⟨h1, hle⟩, hp⟩
                · right; exact ⟨⟨by omega, by omega⟩, hp⟩
              · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
            have hsplit : chebyshevTheta n = chebyshevTheta (k + 1) + ∑ p ∈ B, Real.log (p : ℝ) := by
              unfold chebyshevTheta
              rw [hunion, Finset.sum_union hdisj]
            have hih := ih (k + 1) (by omega)
            have hdvd_choose : ∀ p ∈ B, p.Prime ∧ p ∣ Nat.choose (2 * k + 1) k := by
              intro p hpB
              simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hpB
              obtain ⟨⟨hp_gt, hp_le⟩, hp⟩ := hpB
              refine ⟨hp, ?_⟩
              have hfac : Nat.choose (2 * k + 1) k * k.factorial * (k + 1).factorial =
                  (2 * k + 1).factorial := by
                have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k + 1 by omega)
                have hsub : 2 * k + 1 - k = k + 1 := by omega
                rwa [hsub] at h
              have hdvd1 : p ∣ (2 * k + 1).factorial := (prime_dvd_factorial_iff hp).mpr hp_le
              have hndvd2 : ¬ p ∣ (k + 1).factorial := mt (prime_dvd_factorial_iff hp).mp (by omega)
              have hndvd3 : ¬ p ∣ k.factorial := mt (prime_dvd_factorial_iff hp).mp (by omega)
              rw [← hfac] at hdvd1
              rcases hp.dvd_mul.mp hdvd1 with h1 | h2
              · rcases hp.dvd_mul.mp h1 with h3 | h4
                · exact h3
                · exact absurd h4 hndvd3
              · exact absurd h2 hndvd2
            have hprod_dvd : (∏ p ∈ B, p) ∣ Nat.choose (2 * k + 1) k :=
              prod_dvd_of_prime_dvd B (Nat.choose (2 * k + 1) k) hdvd_choose
            have hprod_le_choose : ∏ p ∈ B, p ≤ Nat.choose (2 * k + 1) k :=
              Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod_dvd
            have hchoose_le : Nat.choose (2 * k + 1) k ≤ 4 ^ k := by
              have hsymm : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
                have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
                have hsub : 2 * k + 1 - k = k + 1 := by omega
                rwa [hsub] at h
              have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 2) := by
                intro i hi
                simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rw [Finset.mem_range]
                omega
              have hsum_le : Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) ≤
                  ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i := by
                have hpair : ∑ i ∈ ({k, k + 1} : Finset ℕ), Nat.choose (2 * k + 1) i =
                    Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) :=
                  Finset.sum_pair (by omega)
                rw [← hpair]
                exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              have htot : ∑ i ∈ Finset.range (2 * k + 2), Nat.choose (2 * k + 1) i =
                  2 ^ (2 * k + 1) := Nat.sum_range_choose (2 * k + 1)
              have h22 : (2 : ℕ) ^ 2 = 4 := rfl
              have hpow : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by
                rw [pow_succ, pow_mul, h22, mul_comm]
              omega
            have hprod_pos : 0 < ∏ p ∈ B, p :=
              Finset.prod_pos fun p hpB => (Finset.mem_filter.mp hpB).2.pos
            have hsumB : ∑ p ∈ B, Real.log (p : ℝ) ≤ (2 * Real.log 2) * (k : ℝ) := by
              have hlog_eq := sum_log_eq_log_prod_nat B fun p hpB =>
                (Finset.mem_filter.mp hpB).2.ne_zero
              rw [hlog_eq]
              have hle_r : ((∏ p ∈ B, p : ℕ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by
                exact_mod_cast le_trans hprod_le_choose hchoose_le
              have hpos_r : (0 : ℝ) < ((∏ p ∈ B, p : ℕ) : ℝ) := Nat.cast_pos.mpr hprod_pos
              have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              calc Real.log ((∏ p ∈ B, p : ℕ) : ℝ)
                  ≤ Real.log ((4 ^ k : ℕ) : ℝ) := Real.log_le_log hpos_r hle_r
                _ = Real.log ((4 : ℝ) ^ k) := by push_cast; rfl
                _ = (k : ℝ) * Real.log (4 : ℝ) := Real.log_pow (4 : ℝ) k
                _ = (k : ℝ) * Real.log ((2 : ℝ) ^ (2 : ℕ)) := by rw [h4]
                _ = (k : ℝ) * ((2 : ℕ) * Real.log 2) := by rw [Real.log_pow]
                _ = (2 * Real.log 2) * (k : ℝ) := by push_cast; ring
            have hn_cast : (n : ℝ) = ((k + 1 : ℕ) : ℝ) + (k : ℝ) := by
              rw [hk]; push_cast; ring
            rw [hsplit, hn_cast]
            linarith

private lemma pow_card_filter_le {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    b ^ ((Finset.Icc 1 m).filter (fun k => b ^ k ≤ m)).card ≤ m := by
  set S := (Finset.Icc 1 m).filter (fun k => b ^ k ≤ m)
  set j := S.card
  by_cases hj : j = 0
  · rw [hj, pow_zero]; exact hm
  · by_contra hlt
    push_neg at hlt
    have hsub : S ⊆ Finset.Ico 1 j := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      refine ⟨hk.1.1, ?_⟩
      by_contra hge
      push_neg at hge
      have hpow : b ^ j ≤ b ^ k := Nat.pow_le_pow_right (by omega) hge
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega

private def primePowCount (p m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter (fun k => p ^ k ≤ m)).card

private lemma mul_card_filter_pow_le {q f m : ℕ} (hq : 2 ≤ q) (hf : 1 ≤ f) (hm : 1 ≤ m) :
    f * ((Finset.Icc 1 m).filter (fun k => (q ^ f) ^ k ≤ m)).card ≤ primePowCount q m := by
  set k := ((Finset.Icc 1 m).filter (fun r => (q ^ f) ^ r ≤ m)).card
  by_cases hk : k = 0
  · simp [hk]
  · have hqf : 2 ≤ q ^ f := by
      calc 2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ f := Nat.pow_le_pow_right (by omega) hf
    have hpow_le : q ^ (f * k) ≤ m := by
      rw [pow_mul]
      exact pow_card_filter_le hqf hm
    have hfk_le_m : f * k ≤ m := by
      have h1 : f * k < 2 ^ (f * k) := lt_two_pow (f * k)
      have h2 : 2 ^ (f * k) ≤ q ^ (f * k) := Nat.pow_le_pow_left hq (f * k)
      omega
    have hsub : Finset.Icc 1 (f * k) ⊆ (Finset.Icc 1 m).filter (fun j => q ^ j ≤ m) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hj.1, by omega⟩, ?_⟩
      exact le_trans (Nat.pow_le_pow_right (by omega) hj.2) hpow_le
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    unfold primePowCount
    omega

private def chebyshevPsiNat (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (primePowCount p m : ℝ) * Real.log (p : ℝ)

private lemma chebyshev_psi_nat_le (m : ℕ) :
    chebyshevPsiNat m ≤ (2 * Real.log 2 + 2) * (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    unfold chebyshevPsiNat
    have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h0]; simp
  · have hm1 : 1 ≤ m := by omega
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    set P := (Finset.Icc 1 m).filter Nat.Prime
    have hsplit : chebyshevPsiNat m =
        (∑ p ∈ P.filter (fun p => p ^ 2 ≤ m), (primePowCount p m : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ P.filter (fun p => ¬ p ^ 2 ≤ m), (primePowCount p m : ℝ) * Real.log (p : ℝ)) := by
      unfold chebyshevPsiNat
      exact (Finset.sum_filter_add_sum_filter_not P (fun p => p ^ 2 ≤ m) _).symm
    have hlarge :
        ∑ p ∈ P.filter (fun p => ¬ p ^ 2 ≤ m), (primePowCount p m : ℝ) * Real.log (p : ℝ) ≤
          (2 * Real.log 2) * (m : ℝ) := by
      have hterm : ∀ p ∈ P.filter (fun p => ¬ p ^ 2 ≤ m),
          (primePowCount p m : ℝ) * Real.log (p : ℝ) ≤ Real.log (p : ℝ) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp.1).2
        have hcnt : primePowCount p m ≤ 1 := by
          unfold primePowCount
          have hsub : (Finset.Icc 1 m).filter (fun k => p ^ k ≤ m) ⊆ {1} := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_Icc] at hk
            rw [Finset.mem_singleton]
            by_contra hne
            have hk2 : 2 ≤ k := by omega
            have hpow : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_prime.pos hk2
            exact hp.2 (le_trans hpow hk.2)
          exact le_trans (Finset.card_le_card hsub) (by simp)
        have hcnt_r : (primePowCount p m : ℝ) ≤ 1 := by exact_mod_cast hcnt
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) hp_prime.two_le)
        nlinarith
      calc ∑ p ∈ P.filter (fun p => ¬ p ^ 2 ≤ m), (primePowCount p m : ℝ) * Real.log (p : ℝ)
          ≤ ∑ p ∈ P.filter (fun p => ¬ p ^ 2 ≤ m), Real.log (p : ℝ) := Finset.sum_le_sum hterm
        _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P) fun p hp _ => ?_
            have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
            exact Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) hp_prime.two_le)
        _ = chebyshevTheta m := rfl
        _ ≤ (2 * Real.log 2) * (m : ℝ) := chebyshev_theta_le m
    have hsmall :
        ∑ p ∈ P.filter (fun p => p ^ 2 ≤ m), (primePowCount p m : ℝ) * Real.log (p : ℝ) ≤
          2 * (m : ℝ) := by
      have hterm : ∀ p ∈ P.filter (fun p => p ^ 2 ≤ m),
          (primePowCount p m : ℝ) * Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hp_prime : p.Prime := (Finset.mem_filter.mp hp.1).2
        have hpow_le : p ^ primePowCount p m ≤ m := pow_card_filter_le hp_prime.two_le hm1
        have hpow_pos : (0 : ℝ) < ((p ^ primePowCount p m : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pow_pos hp_prime.pos)
        calc (primePowCount p m : ℝ) * Real.log (p : ℝ)
            = Real.log ((p : ℝ) ^ primePowCount p m) := (Real.log_pow (p : ℝ) _).symm
          _ = Real.log ((p ^ primePowCount p m : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ Real.log (m : ℝ) := Real.log_le_log hpow_pos (by exact_mod_cast hpow_le)
      have hsub_sqrt : P.filter (fun p => p ^ 2 ≤ m) ⊆ Finset.Icc 1 (Nat.sqrt m) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        have hp_mem := Finset.mem_filter.mp hp.1
        rw [Finset.mem_Icc] at hp_mem ⊢
        refine ⟨hp_mem.1.1, Nat.le_sqrt.mpr ?_⟩
        simpa [sq] using hp.2
      have hcard_le : ((P.filter (fun p => p ^ 2 ≤ m)).card : ℝ) ≤ (Nat.sqrt m : ℝ) := by
        have h1 := Finset.card_le_card hsub_sqrt
        rw [Nat.card_Icc] at h1
        exact_mod_cast le_trans h1 (by omega : Nat.sqrt m + 1 - 1 ≤ Nat.sqrt m)
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_r
      have hsqrt_mul_log : (Nat.sqrt m : ℝ) * Real.log (m : ℝ) ≤ 2 * (m : ℝ) := by
        set r := Real.sqrt (m : ℝ)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr_sq : r ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
        have hsqrt_le_r : (Nat.sqrt m : ℝ) ≤ r := by
          have h1 : (Nat.sqrt m : ℝ) ^ 2 ≤ r ^ 2 := by
            rw [hr_sq, sq]
            exact_mod_cast Nat.sqrt_le m
          have h2 : 0 ≤ (Nat.sqrt m : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hlogm_le : Real.log (m : ℝ) ≤ 2 * r := by
          have h1 : Real.log (m : ℝ) = 2 * Real.log r := by
            rw [← hr_sq, Real.log_pow]; push_cast; rfl
          have h2 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
          linarith
        calc (Nat.sqrt m : ℝ) * Real.log (m : ℝ)
            ≤ r * (2 * r) := mul_le_mul hsqrt_le_r hlogm_le hlogm_nn hr_pos.le
          _ = 2 * r ^ 2 := by ring
          _ = 2 * (m : ℝ) := by rw [hr_sq]
      calc ∑ p ∈ P.filter (fun p => p ^ 2 ≤ m), (primePowCount p m : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _p ∈ P.filter (fun p => p ^ 2 ≤ m), Real.log (m : ℝ) := Finset.sum_le_sum hterm
        _ = ((P.filter (fun p => p ^ 2 ≤ m)).card : ℝ) * Real.log (m : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.sqrt m : ℝ) * Real.log (m : ℝ) := mul_le_mul_of_nonneg_right hcard_le hlogm_nn
        _ ≤ 2 * (m : ℝ) := hsqrt_mul_log
    rw [hsplit]
    linarith

private lemma exists_bound_of_isBigO_atTop_rpow {f : ℝ → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hO : f =O[atTop] fun x : ℝ => x ^ η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → |f (n : ℝ)| ≤ B * (n : ℝ) ^ η := by
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨c, hc⟩ := hO
  rw [Filter.eventually_atTop] at hc
  obtain ⟨X₀, hX₀⟩ := hc
  set M : ℕ := max ⌈X₀⌉₊ 1
  set S : ℝ := ∑ k ∈ Finset.Icc 1 M, |f (k : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨max (max c 0) S, le_trans (le_max_right c 0) (le_max_left _ _), fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ η := by
    calc (1 : ℝ) = (1 : ℝ) ^ η := (Real.one_rpow η).symm
      _ ≤ (n : ℝ) ^ η := Real.rpow_le_rpow (by norm_num) hn1 hη
  have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ η := by linarith
  by_cases hM : M ≤ n
  · have hX : X₀ ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil X₀) (by exact_mod_cast le_trans (le_max_left _ _) hM)
    have hnorm := hX₀ (n : ℝ) hX
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow_nn] at hnorm
    have hc_le : c ≤ max (max c 0) S := le_trans (le_max_left c 0) (le_max_left _ _)
    nlinarith
  · have hnM : n ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hn, by omega⟩
    have hleS : |f (n : ℝ)| ≤ S := by
      change |f (n : ℝ)| ≤ ∑ k ∈ Finset.Icc 1 M, |f (k : ℝ)|
      exact Finset.single_le_sum (f := fun k : ℕ => |f (k : ℝ)|) (s := Finset.Icc 1 M)
        (fun k _ => abs_nonneg _) hnM
    have hS_le : S ≤ max (max c 0) S := le_max_right _ _
    nlinarith

private lemma exists_card_idealsLE_sub_bound (K : Type*) [Field K] [NumberField K] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      |((TauCeti.idealsLE K (n : ℝ)).card : ℝ) - NumberField.dedekindZeta_residue K * (n : ℝ)| ≤
        B * (n : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_pos
  have hinv_le : (Module.finrank ℚ K : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_one (by linarith)]
    exact hd1
  exact exists_bound_of_isBigO_atTop_rpow (by linarith) (TauCeti.isBigO_card_idealsLE_sub K)

private lemma mertens_first_from_chebyshev_nat {a w₁ w₂ : ℕ → ℝ} {ρ B α C₁ : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hα0 : 0 < α) (hα1 : α ≤ 1) (hC₁ : 0 ≤ C₁)
    (hw₁ : ∀ n, 0 ≤ w₁ n) (hw₂ : ∀ n, 0 ≤ w₂ n)
    (hS : ∀ n : ℕ, 1 ≤ n →
      |(∑ k ∈ Finset.Icc 1 n, a k) - ρ * (n : ℝ)| ≤ B * (n : ℝ) ^ (1 - α))
    (hpsi : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, (w₁ n + w₂ n) ≤ C₁ * (m : ℝ))
    (hcheb : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, a n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) * (∑ k ∈ Finset.Icc 1 (N / n), a k))
    (hw₂_bound : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, w₂ n / (n : ℝ) ≤ 2 * ∑ n ∈ Finset.Icc 1 N, w₁ n / (n : ℝ) ^ 2) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w₁ n / (n : ℝ) - Real.log x| ≤ C := by
  set η : ℝ := 1 - α
  have hη0 : 0 ≤ η := by linarith
  have hη1 : η < 1 := by linarith
  set K_dyad : ℝ := 2 * C₁ * (2 : ℝ) ^ (1 - η) / ((2 : ℝ) ^ (1 - η) - 1)
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ (1 - η) := Real.one_lt_rpow (by norm_num) (by linarith)
  refine ⟨(B / α + 2 * ρ + B + (B + ρ) * K_dyad) / ρ + 8 * C₁ + 1, fun x hx => ?_⟩
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by simpa using hx)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlhs := sum_nat_mul_log_sub_le hρ hB hα0 hα1 hS hN_ge2
  rw [Nat.floor_natCast] at hlhs
  have hsum_err :
      |∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) * (∑ k ∈ Finset.Icc 1 (N / n), a k) -
          ρ * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ)| ≤
        (B + ρ) * K_dyad * (N : ℝ) := by
    have heq :
        ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) * (∑ k ∈ Finset.Icc 1 (N / n), a k) -
          ρ * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N,
          (w₁ n + w₂ n) * ((∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N : ℝ) / (n : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [heq]
    have hbound_sum :
        ∑ n ∈ Finset.Icc 1 N,
            |(w₁ n + w₂ n) * ((∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N : ℝ) / (n : ℝ)))| ≤
          (B + ρ) * (N : ℝ) ^ η * ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) ^ η := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n := hn.1
      have hnN : n ≤ N := hn.2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq1 : 1 ≤ N / n := Nat.div_pos hnN (by omega)
      have hq_le : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        exact_mod_cast Nat.div_mul_le_self N n
      have hq_gt : (N : ℝ) / (n : ℝ) < ((N / n : ℕ) : ℝ) + 1 := by
        have hmod : N % n < n := Nat.mod_lt N (by omega)
        have hdiv : n * (N / n) + N % n = N := Nat.div_add_mod N n
        have hlt_nat : N < n * (N / n + 1) := by rw [mul_add, mul_one]; omega
        have hlt_r : (N : ℝ) < (n : ℝ) * (((N / n : ℕ) : ℝ) + 1) := by exact_mod_cast hlt_nat
        rw [div_lt_iff₀ hn_pos]
        linarith
      have hdiv_ge1 : (1 : ℝ) ≤ (N : ℝ) / (n : ℝ) :=
        (one_le_div hn_pos).mpr (by exact_mod_cast hnN)
      have hq_rpow : ((N / n : ℕ) : ℝ) ^ η ≤ ((N : ℝ) / (n : ℝ)) ^ η :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hq_le hη0
      have hone_rpow : (1 : ℝ) ≤ ((N : ℝ) / (n : ℝ)) ^ η := by
        calc (1 : ℝ) = (1 : ℝ) ^ η := (Real.one_rpow η).symm
          _ ≤ ((N : ℝ) / (n : ℝ)) ^ η := Real.rpow_le_rpow (by norm_num) hdiv_ge1 hη0
      have hSq :
          |(∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N : ℝ) / (n : ℝ))| ≤
            (B + ρ) * ((N : ℝ) / (n : ℝ)) ^ η := by
        have hsplit_q :
            (∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N : ℝ) / (n : ℝ)) =
              ((∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N / n : ℕ) : ℝ)) +
              (-(ρ * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ)))) := by ring
        rw [hsplit_q]
        have htri := abs_add_le
          ((∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N / n : ℕ) : ℝ))
          (-(ρ * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ))))
        have hdiff_nn : 0 ≤ (N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ) := by linarith
        rw [abs_neg, abs_mul, abs_of_pos hρ, abs_of_nonneg hdiff_nn] at htri
        have h1 := hS (N / n) hq1
        have hB_le : B * ((N / n : ℕ) : ℝ) ^ η ≤ B * ((N : ℝ) / (n : ℝ)) ^ η :=
          mul_le_mul_of_nonneg_left hq_rpow hB
        have hρ_le : ρ * ((N : ℝ) / (n : ℝ) - ((N / n : ℕ) : ℝ)) ≤
            ρ * ((N : ℝ) / (n : ℝ)) ^ η := by nlinarith
        linarith
      have hdiv_rpow : ((N : ℝ) / (n : ℝ)) ^ η = (N : ℝ) ^ η / (n : ℝ) ^ η :=
        Real.div_rpow hN_pos.le hn_pos.le η
      have hw_nn : 0 ≤ w₁ n + w₂ n := add_nonneg (hw₁ n) (hw₂ n)
      rw [abs_mul, abs_of_nonneg hw_nn]
      calc (w₁ n + w₂ n) * |(∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N : ℝ) / (n : ℝ))|
          ≤ (w₁ n + w₂ n) * ((B + ρ) * ((N : ℝ) / (n : ℝ)) ^ η) :=
            mul_le_mul_of_nonneg_left hSq hw_nn
        _ = (w₁ n + w₂ n) * ((B + ρ) * ((N : ℝ) ^ η / (n : ℝ) ^ η)) := by rw [hdiv_rpow]
        _ = (B + ρ) * (N : ℝ) ^ η * ((w₁ n + w₂ n) / (n : ℝ) ^ η) := by ring
    have hdyad := sum_dyadic_rpow_neg_le
      (fun n => add_nonneg (hw₁ n) (hw₂ n)) hC₁ hη0 hη1 hpsi hN1
    have hpow_mul : (N : ℝ) ^ η * (N : ℝ) ^ (1 - η) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      have : η + (1 - η) = 1 := by ring
      rw [this, Real.rpow_one]
    calc |∑ n ∈ Finset.Icc 1 N,
            (w₁ n + w₂ n) * ((∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N : ℝ) / (n : ℝ)))|
        ≤ ∑ n ∈ Finset.Icc 1 N,
            |(w₁ n + w₂ n) * ((∑ k ∈ Finset.Icc 1 (N / n), a k) - ρ * ((N : ℝ) / (n : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (B + ρ) * (N : ℝ) ^ η * ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) ^ η := hbound_sum
      _ ≤ (B + ρ) * (N : ℝ) ^ η * (K_dyad * (N : ℝ) ^ (1 - η)) :=
          mul_le_mul_of_nonneg_left hdyad (mul_nonneg (by linarith) (Real.rpow_nonneg hN_pos.le η))
      _ = (B + ρ) * K_dyad * ((N : ℝ) ^ η * (N : ℝ) ^ (1 - η)) := by ring
      _ = (B + ρ) * K_dyad * (N : ℝ) := by rw [hpow_mul]
  have hcomb_N :
      |ρ * (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) - Real.log (N : ℝ))| ≤
        (B / α + 2 * ρ + B + (B + ρ) * K_dyad) * (N : ℝ) := by
    have heq :
        ρ * (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) - Real.log (N : ℝ)) =
          (∑ n ∈ Finset.Icc 1 N, a n * Real.log (n : ℝ) - ρ * (N : ℝ) * Real.log (N : ℝ)) -
          (∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) * (∑ k ∈ Finset.Icc 1 (N / n), a k) -
            ρ * (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ)) := by
      rw [hcheb N hN2]; ring
    rw [heq]
    have h1 := abs_le.mp hlhs
    have h2 := abs_le.mp hsum_err
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmain_N :
      |∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) - Real.log (N : ℝ)| ≤
        (B / α + 2 * ρ + B + (B + ρ) * K_dyad) / ρ := by
    rw [abs_mul, abs_of_pos (mul_pos hρ hN_pos)] at hcomb_N
    rw [le_div_iff₀ hρ]
    have hmul_le :
        (|∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) - Real.log (N : ℝ)| * ρ) * (N : ℝ) ≤
          (B / α + 2 * ρ + B + (B + ρ) * K_dyad) * (N : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul_le hN_pos
  have hw2_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, w₂ n / (n : ℝ) :=
    Finset.sum_nonneg fun n _ => div_nonneg (hw₂ n) (Nat.cast_nonneg n)
  have hw2_le : ∑ n ∈ Finset.Icc 1 N, w₂ n / (n : ℝ) ≤ 8 * C₁ := by
    have h1 := hw₂_bound N hN2
    have h2 : ∑ n ∈ Finset.Icc 1 N, w₁ n / (n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      exact div_le_div_of_nonneg_right (by linarith [hw₂ n]) (sq_nonneg _)
    have h3 := sum_dyadic_sq_le (fun n => add_nonneg (hw₁ n) (hw₂ n)) hC₁ hpsi hN1
    linarith
  have hlog_ge : 0 ≤ Real.log x - Real.log (N : ℝ) := by
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    linarith [Real.log_le_log hN_pos hN_le_x]
  have hlog_le : Real.log x - Real.log (N : ℝ) ≤ 1 := by
    have hx_pos : (0 : ℝ) < x := by linarith
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    rw [← Real.log_div (ne_of_gt hx_pos) (ne_of_gt hN_pos)]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hN_pos)
    have h2 : x / (N : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hN_pos]
      linarith
    linarith
  have hsum_split :
      ∑ n ∈ Finset.Icc 1 N, (w₁ n + w₂ n) / (n : ℝ) =
        (∑ n ∈ Finset.Icc 1 N, w₁ n / (n : ℝ)) + (∑ n ∈ Finset.Icc 1 N, w₂ n / (n : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => add_div _ _ _
  rw [hsum_split] at hmain_N
  have hm := abs_le.mp hmain_N
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_by_parts_from_two (a f : ℕ → ℝ) : ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Finset.Icc 2 N, a n * f n =
      (∑ k ∈ Finset.Icc 2 N, a k) * f N -
        ∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (f (n + 1) - f n) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc 2 (2 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, Finset.Icc_self]
    simp
  | succ m hm ih =>
    have hIcc1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem1 : m + 1 ∉ Finset.Icc 2 m := by
      simp only [Finset.mem_Icc]; omega
    have hIcc2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem2 : m ∉ Finset.Icc 2 (m - 1) := by
      simp only [Finset.mem_Icc]; omega
    have htail :
        ∑ n ∈ Finset.Icc 2 m, (∑ k ∈ Finset.Icc 2 n, a k) * (f (n + 1) - f n) =
          (∑ k ∈ Finset.Icc 2 m, a k) * (f (m + 1) - f m) +
            ∑ n ∈ Finset.Icc 2 (m - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (f (n + 1) - f n) := by
      conv_lhs => rw [hIcc2]
      rw [Finset.sum_insert hnotmem2]
    rw [hIcc1, Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem1, ih]
    simp only [Nat.add_sub_cancel]
    rw [htail]
    ring

private lemma sum_Icc_two_eq_sum_range (F : ℕ → ℝ) : ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Finset.Icc 2 (N - 1), F n = ∑ k ∈ Finset.range (N - 2), F (k + 2) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : Finset.Icc 2 (2 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1]
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m ∉ Finset.Icc 2 (m - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 - 2 = (m - 2) + 1 := by omega
    have hm2 : m - 2 + 2 = m := by omega
    rw [hsub1, hsub2, hIcc, Finset.sum_insert hnotmem, Finset.sum_range_succ, ih, hm2]
    ring

private lemma sum_range_add_aux (g : ℕ → ℝ) (m : ℕ) : ∀ k : ℕ,
    ∑ i ∈ Finset.range (m + k), g i =
      (∑ i ∈ Finset.range m, g i) + ∑ i ∈ Finset.range k, g (m + i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private def invLogStep (k : ℕ) : ℝ :=
  (Real.log ((k + 2 : ℕ) : ℝ))⁻¹ - (Real.log ((k + 3 : ℕ) : ℝ))⁻¹

private lemma log_nat_add_two_pos (k : ℕ) : 0 < Real.log ((k + 2 : ℕ) : ℝ) := by
  apply Real.log_pos
  have : (1 : ℕ) < k + 2 := by omega
  exact_mod_cast this

private lemma invLogStep_nonneg (k : ℕ) : 0 ≤ invLogStep k := by
  unfold invLogStep
  have h1 : 0 < Real.log ((k + 2 : ℕ) : ℝ) := log_nat_add_two_pos k
  have h2 : Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 3 : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    have : k + 2 ≤ k + 3 := by omega
    exact_mod_cast this
  have h3 : 0 < Real.log ((k + 3 : ℕ) : ℝ) := lt_of_lt_of_le h1 h2
  have hmul :
      ((Real.log ((k + 2 : ℕ) : ℝ))⁻¹ - (Real.log ((k + 3 : ℕ) : ℝ))⁻¹) *
        (Real.log ((k + 2 : ℕ) : ℝ) * Real.log ((k + 3 : ℕ) : ℝ)) =
      Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) := by
    field_simp [ne_of_gt h1, ne_of_gt h3]
  have hprod : 0 < Real.log ((k + 2 : ℕ) : ℝ) * Real.log ((k + 3 : ℕ) : ℝ) := mul_pos h1 h3
  nlinarith

private lemma sum_range_invLogStep (k : ℕ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, invLogStep (k + i) =
      (Real.log ((k + 2 : ℕ) : ℝ))⁻¹ - (Real.log ((k + m + 2 : ℕ) : ℝ))⁻¹ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold invLogStep
    have h1 : k + m + 3 = k + (m + 1) + 2 := by omega
    rw [h1]
    ring

private lemma sum_range_log_log : ∀ m : ℕ,
    ∑ k ∈ Finset.range m,
      (Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ))) =
    Real.log (Real.log ((m + 2 : ℕ) : ℝ)) - Real.log (Real.log 2) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : m + 3 = m + 1 + 2 := by omega
    rw [h1]
    ring

private lemma exists_limit_of_nonneg_le_invLogStep {g : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg0 : ∀ k, 0 ≤ g k) (hgle : ∀ k, g k ≤ B * invLogStep k) :
    ∃ L : ℝ, ∀ m : ℕ,
      0 ≤ L - ∑ i ∈ Finset.range m, g i ∧
      L - ∑ i ∈ Finset.range m, g i ≤ B * (Real.log ((m + 2 : ℕ) : ℝ))⁻¹ := by
  let G : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, g i
  have hbdd : BddAbove (Set.range G) := by
    refine ⟨B * (Real.log 2)⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : G n ≤ ∑ i ∈ Finset.range n, B * invLogStep i :=
      Finset.sum_le_sum fun i _ => hgle i
    have h2 : ∑ i ∈ Finset.range n, B * invLogStep i = B * ∑ i ∈ Finset.range n, invLogStep i := by
      rw [Finset.mul_sum]
    have h3 : ∑ i ∈ Finset.range n, invLogStep i =
        (Real.log 2)⁻¹ - (Real.log ((n + 2 : ℕ) : ℝ))⁻¹ := by
      simpa using sum_range_invLogStep 0 n
    have hpos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := log_nat_add_two_pos n
    have hinv_nn : 0 ≤ (Real.log ((n + 2 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith
  refine ⟨iSup G, fun m => ?_⟩
  constructor
  · have hle : G m ≤ iSup G := le_ciSup hbdd m
    linarith
  · have hle : iSup G ≤ G m + B * (Real.log ((m + 2 : ℕ) : ℝ))⁻¹ := by
      refine ciSup_le fun n => ?_
      by_cases hnm : n ≤ m
      · have hsub : Finset.range n ⊆ Finset.range m := Finset.range_mono hnm
        have hGn : G n ≤ G m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hg0 i
        have hpos : 0 < Real.log ((m + 2 : ℕ) : ℝ) := log_nat_add_two_pos m
        have hinv_nn : 0 ≤ (Real.log ((m + 2 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hpos.le
        nlinarith
      · set k := n - m
        have hnk : n = m + k := by omega
        have hsplit : G n = G m + ∑ i ∈ Finset.range k, g (m + i) := by
          show ∑ i ∈ Finset.range n, g i =
            (∑ i ∈ Finset.range m, g i) + ∑ i ∈ Finset.range k, g (m + i)
          rw [hnk]
          exact sum_range_add_aux g m k
        have h1 : ∑ i ∈ Finset.range k, g (m + i) ≤
            ∑ i ∈ Finset.range k, B * invLogStep (m + i) :=
          Finset.sum_le_sum fun i _ => hgle (m + i)
        have h2 : ∑ i ∈ Finset.range k, B * invLogStep (m + i) =
            B * ∑ i ∈ Finset.range k, invLogStep (m + i) := by
          rw [Finset.mul_sum]
        have h3 := sum_range_invLogStep m k
        have hpos : 0 < Real.log ((m + k + 2 : ℕ) : ℝ) := log_nat_add_two_pos (m + k)
        have hinv_nn : 0 ≤ (Real.log ((m + k + 2 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr hpos.le
        nlinarith
    linarith

private lemma mertens_second_from_first_nat {a : ℕ → ℝ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hfirst : ∀ N : ℕ, 2 ≤ N → |(∑ n ∈ Finset.Icc 2 N, a n) - Real.log (N : ℝ)| ≤ C₀) :
    ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n / Real.log (n : ℝ) - Real.log (Real.log x) - M| ≤
        C / Real.log x := by
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 2 n, a k
  let E : ℕ → ℝ := fun n => S n - Real.log (n : ℝ)
  let d : ℕ → ℝ := fun k =>
    Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ)) -
      (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) / Real.log ((k + 3 : ℕ) : ℝ)
  let p : ℕ → ℝ := fun k => (E (k + 2) + C₀) * invLogStep k
  have hd_bounds : ∀ k : ℕ, 0 ≤ d k ∧ d k ≤ 1 * invLogStep k := by
    intro k
    have hu : 0 < Real.log ((k + 2 : ℕ) : ℝ) := log_nat_add_two_pos k
    have hv : 0 < Real.log ((k + 3 : ℕ) : ℝ) := by
      have : k + 3 = (k + 1) + 2 := by omega
      rw [this]; exact log_nat_add_two_pos (k + 1)
    have hlow : (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
        Real.log ((k + 3 : ℕ) : ℝ) ≤
        Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
      rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)] at h1
      have h2 : (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
          Real.log ((k + 3 : ℕ) : ℝ) =
          1 - Real.log ((k + 2 : ℕ) : ℝ) / Real.log ((k + 3 : ℕ) : ℝ) := by
        rw [sub_div, div_self (ne_of_gt hv)]
      linarith
    have hhigh : Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ)) ≤
        (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
        Real.log ((k + 2 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
      rw [Real.log_div (ne_of_gt hv) (ne_of_gt hu)] at h1
      have h2 : (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
          Real.log ((k + 2 : ℕ) : ℝ) =
          Real.log ((k + 3 : ℕ) : ℝ) / Real.log ((k + 2 : ℕ) : ℝ) - 1 := by
        rw [sub_div, div_self (ne_of_gt hu)]
      linarith
    have hdiff_le : Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      have hk1 : 1 ≤ k + 2 := by omega
      have h1 := log_succ_sub_log_le_inv hk1
      have h2 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hk1
      have h3 : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact h2
      have h4 : k + 2 + 1 = k + 3 := by omega
      rw [h4] at h1
      linarith
    have hident :
        (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) / Real.log ((k + 2 : ℕ) : ℝ) -
        (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) / Real.log ((k + 3 : ℕ) : ℝ) =
        (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) * invLogStep k := by
      unfold invLogStep
      rw [mul_sub, ← div_eq_mul_inv, ← div_eq_mul_inv]
    have hstep_nn : 0 ≤ invLogStep k := invLogStep_nonneg k
    constructor
    · show 0 ≤ _; linarith
    · show _ ≤ 1 * invLogStep k; nlinarith
  have hp_bounds : ∀ k : ℕ, 0 ≤ p k ∧ p k ≤ (2 * C₀) * invLogStep k := by
    intro k
    have hE := abs_le.mp (hfirst (k + 2) (by omega))
    have hstep := invLogStep_nonneg k
    constructor <;> nlinarith
  obtain ⟨L_d, hLd⟩ := exists_limit_of_nonneg_le_invLogStep
    (by norm_num) (fun k => (hd_bounds k).1) (fun k => (hd_bounds k).2)
  obtain ⟨L_p, hLp⟩ := exists_limit_of_nonneg_le_invLogStep
    (by linarith) (fun k => (hp_bounds k).1) (fun k => (hp_bounds k).2)
  refine ⟨1 - Real.log (Real.log 2) - L_d + L_p - C₀ * (Real.log 2)⁻¹, 4 * C₀ + 4, fun x hx => ?_⟩
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by simpa using hx)
  set m := N - 2
  have hm2 : m + 2 = N := by omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    rw [← hm2]; exact log_nat_add_two_pos m
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsum_parts :
      ∑ n ∈ Finset.Icc 2 N, a n / Real.log (n : ℝ) =
        S N * (Real.log (N : ℝ))⁻¹ + ∑ k ∈ Finset.range m, S (k + 2) * invLogStep k := by
    have h1 : ∑ n ∈ Finset.Icc 2 N, a n / Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 2 N, a n * (Real.log (n : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl fun n _ => div_eq_mul_inv _ _
    rw [h1, sum_by_parts_from_two a (fun n => (Real.log (n : ℝ))⁻¹) N hN2]
    have hneg :
        -(∑ n ∈ Finset.Icc 2 (N - 1),
            S n * ((Real.log ((n + 1 : ℕ) : ℝ))⁻¹ - (Real.log (n : ℝ))⁻¹)) =
        ∑ n ∈ Finset.Icc 2 (N - 1),
            S n * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hshift := sum_Icc_two_eq_sum_range
      (fun n => S n * ((Real.log (n : ℝ))⁻¹ - (Real.log ((n + 1 : ℕ) : ℝ))⁻¹)) N hN2
    have hcongr :
        ∑ k ∈ Finset.range m,
            S (k + 2) * ((Real.log ((k + 2 : ℕ) : ℝ))⁻¹ - (Real.log ((k + 2 + 1 : ℕ) : ℝ))⁻¹) =
        ∑ k ∈ Finset.range m, S (k + 2) * invLogStep k := by
      refine Finset.sum_congr rfl fun k _ => by
        unfold invLogStep
        have : k + 2 + 1 = k + 3 := by omega
        rw [this]
    have hS_eq : S N = ∑ k ∈ Finset.Icc 2 N, a k := rfl
    linarith
  have hterm : ∀ k : ℕ,
      S (k + 2) * invLogStep k =
        (Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ))) -
          d k + p k - C₀ * invLogStep k := by
    intro k
    have hu : 0 < Real.log ((k + 2 : ℕ) : ℝ) := log_nat_add_two_pos k
    have hv : 0 < Real.log ((k + 3 : ℕ) : ℝ) := by
      have : k + 3 = (k + 1) + 2 := by omega
      rw [this]; exact log_nat_add_two_pos (k + 1)
    have hmul : Real.log ((k + 2 : ℕ) : ℝ) * invLogStep k =
        (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
          Real.log ((k + 3 : ℕ) : ℝ) := by
      unfold invLogStep
      rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hu), ← div_eq_mul_inv, sub_div, div_self (ne_of_gt hv)]
    have hS_split : S (k + 2) = Real.log ((k + 2 : ℕ) : ℝ) + E (k + 2) := by
      show S (k + 2) = Real.log ((k + 2 : ℕ) : ℝ) + (S (k + 2) - Real.log ((k + 2 : ℕ) : ℝ))
      ring
    have hp_eq : p k = E (k + 2) * invLogStep k + C₀ * invLogStep k := by
      show (E (k + 2) + C₀) * invLogStep k = _
      ring
    have hd_eq : d k =
        Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ)) -
        (Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ)) /
          Real.log ((k + 3 : ℕ) : ℝ) := rfl
    rw [hS_split, add_mul, hmul]
    linarith
  have hsum_k :
      ∑ k ∈ Finset.range m, S (k + 2) * invLogStep k =
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2)) -
        (∑ k ∈ Finset.range m, d k) +
        (∑ k ∈ Finset.range m, p k) -
        C₀ * ((Real.log 2)⁻¹ - (Real.log (N : ℝ))⁻¹) := by
    have hcongr :
        ∑ k ∈ Finset.range m, S (k + 2) * invLogStep k =
          ∑ k ∈ Finset.range m,
            ((Real.log (Real.log ((k + 3 : ℕ) : ℝ)) - Real.log (Real.log ((k + 2 : ℕ) : ℝ))) -
              d k + p k - C₀ * invLogStep k) :=
      Finset.sum_congr rfl fun k _ => hterm k
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_range_log_log]
    have hstep_sum : ∑ k ∈ Finset.range m, invLogStep k =
        (Real.log 2)⁻¹ - (Real.log ((m + 2 : ℕ) : ℝ))⁻¹ := by
      simpa using sum_range_invLogStep 0 m
    rw [hstep_sum, hm2]
  have hSN : S N * (Real.log (N : ℝ))⁻¹ = 1 + E N * (Real.log (N : ℝ))⁻¹ := by
    have hS_split : S N = Real.log (N : ℝ) + E N := by
      show S N = Real.log (N : ℝ) + (S N - Real.log (N : ℝ))
      ring
    rw [hS_split, add_mul, mul_inv_cancel₀ (ne_of_gt hlogN_pos)]
  have hdiff_eq :
      ∑ n ∈ Finset.Icc 2 N, a n / Real.log (n : ℝ) - Real.log (Real.log x) -
        (1 - Real.log (Real.log 2) - L_d + L_p - C₀ * (Real.log 2)⁻¹) =
      E N * (Real.log (N : ℝ))⁻¹ +
      (Real.log (Real.log (N : ℝ)) - Real.log (Real.log x)) +
      (L_d - ∑ k ∈ Finset.range m, d k) +
      ((∑ k ∈ Finset.range m, p k - L_p) + C₀ * (Real.log (N : ℝ))⁻¹) := by
    rw [hsum_parts, hSN, hsum_k]
    ring
  rw [hdiff_eq]
  have hinvN_pos : 0 < (Real.log (N : ℝ))⁻¹ := inv_pos.mpr hlogN_pos
  have hE_bound : |E N * (Real.log (N : ℝ))⁻¹| ≤ C₀ * (Real.log (N : ℝ))⁻¹ := by
    rw [abs_mul, abs_of_pos hinvN_pos]
    exact mul_le_mul_of_nonneg_right (hfirst N hN2) hinvN_pos.le
  have hll_bound : |Real.log (Real.log (N : ℝ)) - Real.log (Real.log x)| ≤ (Real.log (N : ℝ))⁻¹ := by
    have hN_le_x : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_le_logx : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN_pos hN_le_x
    have hlogx_le_logN1 : Real.log x ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hlogN1_pos : 0 < Real.log ((N + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogx_pos hlogx_le_logN1
    have hll1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log x) :=
      Real.log_le_log hlogN_pos hlogN_le_logx
    have hll2 : Real.log (Real.log x) ≤ Real.log (Real.log ((N + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hlogx_pos hlogx_le_logN1
    have hll_diff :
        Real.log (Real.log ((N + 1 : ℕ) : ℝ)) - Real.log (Real.log (N : ℝ)) ≤
          (Real.log (N : ℝ))⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogN1_pos hlogN_pos)
      rw [Real.log_div (ne_of_gt hlogN1_pos) (ne_of_gt hlogN_pos)] at h1
      have h2 : Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) ≤ 1 := by
        have hN1 : 1 ≤ N := by omega
        have hstep := log_succ_sub_log_le_inv hN1
        have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have hdiv : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN1_r
        linarith
      have h3 : Real.log ((N + 1 : ℕ) : ℝ) / Real.log (N : ℝ) - 1 =
          (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ) := by
        rw [sub_div, div_self (ne_of_gt hlogN_pos)]
      have h4 : (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
          1 / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right h2 hlogN_pos.le
      rw [one_div] at h4
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd_tail : |L_d - ∑ k ∈ Finset.range m, d k| ≤ (Real.log (N : ℝ))⁻¹ := by
    have h := hLd m
    rw [hm2] at h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp_tail :
      |(∑ k ∈ Finset.range m, p k - L_p) + C₀ * (Real.log (N : ℝ))⁻¹| ≤
        C₀ * (Real.log (N : ℝ))⁻¹ := by
    have h := hLp m
    rw [hm2] at h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcomb :
      |E N * (Real.log (N : ℝ))⁻¹ +
        (Real.log (Real.log (N : ℝ)) - Real.log (Real.log x)) +
        (L_d - ∑ k ∈ Finset.range m, d k) +
        ((∑ k ∈ Finset.range m, p k - L_p) + C₀ * (Real.log (N : ℝ))⁻¹)| ≤
      (2 * C₀ + 2) * (Real.log (N : ℝ))⁻¹ := by
    have h1 := abs_le.mp hE_bound
    have h2 := abs_le.mp hll_bound
    have h3 := abs_le.mp hd_tail
    have h4 := abs_le.mp hp_tail
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlogx_le : Real.log x ≤ 2 * Real.log (N : ℝ) := by
    have hx_lt_N1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hN2_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hx_le_sq : x ≤ (N : ℝ) ^ 2 := by nlinarith
    calc Real.log x ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by linarith) hx_le_sq
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hfinal : (2 * C₀ + 2) * (Real.log (N : ℝ))⁻¹ ≤ (4 * C₀ + 4) / Real.log x := by
    rw [le_div_iff₀ hlogx_pos]
    have hmul_le : (Real.log (N : ℝ))⁻¹ * Real.log x ≤ 2 := by
      calc (Real.log (N : ℝ))⁻¹ * Real.log x
          ≤ (Real.log (N : ℝ))⁻¹ * (2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogx_le hinvN_pos.le
        _ = 2 * ((Real.log (N : ℝ))⁻¹ * Real.log (N : ℝ)) := by ring
        _ = 2 := by rw [inv_mul_cancel₀ (ne_of_gt hlogN_pos)]; ring
    nlinarith
  exact le_trans hcomb hfinal

private lemma sum_primesLE_eq_sum_Icc_fiber (K : Type*) [Field K] [NumberField K]
    (f : HeightOneSpectrum (𝓞 K) → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    ∑ P ∈ TauCeti.primesLE K x, f P =
      ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
        ∑ P ∈ (TauCeti.primesLE K (n : ℝ)).filter (fun P => Ideal.absNorm P.asIdeal = n), f P := by
  have hmaps : ∀ P ∈ TauCeti.primesLE K x, Ideal.absNorm P.asIdeal ∈ Finset.Icc 2 ⌊x⌋₊ := by
    intro P hP
    rw [Finset.mem_Icc]
    have hle : (Ideal.absNorm P.asIdeal : ℝ) ≤ x := (mem_primesLE_iff K).mp hP
    have hge : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
    exact ⟨by exact_mod_cast hge, Nat.le_floor hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hn_le_x : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext P
  simp only [Finset.mem_filter, mem_primesLE_iff]
  constructor
  · rintro ⟨_, hEq⟩
    exact ⟨by rw [hEq], hEq⟩
  · rintro ⟨_, hEq⟩
    exact ⟨by rw [hEq]; exact hn_le_x, hEq⟩

private lemma prod_prime_dvd_of_forall_dvd (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K))
    (hS : ∀ P ∈ S, P.asIdeal ∣ I) :
    (∏ P ∈ S, P.asIdeal) ∣ I := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert P S hPnot ih =>
    rw [Finset.prod_insert hPnot]
    have hP_dvd : P.asIdeal ∣ I := hS P (Finset.mem_insert_self P S)
    have hS_dvd : (∏ Q ∈ S, Q.asIdeal) ∣ I :=
      ih fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    obtain ⟨J, hIJ⟩ := hS_dvd
    rw [hIJ] at hP_dvd ⊢
    rw [Ideal.dvd_iff_le] at hP_dvd
    rcases P.isPrime.mul_le.mp hP_dvd with hle_prod | hle_J
    · exfalso
      have hex_gen : ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
          ∏ Q ∈ T, Q.asIdeal ≤ P.asIdeal → ∃ Q ∈ T, Q.asIdeal ≤ P.asIdeal := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro hle
          simp only [Finset.prod_empty, Ideal.one_eq_top] at hle
          exact False.elim (P.isPrime.ne_top (top_le_iff.mp hle))
        | insert Q S' hQnot ihS =>
          intro hle
          rw [Finset.prod_insert hQnot] at hle
          rcases P.isPrime.mul_le.mp hle with hQ | hS'
          · exact ⟨Q, Finset.mem_insert_self Q S', hQ⟩
          · obtain ⟨R, hRS', hR⟩ := ihS hS'
            exact ⟨R, Finset.mem_insert_of_mem hRS', hR⟩
      obtain ⟨Q, hQS, hQP⟩ := hex_gen S hle_prod
      have hQmax : Q.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime Q.ne_bot Q.isPrime
      have heq : Q.asIdeal = P.asIdeal := hQmax.eq_of_le P.isPrime.ne_top hQP
      have hQP_eq : Q = P := HeightOneSpectrum.ext heq
      exact hPnot (hQP_eq ▸ hQS)
    · obtain ⟨J', hJJ'⟩ := Ideal.dvd_iff_le.mpr hle_J
      refine ⟨J', ?_⟩
      rw [hJJ', ← mul_assoc, mul_comm (∏ Q ∈ S, Q.asIdeal) P.asIdeal]

private lemma absNorm_span_nat_int (q : ℕ) :
    Ideal.absNorm (Ideal.span {(q : ℤ)}) = q := by
  set n := Ideal.absNorm (Ideal.span {(q : ℤ)})
  have h : Ideal.span {(n : ℤ)} = Ideal.span {(q : ℤ)} :=
    Int.ideal_span_absNorm_eq_self (Ideal.span {(q : ℤ)})
  have h1 : (q : ℤ) ∣ (n : ℤ) := by
    rw [← Ideal.mem_span_singleton, ← h]
    exact Ideal.mem_span_singleton_self (n : ℤ)
  have h2 : (n : ℤ) ∣ (q : ℤ) := by
    rw [← Ideal.mem_span_singleton, h]
    exact Ideal.mem_span_singleton_self (q : ℤ)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp h2) (Int.natCast_dvd_natCast.mp h1)

private lemma absNorm_eq_under_pow (K : Type*) [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) :
    let q := Ideal.absNorm (Ideal.under ℤ P.asIdeal)
    q.Prime ∧ ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm P.asIdeal = q ^ f := by
  intro q
  haveI : P.asIdeal.IsPrime := P.isPrime
  haveI : NeZero P.asIdeal := ⟨P.ne_bot⟩
  have hq : q.Prime := Nat.absNorm_under_prime P.asIdeal
  refine ⟨hq, ?_⟩
  have hmap_le : (Ideal.under ℤ P.asIdeal).map (algebraMap ℤ (𝓞 K)) ≤ P.asIdeal :=
    Ideal.map_comap_le
  have hdvd : Ideal.absNorm P.asIdeal ∣
      Ideal.absNorm ((Ideal.under ℤ P.asIdeal).map (algebraMap ℤ (𝓞 K))) :=
    Ideal.absNorm_dvd_absNorm_of_le hmap_le
  rw [Ideal.absNorm_algebraMap] at hdvd
  obtain ⟨f, _, hf⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
  have hf1 : 1 ≤ f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    rw [hf0, pow_zero] at hf
    omega
  exact ⟨f, hf1, hf⟩

private lemma card_primesLE_over_ratPrime_le (K : Type*) [Field K] [NumberField K]
    (m q : ℕ) (hq : q.Prime) :
    ((TauCeti.primesLE K (m : ℝ)).filter
      (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q)).card ≤ Module.finrank ℤ (𝓞 K) := by
  set S := (TauCeti.primesLE K (m : ℝ)).filter
    (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q)
  let I : Ideal (𝓞 K) := (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K))
  have hS_dvd : ∀ P ∈ S, P.asIdeal ∣ I := by
    intro P hP
    rw [Finset.mem_filter] at hP
    rw [Ideal.dvd_iff_le]
    have hunder : Ideal.span {(q : ℤ)} = Ideal.under ℤ P.asIdeal := by
      rw [← hP.2]
      exact Int.ideal_span_absNorm_eq_self (Ideal.under ℤ P.asIdeal)
    rw [Ideal.map_le_iff_le_comap, hunder]
  have hprod_dvd : (∏ P ∈ S, P.asIdeal) ∣ I := prod_prime_dvd_of_forall_dvd K S I hS_dvd
  have hnorm_dvd : Ideal.absNorm (∏ P ∈ S, P.asIdeal) ∣ Ideal.absNorm I :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hprod_dvd)
  have hnorm_I : Ideal.absNorm I = q ^ Module.finrank ℤ (𝓞 K) := by
    change Ideal.absNorm ((Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K))) = _
    rw [Ideal.absNorm_algebraMap, absNorm_span_nat_int]
  rw [hnorm_I, map_prod] at hnorm_dvd
  have hprod_le : ∏ P ∈ S, Ideal.absNorm P.asIdeal ≤ q ^ Module.finrank ℤ (𝓞 K) :=
    Nat.le_of_dvd (Nat.pow_pos hq.pos) hnorm_dvd
  have hq_pow_le : q ^ S.card ≤ ∏ P ∈ S, Ideal.absNorm P.asIdeal := by
    calc q ^ S.card = ∏ _P ∈ S, q := by rw [Finset.prod_const]
      _ ≤ ∏ P ∈ S, Ideal.absNorm P.asIdeal := by
          refine Finset.prod_le_prod' fun P hP => ?_
          rw [Finset.mem_filter] at hP
          have hP_pos : 0 < Ideal.absNorm P.asIdeal := by
            have : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
            omega
          have hdvd := Int.absNorm_under_dvd_absNorm P.asIdeal
          rw [hP.2] at hdvd
          exact Nat.le_of_dvd hP_pos hdvd
  exact (Nat.pow_le_pow_iff_right hq.one_lt).mp (le_trans hq_pow_le hprod_le)

private lemma log_absNorm_eq_sum_prime_powers (K : Type*) [Field K] [NumberField K]
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ m : ℕ, m ≤ N → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → Ideal.absNorm I = m →
      Real.log (Ideal.absNorm I : ℝ) =
        ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          (((Finset.Icc 1 N).filter (fun k => P.asIdeal ^ k ∣ I)).card : ℝ) *
            Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm I hI_ne hI_norm
    by_cases htop : I = ⊤
    · rw [htop, ← Ideal.one_eq_top, map_one, Nat.cast_one, Real.log_one]
      symm
      refine Finset.sum_eq_zero fun P _ => ?_
      have hempty : (Finset.Icc 1 N).filter (fun k => P.asIdeal ^ k ∣ (1 : Ideal (𝓞 K))) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro ⟨hk1, _⟩ hdvd
        rw [Ideal.one_eq_top, Ideal.dvd_iff_le] at hdvd
        have hle : P.asIdeal ^ k ≤ P.asIdeal := Ideal.pow_le_self (by omega)
        exact P.isPrime.ne_top (top_le_iff.mp (le_trans hdvd hle))
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    · obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I htop
      have hM_ne : M ≠ ⊥ := fun h => hI_ne (le_bot_iff.mp (h ▸ hIM))
      let P₀ : HeightOneSpectrum (𝓞 K) := ⟨M, hMmax.isPrime, hM_ne⟩
      obtain ⟨J, hIJ⟩ := Ideal.dvd_iff_le.mpr hIM
      have hJ_ne : J ≠ ⊥ := fun h => hI_ne (by rw [hIJ, h, Ideal.mul_bot])
      have hnorm_mul : Ideal.absNorm I = Ideal.absNorm P₀.asIdeal * Ideal.absNorm J := by
        rw [hIJ, map_mul]
      have hP₀_ge2 : 2 ≤ Ideal.absNorm P₀.asIdeal := by exact_mod_cast absNorm_real_ge_two K P₀
      have hJ_pos : 0 < Ideal.absNorm J :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ_ne)
      have hJ_lt : Ideal.absNorm J < m := by nlinarith
      have hP₀_mem : P₀ ∈ TauCeti.primesLE K (N : ℝ) := by
        rw [mem_primesLE_iff]
        have : Ideal.absNorm P₀.asIdeal ≤ N := by nlinarith
        exact_mod_cast this
      have ihJ := ih (Ideal.absNorm J) hJ_lt (by omega) J hJ_ne rfl
      have hdvd_ne : ∀ P : HeightOneSpectrum (𝓞 K), P ≠ P₀ →
          ∀ k : ℕ, ∀ L : Ideal (𝓞 K), P.asIdeal ^ k ∣ P₀.asIdeal * L ↔ P.asIdeal ^ k ∣ L := by
        intro P hne k
        induction k with
        | zero => intro L; simp
        | succ k ihk =>
          intro L
          constructor
          · intro h
            have h1 : P.asIdeal ∣ P₀.asIdeal * L :=
              dvd_trans (dvd_pow_self P.asIdeal (Nat.succ_ne_zero k)) h
            rw [Ideal.dvd_iff_le] at h1
            rcases P.isPrime.mul_le.mp h1 with hle | hle
            · exfalso
              have hP₀_eq : P₀.asIdeal = P.asIdeal := hMmax.eq_of_le P.isPrime.ne_top hle
              exact hne (HeightOneSpectrum.ext hP₀_eq.symm)
            · obtain ⟨L', hLL'⟩ := Ideal.dvd_iff_le.mpr hle
              rw [hLL', pow_succ', mul_left_comm P₀.asIdeal P.asIdeal L'] at h
              have h' : P.asIdeal ^ k ∣ P₀.asIdeal * L' :=
                (mul_dvd_mul_iff_left (show P.asIdeal ≠ 0 from P.ne_bot)).mp h
              have hkL' : P.asIdeal ^ k ∣ L' := (ihk L').mp h'
              rw [hLL', pow_succ']
              exact mul_dvd_mul_left P.asIdeal hkL'
          · intro h
            exact dvd_mul_of_dvd_right h P₀.asIdeal
      have hcard_P₀ :
          ((Finset.Icc 1 N).filter (fun k => P₀.asIdeal ^ k ∣ I)).card =
            ((Finset.Icc 1 N).filter (fun k => P₀.asIdeal ^ k ∣ J)).card + 1 := by
        set S₁ := (Finset.Icc 1 N).filter (fun k => P₀.asIdeal ^ k ∣ I)
        set S₂ := (Finset.Icc 1 N).filter (fun k => P₀.asIdeal ^ k ∣ J)
        have hS₁ : S₁ = insert 1 (S₂.image (· + 1)) := by
          ext k
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · rintro ⟨⟨hk1, hkN⟩, hdvd⟩
            by_cases h1 : k = 1
            · left; exact h1
            · right
              refine ⟨k - 1, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
              have hk_eq : k = (k - 1) + 1 := by omega
              rw [hk_eq, pow_succ', hIJ] at hdvd
              exact (mul_dvd_mul_iff_left (show P₀.asIdeal ≠ 0 from P₀.ne_bot)).mp hdvd
          · rintro (rfl | ⟨j, ⟨⟨hj1, hjN⟩, hj_dvd⟩, rfl⟩)
            · exact ⟨⟨le_rfl, hN⟩, by rw [pow_one, hIJ]; exact dvd_mul_right _ _⟩
            · have hdvd_I : P₀.asIdeal ^ (j + 1) ∣ I := by
                rw [pow_succ', hIJ]
                exact mul_dvd_mul_left P₀.asIdeal hj_dvd
              have hnorm_le : Ideal.absNorm P₀.asIdeal ^ (j + 1) ≤ N := by
                have hd : Ideal.absNorm (P₀.asIdeal ^ (j + 1)) ∣ Ideal.absNorm I :=
                  Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd_I)
                rw [map_pow] at hd
                have hI_pos : 0 < Ideal.absNorm I := by nlinarith
                exact le_trans (Nat.le_of_dvd hI_pos hd) (by omega)
              have hj1_le_N : j + 1 ≤ N := by
                have h1 : j + 1 < 2 ^ (j + 1) := lt_two_pow (j + 1)
                have h2 : 2 ^ (j + 1) ≤ Ideal.absNorm P₀.asIdeal ^ (j + 1) :=
                  Nat.pow_le_pow_left hP₀_ge2 (j + 1)
                omega
              exact ⟨⟨by omega, hj1_le_N⟩, hdvd_I⟩
        have h1_notmem : 1 ∉ S₂.image (· + 1) := by
          simp only [S₂, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
          rintro ⟨j, ⟨⟨hj1, _⟩, _⟩, hj_eq⟩
          omega
        rw [hS₁, Finset.card_insert_of_notMem h1_notmem,
            Finset.card_image_of_injective _ (fun a b h => by omega)]
      have hlog_I :
          Real.log (Ideal.absNorm I : ℝ) =
            Real.log (Ideal.absNorm P₀.asIdeal : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
        rw [hnorm_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      rw [hlog_I, ihJ, ← Finset.add_sum_erase _ _ hP₀_mem, ← Finset.add_sum_erase _ _ hP₀_mem]
      have herase :
          ∑ P ∈ (TauCeti.primesLE K (N : ℝ)).erase P₀,
              (((Finset.Icc 1 N).filter (fun k => P.asIdeal ^ k ∣ I)).card : ℝ) *
                Real.log (Ideal.absNorm P.asIdeal : ℝ) =
          ∑ P ∈ (TauCeti.primesLE K (N : ℝ)).erase P₀,
              (((Finset.Icc 1 N).filter (fun k => P.asIdeal ^ k ∣ J)).card : ℝ) *
                Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
        refine Finset.sum_congr rfl fun P hP => ?_
        have hne : P ≠ P₀ := (Finset.mem_erase.mp hP).1
        have hset : (Finset.Icc 1 N).filter (fun k => P.asIdeal ^ k ∣ I) =
            (Finset.Icc 1 N).filter (fun k => P.asIdeal ^ k ∣ J) := by
          ext k
          simp only [Finset.mem_filter, hIJ]
          exact and_congr_right fun _ => hdvd_ne P hne k J
        rw [hset]
      rw [herase, hcard_P₀]
      push_cast
      ring

private def idealNormCount (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  (((TauCeti.idealsLE K (n : ℝ)).filter
      (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = n)).card : ℝ)

private def primeLogWeight₁ (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ P ∈ (TauCeti.primesLE K (n : ℝ)).filter (fun P => Ideal.absNorm P.asIdeal = n),
    Real.log (n : ℝ)

private def primeLogWeight₂ (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ P ∈ TauCeti.primesLE K (n : ℝ),
    ∑ k ∈ (Finset.Icc 2 n).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n),
      Real.log (Ideal.absNorm P.asIdeal : ℝ)

private lemma sum_idealNormCount_eq_card (K : Type*) [Field K] [NumberField K] (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, idealNormCount K k = ((TauCeti.idealsLE K (m : ℝ)).card : ℝ) := by
  have hmaps : ∀ I ∈ TauCeti.idealsLE K (m : ℝ),
      Ideal.absNorm (I : Ideal (𝓞 K)) ∈ Finset.Icc 1 m := by
    intro I hI
    rw [Finset.mem_Icc]
    have hle : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (m : ℝ) := (mem_idealsLE_iff K).mp hI
    have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.2
    have hpos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
    exact ⟨hpos, by exact_mod_cast hle⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (f := fun _ : (Ideal (𝓞 K))⁰ => (1 : ℝ)) hmaps
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  unfold idealNormCount
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hset :
      (TauCeti.idealsLE K (k : ℝ)).filter
        (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = k) =
      (TauCeti.idealsLE K (m : ℝ)).filter
        (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = k) := by
    ext I
    simp only [Finset.mem_filter, mem_idealsLE_iff]
    constructor
    · rintro ⟨_, hEq⟩
      exact ⟨by rw [hEq]; exact_mod_cast hk.2, hEq⟩
    · rintro ⟨_, hEq⟩
      exact ⟨by rw [hEq], hEq⟩
  rw [hset]

private lemma sum_w1_add_w2_mul (K : Type*) [Field K] [NumberField K]
    (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (primeLogWeight₁ K n + primeLogWeight₂ K n) * g n =
      ∑ P ∈ TauCeti.primesLE K (N : ℝ),
        ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ N),
          Real.log (Ideal.absNorm P.asIdeal : ℝ) * g (Ideal.absNorm P.asIdeal ^ k) := by
  have hweight : ∀ n ∈ Finset.Icc 1 N,
      primeLogWeight₁ K n + primeLogWeight₂ K n =
        ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n),
            Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 : primeLogWeight₁ K n =
        ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n ∧ k = 1),
            Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
      unfold primeLogWeight₁
      have hfilt : (TauCeti.primesLE K (n : ℝ)).filter (fun P => Ideal.absNorm P.asIdeal = n) =
          (TauCeti.primesLE K (N : ℝ)).filter (fun P => Ideal.absNorm P.asIdeal = n) := by
        ext P
        simp only [Finset.mem_filter, mem_primesLE_iff]
        constructor
        · rintro ⟨_, hEq⟩; exact ⟨by rw [hEq]; exact_mod_cast hn.2, hEq⟩
        · rintro ⟨_, hEq⟩; exact ⟨by rw [hEq], hEq⟩
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ => ?_
      by_cases hEq : Ideal.absNorm P.asIdeal = n
      · rw [if_pos hEq]
        have hsing : (Finset.Icc 1 N).filter
            (fun k => Ideal.absNorm P.asIdeal ^ k = n ∧ k = 1) = {1} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
          constructor
          · rintro ⟨_, _, rfl⟩; rfl
          · rintro rfl; exact ⟨⟨le_rfl, by omega⟩, by rw [pow_one, hEq], rfl⟩
        rw [hsing, Finset.sum_singleton, hEq]
      · rw [if_neg hEq]
        have hempty : (Finset.Icc 1 N).filter
            (fun k => Ideal.absNorm P.asIdeal ^ k = n ∧ k = 1) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨_, hpow, rfl⟩
          rw [pow_one] at hpow
          exact hEq hpow
        rw [hempty, Finset.sum_empty]
    have h2 : primeLogWeight₂ K n =
        ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n ∧ k ≠ 1),
            Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
      unfold primeLogWeight₂
      have hsub : TauCeti.primesLE K (n : ℝ) ⊆ TauCeti.primesLE K (N : ℝ) := by
        intro P hP
        rw [mem_primesLE_iff] at hP ⊢
        exact le_trans hP (by exact_mod_cast hn.2)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun P hP => ?_
        have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk2, hkn⟩, hpow⟩
          exact ⟨⟨by omega, by omega⟩, hpow, by omega⟩
        · rintro ⟨⟨hk1, _⟩, hpow, hk_ne1⟩
          have hk_le_n : k ≤ n := by
            have h1 := lt_two_pow k
            have h2 := Nat.pow_le_pow_left hP2 k
            omega
          exact ⟨⟨by omega, hk_le_n⟩, hpow⟩
      · intro P _ hPnot
        rw [mem_primesLE_iff] at hPnot
        push_neg at hPnot
        have hempty : (Finset.Icc 1 N).filter
            (fun k => Ideal.absNorm P.asIdeal ^ k = n ∧ k ≠ 1) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hk1, _⟩, hpow, _⟩
          have hP_le : Ideal.absNorm P.asIdeal ≤ Ideal.absNorm P.asIdeal ^ k :=
            Nat.le_self_pow (by omega) _
          have hP_le_n : (Ideal.absNorm P.asIdeal : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hpow ▸ hP_le)
          linarith
        rw [hempty, Finset.sum_empty]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hsplit_k := Finset.sum_filter_add_sum_filter_not
      ((Finset.Icc 1 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n)) (fun k => k = 1)
      (fun _ => Real.log (Ideal.absNorm P.asIdeal : ℝ))
    simp only [Finset.filter_filter] at hsplit_k
    exact hsplit_k
  have hlhs :
      ∑ n ∈ Finset.Icc 1 N, (primeLogWeight₁ K n + primeLogWeight₂ K n) * g n =
        ∑ n ∈ Finset.Icc 1 N, ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          ∑ k ∈ (Finset.Icc 1 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n),
            Real.log (Ideal.absNorm P.asIdeal : ℝ) * g n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hweight n hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_mul]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
  have hmaps : ∀ k ∈ (Finset.Icc 1 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ N),
      Ideal.absNorm P.asIdeal ^ k ∈ Finset.Icc 1 N := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_pow k _ (by omega), hk.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  refine Finset.sum_congr ?_ fun k hk => ?_
  · ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, hEq⟩
      exact ⟨⟨⟨hk1, hkN⟩, by omega⟩, hEq⟩
    · rintro ⟨⟨⟨hk1, hkN⟩, _⟩, hEq⟩
      exact ⟨⟨hk1, hkN⟩, hEq⟩
  · rw [Finset.mem_filter] at hk
    rw [hk.2]

private lemma sum_w2_div_le (K : Type*) [Field K] [NumberField K] (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, primeLogWeight₂ K n / (n : ℝ) ≤
      2 * ∑ n ∈ Finset.Icc 1 N, primeLogWeight₁ K n / (n : ℝ) ^ 2 := by
  have hlhs :
      ∑ n ∈ Finset.Icc 1 N, primeLogWeight₂ K n / (n : ℝ) =
        ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          Real.log (Ideal.absNorm P.asIdeal : ℝ) *
            ∑ k ∈ (Finset.Icc 2 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ N),
              ((Ideal.absNorm P.asIdeal : ℝ) ^ k)⁻¹ := by
    have hstep1 :
        ∑ n ∈ Finset.Icc 1 N, primeLogWeight₂ K n / (n : ℝ) =
          ∑ n ∈ Finset.Icc 1 N, ∑ P ∈ TauCeti.primesLE K (N : ℝ),
            ∑ k ∈ (Finset.Icc 2 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n),
              Real.log (Ideal.absNorm P.asIdeal : ℝ) * (n : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      unfold primeLogWeight₂
      have hsub : TauCeti.primesLE K (n : ℝ) ⊆ TauCeti.primesLE K (N : ℝ) := by
        intro P hP
        rw [mem_primesLE_iff] at hP ⊢
        exact le_trans hP (by exact_mod_cast hn.2)
      rw [Finset.sum_div, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun P _ => ?_
        have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
        rw [Finset.sum_div]
        refine Finset.sum_congr ?_ fun _ _ => div_eq_mul_inv _ _
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hk2, hkn⟩, hpow⟩; exact ⟨⟨hk2, by omega⟩, hpow⟩
        · rintro ⟨⟨hk2, _⟩, hpow⟩
          have hk_le_n : k ≤ n := by
            have h1 := lt_two_pow k
            have h2 := Nat.pow_le_pow_left hP2 k
            omega
          exact ⟨⟨hk2, hk_le_n⟩, hpow⟩
      · intro P _ hPnot
        rw [mem_primesLE_iff] at hPnot
        push_neg at hPnot
        have hempty : (Finset.Icc 2 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k = n) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hk2, _⟩, hpow⟩
          have hP_le : Ideal.absNorm P.asIdeal ≤ Ideal.absNorm P.asIdeal ^ k :=
            Nat.le_self_pow (by omega) _
          have hP_le_n : (Ideal.absNorm P.asIdeal : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hpow ▸ hP_le)
          linarith
        rw [hempty, Finset.sum_empty]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
    have hmaps : ∀ k ∈ (Finset.Icc 2 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ N),
        Ideal.absNorm P.asIdeal ^ k ∈ Finset.Icc 1 N := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      exact ⟨Nat.one_le_pow k _ (by omega), hk.2⟩
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    refine Finset.sum_congr ?_ fun k hk => ?_
    · ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk2, hkN⟩, hEq⟩; exact ⟨⟨⟨hk2, hkN⟩, by omega⟩, hEq⟩
      · rintro ⟨⟨⟨hk2, hkN⟩, _⟩, hEq⟩; exact ⟨⟨hk2, hkN⟩, hEq⟩
    · rw [Finset.mem_filter] at hk
      rw [← hk.2, Nat.cast_pow]
  have hrhs :
      ∑ n ∈ Finset.Icc 1 N, primeLogWeight₁ K n / (n : ℝ) ^ 2 =
        ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ 2 := by
    have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hfib := sum_primesLE_eq_sum_Icc_fiber K
      (fun P => Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ 2) hN_r
    rw [Nat.floor_natCast] at hfib
    rw [hfib]
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hw1_one : primeLogWeight₁ K 1 = 0 := by
      unfold primeLogWeight₁
      rw [Nat.cast_one, primesLE_eq_empty_of_lt_two K (by norm_num), Finset.filter_empty,
          Finset.sum_empty]
    rw [hw1_one, zero_div, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold primeLogWeight₁
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.mem_filter] at hP
    rw [hP.2]
  rw [hlhs, hrhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun P _ => ?_
  have hP2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
  have hlog_nn : 0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) := Real.log_nonneg (by linarith)
  have hsum_le :
      ∑ k ∈ (Finset.Icc 2 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ N),
          ((Ideal.absNorm P.asIdeal : ℝ) ^ k)⁻¹ ≤
        2 / (Ideal.absNorm P.asIdeal : ℝ) ^ 2 := by
    calc ∑ k ∈ (Finset.Icc 2 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ N),
            ((Ideal.absNorm P.asIdeal : ℝ) ^ k)⁻¹
        ≤ ∑ k ∈ Finset.Icc 2 N, ((Ideal.absNorm P.asIdeal : ℝ) ^ k)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 2 / (Ideal.absNorm P.asIdeal : ℝ) ^ 2 := sum_inv_pow_Icc_two_le hP2 N
  calc Real.log (Ideal.absNorm P.asIdeal : ℝ) *
          ∑ k ∈ (Finset.Icc 2 N).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ N),
            ((Ideal.absNorm P.asIdeal : ℝ) ^ k)⁻¹
      ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) * (2 / (Ideal.absNorm P.asIdeal : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hlog_nn
    _ = 2 * (Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) ^ 2) := by ring

/-- Mertens' first theorem for any number field `K`:
`∑_{N(P) ≤ x} log N(P) / N(P) = log x + O_K(1)` uniformly for `x ≥ 2`. -/
theorem mertens_first_numberField (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ P ∈ TauCeti.primesLE K x,
          Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) -
        Real.log x| ≤ C := by
  obtain ⟨B, hB, hB_bound⟩ := exists_card_idealsLE_sub_bound K
  have hρ : 0 < NumberField.dedekindZeta_residue K := NumberField.dedekindZeta_residue_pos K
  have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd_pos
  have hα0 : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hα1 : (Module.finrank ℚ K : ℝ)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_one (by linarith)]; exact hd1
  set C₁ : ℝ := (Module.finrank ℤ (𝓞 K) : ℝ) * (2 * Real.log 2 + 2)
  have hC₁ : 0 ≤ C₁ := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hw₁ : ∀ n, 0 ≤ primeLogWeight₁ K n := by
    intro n
    unfold primeLogWeight₁
    refine Finset.sum_nonneg fun P hP => ?_
    rw [Finset.mem_filter] at hP
    have hP2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
    rw [← hP.2]
    exact Real.log_nonneg (by linarith)
  have hw₂ : ∀ n, 0 ≤ primeLogWeight₂ K n := by
    intro n
    unfold primeLogWeight₂
    refine Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun _ _ => ?_
    have hP2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
    exact Real.log_nonneg (by linarith)
  have hS : ∀ n : ℕ, 1 ≤ n →
      |(∑ k ∈ Finset.Icc 1 n, idealNormCount K k) -
          NumberField.dedekindZeta_residue K * (n : ℝ)| ≤
        B * (n : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
    intro n hn
    rw [sum_idealNormCount_eq_card]
    exact hB_bound n hn
  have hpsi : ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 1 m, (primeLogWeight₁ K n + primeLogWeight₂ K n) ≤ C₁ * (m : ℝ) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h0, Finset.sum_empty]
      simp
    · have hm1 : 1 ≤ m := by omega
      have hrewrite := sum_w1_add_w2_mul K (fun _ => (1 : ℝ)) m
      simp only [mul_one] at hrewrite
      rw [hrewrite]
      have hmaps : ∀ P ∈ TauCeti.primesLE K (m : ℝ),
          Ideal.absNorm (Ideal.under ℤ P.asIdeal) ∈ (Finset.Icc 1 m).filter Nat.Prime := by
        intro P hP
        rw [Finset.mem_filter, Finset.mem_Icc]
        obtain ⟨hq, f, hf1, hP_eq⟩ := absNorm_eq_under_pow K P
        have hP_le : Ideal.absNorm P.asIdeal ≤ m := by
          exact_mod_cast (mem_primesLE_iff K).mp hP
        have hq_le : Ideal.absNorm (Ideal.under ℤ P.asIdeal) ≤ Ideal.absNorm P.asIdeal := by
          rw [hP_eq]
          exact Nat.le_self_pow (by omega) _
        exact ⟨⟨hq.pos, le_trans hq_le hP_le⟩, hq⟩
      have hsum_card :
          ∑ P ∈ TauCeti.primesLE K (m : ℝ),
              ∑ _k ∈ (Finset.Icc 1 m).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ m),
                Real.log (Ideal.absNorm P.asIdeal : ℝ) =
          ∑ P ∈ TauCeti.primesLE K (m : ℝ),
              (((Finset.Icc 1 m).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ m)).card : ℝ) *
                Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
        refine Finset.sum_congr rfl fun P _ => by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_card, ← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber_le :
          ∑ q ∈ (Finset.Icc 1 m).filter Nat.Prime,
              ∑ P ∈ (TauCeti.primesLE K (m : ℝ)).filter
                  (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q),
                (((Finset.Icc 1 m).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ m)).card : ℝ) *
                  Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤
          ∑ q ∈ (Finset.Icc 1 m).filter Nat.Prime,
              (Module.finrank ℤ (𝓞 K) : ℝ) * ((primePowCount q m : ℝ) * Real.log (q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq_mem => ?_
        have hq : q.Prime := (Finset.mem_filter.mp hq_mem).2
        have hterm_le : ∀ P ∈ (TauCeti.primesLE K (m : ℝ)).filter
            (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q),
            (((Finset.Icc 1 m).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ m)).card : ℝ) *
              Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤
            (primePowCount q m : ℝ) * Real.log (q : ℝ) := by
          intro P hP
          rw [Finset.mem_filter] at hP
          obtain ⟨_, f, hf1, hP_eq⟩ := absNorm_eq_under_pow K P
          rw [hP.2] at hP_eq
          have hmul_le := mul_card_filter_pow_le hq.two_le hf1 hm1
          have hlog_nn : 0 ≤ Real.log (q : ℝ) :=
            Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) hq.two_le)
          have hmul_r :
              (f : ℝ) * (((Finset.Icc 1 m).filter (fun k => (q ^ f) ^ k ≤ m)).card : ℝ) ≤
                (primePowCount q m : ℝ) := by exact_mod_cast hmul_le
          rw [hP_eq, Nat.cast_pow, Real.log_pow]
          nlinarith
        have hcard_le :
            (((TauCeti.primesLE K (m : ℝ)).filter
                (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q)).card : ℝ) ≤
              (Module.finrank ℤ (𝓞 K) : ℝ) := by
          exact_mod_cast card_primesLE_over_ratPrime_le K m q hq
        have hq_nn : 0 ≤ (primePowCount q m : ℝ) * Real.log (q : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _)
            (Real.log_nonneg (by exact_mod_cast le_trans (by norm_num) hq.two_le))
        calc ∑ P ∈ (TauCeti.primesLE K (m : ℝ)).filter
                (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q),
              (((Finset.Icc 1 m).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ m)).card : ℝ) *
                Real.log (Ideal.absNorm P.asIdeal : ℝ)
            ≤ ∑ _P ∈ (TauCeti.primesLE K (m : ℝ)).filter
                (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q),
              (primePowCount q m : ℝ) * Real.log (q : ℝ) := Finset.sum_le_sum hterm_le
          _ = (((TauCeti.primesLE K (m : ℝ)).filter
                (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q)).card : ℝ) *
                ((primePowCount q m : ℝ) * Real.log (q : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ((primePowCount q m : ℝ) * Real.log (q : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le hq_nn
      calc ∑ q ∈ (Finset.Icc 1 m).filter Nat.Prime,
              ∑ P ∈ (TauCeti.primesLE K (m : ℝ)).filter
                  (fun P => Ideal.absNorm (Ideal.under ℤ P.asIdeal) = q),
                (((Finset.Icc 1 m).filter (fun k => Ideal.absNorm P.asIdeal ^ k ≤ m)).card : ℝ) *
                  Real.log (Ideal.absNorm P.asIdeal : ℝ)
          ≤ ∑ q ∈ (Finset.Icc 1 m).filter Nat.Prime,
              (Module.finrank ℤ (𝓞 K) : ℝ) * ((primePowCount q m : ℝ) * Real.log (q : ℝ)) := hfiber_le
        _ = (Module.finrank ℤ (𝓞 K) : ℝ) * chebyshevPsiNat m := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * ((2 * Real.log 2 + 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (chebyshev_psi_nat_le m) (Nat.cast_nonneg _)
        _ = C₁ * (m : ℝ) := by ring
  have hcheb : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, idealNormCount K n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, (primeLogWeight₁ K n + primeLogWeight₂ K n) *
          (∑ k ∈ Finset.Icc 1 (N / n), idealNormCount K k) := by
    intro N hN
    have hlhs :
        ∑ n ∈ Finset.Icc 1 N, idealNormCount K n * Real.log (n : ℝ) =
          ∑ I ∈ TauCeti.idealsLE K (N : ℝ), Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by
      have hmaps : ∀ I ∈ TauCeti.idealsLE K (N : ℝ),
          Ideal.absNorm (I : Ideal (𝓞 K)) ∈ Finset.Icc 1 N := by
        intro I hI
        rw [Finset.mem_Icc]
        have hle : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ (N : ℝ) := (mem_idealsLE_iff K).mp hI
        have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.2
        have hpos : 0 < Ideal.absNorm (I : Ideal (𝓞 K)) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hne)
        exact ⟨hpos, by exact_mod_cast hle⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      unfold idealNormCount
      have hfilt : (TauCeti.idealsLE K (n : ℝ)).filter
            (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = n) =
          (TauCeti.idealsLE K (N : ℝ)).filter
            (fun I : (Ideal (𝓞 K))⁰ => Ideal.absNorm (I : Ideal (𝓞 K)) = n) := by
        ext I
        simp only [Finset.mem_filter, mem_idealsLE_iff]
        constructor
        · rintro ⟨_, hEq⟩; exact ⟨by rw [hEq]; exact_mod_cast hn.2, hEq⟩
        · rintro ⟨_, hEq⟩; exact ⟨by rw [hEq], hEq⟩
      rw [hfilt, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [(Finset.mem_filter.mp hI).2]
    rw [hlhs, sum_w1_add_w2_mul]
    have hexpand :
        ∑ I ∈ TauCeti.idealsLE K (N : ℝ), Real.log (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) =
          ∑ I ∈ TauCeti.idealsLE K (N : ℝ), ∑ P ∈ TauCeti.primesLE K (N : ℝ),
            ∑ k ∈ Finset.Icc 1 N,
              if P.asIdeal ^ k ∣ (I : Ideal (𝓞 K)) then Real.log (Ideal.absNorm P.asIdeal : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun I hI => ?_
      have hI_le : Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N := by exact_mod_cast (mem_idealsLE_iff K).mp hI
      have hI_ne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.2
      rw [log_absNorm_eq_sum_prime_powers K (by omega) (Ideal.absNorm (I : Ideal (𝓞 K))) hI_le
        (I : Ideal (𝓞 K)) hI_ne rfl]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_comm]
    have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
    have hcard_eval : ∀ k ∈ Finset.Icc 1 N,
        ∑ I ∈ TauCeti.idealsLE K (N : ℝ),
            (if P.asIdeal ^ k ∣ (I : Ideal (𝓞 K)) then Real.log (Ideal.absNorm P.asIdeal : ℝ) else 0) =
          if Ideal.absNorm P.asIdeal ^ k ≤ N then
            Real.log (Ideal.absNorm P.asIdeal : ℝ) *
              (∑ r ∈ Finset.Icc 1 (N / Ideal.absNorm P.asIdeal ^ k), idealNormCount K r)
          else 0 := by
      intro k hk
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      let A : (Ideal (𝓞 K))⁰ :=
        ⟨P.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (show P.asIdeal ≠ 0 from P.ne_bot))⟩
      have hfilt_eq :
          (TauCeti.idealsLE K (N : ℝ)).filter
              (fun I : (Ideal (𝓞 K))⁰ => P.asIdeal ^ k ∣ (I : Ideal (𝓞 K))) =
            (TauCeti.idealsLE K ((N : ℝ) / (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ))).image
              (fun J => A * J) := by
        change (TauCeti.idealsLE K (N : ℝ)).filter
            (fun I : (Ideal (𝓞 K))⁰ => (A : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K))) = _
        rw [TauCeti.idealsLE_filter_dvd]
      have hinj : Function.Injective (fun J : (Ideal (𝓞 K))⁰ => A * J) := by
        intro J₁ J₂ h
        have hval : (A : Ideal (𝓞 K)) * (J₁ : Ideal (𝓞 K)) =
            (A : Ideal (𝓞 K)) * (J₂ : Ideal (𝓞 K)) := congrArg Subtype.val h
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero k (show P.asIdeal ≠ 0 from P.ne_bot)) hval)
      have hnormA : Ideal.absNorm (A : Ideal (𝓞 K)) = Ideal.absNorm P.asIdeal ^ k := map_pow _ _ _
      rw [hfilt_eq, Finset.card_image_of_injective _ hinj, hnormA]
      by_cases hle : Ideal.absNorm P.asIdeal ^ k ≤ N
      · rw [if_pos hle, sum_idealNormCount_eq_card]
        have heq_set :
            TauCeti.idealsLE K ((N : ℝ) / ((Ideal.absNorm P.asIdeal ^ k : ℕ) : ℝ)) =
              TauCeti.idealsLE K ((N / Ideal.absNorm P.asIdeal ^ k : ℕ) : ℝ) := by
          have hd_pos : 0 < Ideal.absNorm P.asIdeal ^ k := Nat.pow_pos (by omega)
          have hd_pos_r : (0 : ℝ) < ((Ideal.absNorm P.asIdeal ^ k : ℕ) : ℝ) :=
            Nat.cast_pos.mpr hd_pos
          ext J
          simp only [mem_idealsLE_iff]
          rw [le_div_iff₀ hd_pos_r]
          constructor
          · intro h
            have hnat : Ideal.absNorm (J : Ideal (𝓞 K)) * Ideal.absNorm P.asIdeal ^ k ≤ N := by
              exact_mod_cast h
            exact_mod_cast (Nat.le_div_iff_mul_le hd_pos).mpr hnat
          · intro h
            have hnat : Ideal.absNorm (J : Ideal (𝓞 K)) ≤ N / Ideal.absNorm P.asIdeal ^ k := by
              exact_mod_cast h
            have hmul := (Nat.le_div_iff_mul_le hd_pos).mp hnat
            exact_mod_cast hmul
        rw [heq_set, mul_comm]
      · rw [if_neg hle]
        have hempty : TauCeti.idealsLE K ((N : ℝ) / ((Ideal.absNorm P.asIdeal ^ k : ℕ) : ℝ)) = ∅ := by
          have hd_pos : 0 < Ideal.absNorm P.asIdeal ^ k := Nat.pow_pos (by omega)
          have hd_pos_r : (0 : ℝ) < ((Ideal.absNorm P.asIdeal ^ k : ℕ) : ℝ) :=
            Nat.cast_pos.mpr hd_pos
          ext J
          simp only [mem_idealsLE_iff, Finset.notMem_empty, iff_false]
          intro h
          rw [le_div_iff₀ hd_pos_r] at h
          have hnat : Ideal.absNorm (J : Ideal (𝓞 K)) * Ideal.absNorm P.asIdeal ^ k ≤ N := by
            exact_mod_cast h
          have hJ_pos : 1 ≤ Ideal.absNorm (J : Ideal (𝓞 K)) :=
            Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (nonZeroDivisors.ne_zero J.2))
          have hge : Ideal.absNorm P.asIdeal ^ k ≤
              Ideal.absNorm (J : Ideal (𝓞 K)) * Ideal.absNorm P.asIdeal ^ k :=
            Nat.le_mul_of_pos_left _ hJ_pos
          omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hcard_eval, Finset.sum_filter]
  obtain ⟨C, hC⟩ := mertens_first_from_chebyshev_nat hρ hB hα0 hα1 hC₁ hw₁ hw₂ hS hpsi hcheb
    (sum_w2_div_le K)
  refine ⟨C, fun x hx => ?_⟩
  have hsum :
      ∑ P ∈ TauCeti.primesLE K x,
          Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, primeLogWeight₁ K n / (n : ℝ) := by
    rw [sum_primesLE_eq_sum_Icc_fiber K
      (fun P => Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)) hx]
    have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have hIcc : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Icc 2 ⌊x⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hw1_one : primeLogWeight₁ K 1 = 0 := by
      unfold primeLogWeight₁
      rw [Nat.cast_one, primesLE_eq_empty_of_lt_two K (by norm_num), Finset.filter_empty,
          Finset.sum_empty]
    rw [hw1_one, zero_div, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold primeLogWeight₁
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [(Finset.mem_filter.mp hP).2]
  rw [hsum]
  exact hC x hx

/-- Step-3 Chebyshev corollary for any number field `K`:
`∑_{N(P) ≤ x} log N(P) / (N(P) - 1) ≤ C * (log x + 1)` for all `x ≥ 1`. -/
theorem sum_log_absNorm_div_pred_le (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      ∑ P ∈ TauCeti.primesLE K x,
          Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
        C * (Real.log x + 1) := by
  obtain ⟨C₀, hC₀⟩ := mertens_first_numberField K
  have hCpos : (0 : ℝ) < 2 * (|C₀| + 1) := by linarith [abs_nonneg C₀]
  refine ⟨2 * (|C₀| + 1), hCpos, fun x hx => ?_⟩
  by_cases hx2 : x < 2
  · rw [primesLE_eq_empty_of_lt_two K hx2, Finset.sum_empty]
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    nlinarith
  · push_neg at hx2
    have hstep :
        ∑ P ∈ TauCeti.primesLE K x,
            Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
          2 * ∑ P ∈ TauCeti.primesLE K x,
            Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun P _ => ?_
      have hN : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
      have hlog : 0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
        Real.log_nonneg (by linarith)
      have hN1 : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) - 1 := by linarith
      have hN0 : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by linarith
      rw [div_le_iff₀ hN1]
      have hdiff :
          2 * (Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)) *
              ((Ideal.absNorm P.asIdeal : ℝ) - 1) - Real.log (Ideal.absNorm P.asIdeal : ℝ) =
            Real.log (Ideal.absNorm P.asIdeal : ℝ) * ((Ideal.absNorm P.asIdeal : ℝ) - 2) /
              (Ideal.absNorm P.asIdeal : ℝ) := by
        field_simp [ne_of_gt hN0]
        ring
      have hnonneg :
          0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) * ((Ideal.absNorm P.asIdeal : ℝ) - 2) /
            (Ideal.absNorm P.asIdeal : ℝ) :=
        div_nonneg (mul_nonneg hlog (by linarith)) hN0.le
      linarith
    have hm := (abs_le.mp (hC₀ x hx2)).2
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
    have habs : 0 ≤ |C₀| := abs_nonneg C₀
    have hle : C₀ ≤ |C₀| := le_abs_self C₀
    nlinarith

/-- Mertens' second theorem for any number field `K`:
`∑_{N(P) ≤ x} 1 / N(P) = log (log x) + M_K + O_K(1 / log x)` uniformly for `x ≥ 2`. -/
theorem mertens_second_numberField (K : Type*) [Field K] [NumberField K] :
    ∃ M C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |∑ P ∈ TauCeti.primesLE K x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ -
        Real.log (Real.log x) - M| ≤ C / Real.log x := by
  obtain ⟨C₁, hC₁⟩ := mertens_first_numberField K
  let a : ℕ → ℝ := fun n =>
    ∑ P ∈ (TauCeti.primesLE K (n : ℝ)).filter (fun P => Ideal.absNorm P.asIdeal = n),
      Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)
  have hfirst : ∀ N : ℕ, 2 ≤ N → |(∑ n ∈ Finset.Icc 2 N, a n) - Real.log (N : ℝ)| ≤ |C₁| := by
    intro N hN
    have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsum : ∑ n ∈ Finset.Icc 2 N, a n =
        ∑ P ∈ TauCeti.primesLE K (N : ℝ),
          Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ) := by
      have h := sum_primesLE_eq_sum_Icc_fiber K
        (fun P => Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)) hN_r
      rw [Nat.floor_natCast] at h
      exact h.symm
    rw [hsum]
    exact le_trans (hC₁ (N : ℝ) hN_r) (le_abs_self C₁)
  obtain ⟨M, C, hMC⟩ := mertens_second_from_first_nat (abs_nonneg C₁) hfirst
  refine ⟨M, C, fun x hx => ?_⟩
  have hsum :
      ∑ P ∈ TauCeti.primesLE K x, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
        ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, a n / Real.log (n : ℝ) := by
    rw [sum_primesLE_eq_sum_Icc_fiber K (fun P => (Ideal.absNorm P.asIdeal : ℝ)⁻¹) hx]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn_pos : 0 < Real.log (n : ℝ) := by
      apply Real.log_pos
      have : (1 : ℕ) < n := by omega
      exact_mod_cast this
    show ∑ P ∈ (TauCeti.primesLE K (n : ℝ)).filter (fun P => Ideal.absNorm P.asIdeal = n),
          (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
      (∑ P ∈ (TauCeti.primesLE K (n : ℝ)).filter (fun P => Ideal.absNorm P.asIdeal = n),
          Real.log (Ideal.absNorm P.asIdeal : ℝ) / (Ideal.absNorm P.asIdeal : ℝ)) / Real.log (n : ℝ)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.mem_filter] at hP
    rw [hP.2]
    rw [div_div, mul_comm (n : ℝ) (Real.log (n : ℝ)), ← div_div,
        div_self (ne_of_gt hn_pos), one_div]
  rw [hsum]
  exact hMC x hx

/-- Split primes of `F` in an extension `K/F` of degree 2: primes `p` of `𝓞 F` that have
exactly 2 distinct primes of `𝓞 K` lying over them (each of relative inertia degree 1,
hence same absolute norm `N_{K/ℚ}(P) = N_{F/ℚ}(p)`). -/
def IsSplitPrime (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] (p : HeightOneSpectrum (𝓞 F)) : Prop :=
  Nat.card (Ideal.primesOver p.asIdeal (𝓞 K)) = 2

private lemma algebraMap_ringOfIntegers_injective (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] :
    Function.Injective (algebraMap (𝓞 F) (𝓞 K)) := by
  intro a b hab
  have h1 : algebraMap F K (a : F) = algebraMap F K (b : F) := by
    have ha : (algebraMap (𝓞 K) K) (algebraMap (𝓞 F) (𝓞 K) a) =
        algebraMap F K ((algebraMap (𝓞 F) F) a) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K]
    have hb : (algebraMap (𝓞 K) K) (algebraMap (𝓞 F) (𝓞 K) b) =
        algebraMap F K ((algebraMap (𝓞 F) F) b) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K]
    rw [← ha, ← hb, hab]
  exact Subtype.ext ((algebraMap F K).injective h1)

private def underRing (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := P.asIdeal.under (𝓞 F)
  isPrime := Ideal.IsPrime.under (𝓞 F) P.asIdeal
  ne_bot := fun h => P.ne_bot (by
    have hZ : P.asIdeal.under ℤ = ⊥ := by
      have hcomp : (algebraMap (𝓞 F) (𝓞 K)).comp (algebraMap ℤ (𝓞 F)) = algebraMap ℤ (𝓞 K) := by
        ext n; simp
      ext x
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot]
      have hx : algebraMap ℤ (𝓞 K) x = algebraMap (𝓞 F) (𝓞 K) (algebraMap ℤ (𝓞 F) x) := by
        rw [← hcomp]; rfl
      rw [hx]
      have hmem : algebraMap (𝓞 F) (𝓞 K) (algebraMap ℤ (𝓞 F) x) ∈ P.asIdeal ↔
          algebraMap ℤ (𝓞 F) x ∈ P.asIdeal.under (𝓞 F) := Iff.rfl
      rw [hmem, h, Ideal.mem_bot]
      constructor
      · intro h0; exact (algebraMap ℤ (𝓞 F)).injective_int (by simpa using h0)
      · intro h0; rw [h0, map_zero]
    exact Ideal.eq_bot_of_under_eq_bot hZ)

private lemma ideal_eq_top_of_absNorm_eq_one (K : Type*) [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} (hI : Ideal.absNorm I = 1) : I = ⊤ := by
  by_contra hne
  obtain ⟨M, hMmax, hIM⟩ := Ideal.exists_le_maximal I hne
  have hI_ne : I ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by omega)
  have hM_ne : M ≠ ⊥ := fun h => hI_ne (le_bot_iff.mp (h ▸ hIM))
  let P : HeightOneSpectrum (𝓞 K) := ⟨M, hMmax.isPrime, hM_ne⟩
  have hdvd : Ideal.absNorm P.asIdeal ∣ Ideal.absNorm I := Ideal.absNorm_dvd_absNorm_of_le hIM
  rw [hI] at hdvd
  have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
  have hP1 : Ideal.absNorm P.asIdeal ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
  omega

private lemma absNorm_eq_under_pow_rel (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] (P : HeightOneSpectrum (𝓞 K)) :
    ∃ d : ℕ, 1 ≤ d ∧ Ideal.absNorm P.asIdeal = Ideal.absNorm (underRing F K P).asIdeal ^ d := by
  set p := underRing F K P
  haveI : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
  haveI : P.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime P.ne_bot P.isPrime
  letI : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  letI : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let φ : (𝓞 F ⧸ p.asIdeal) →+* (𝓞 K ⧸ P.asIdeal) :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk P.asIdeal).comp (algebraMap (𝓞 F) (𝓞 K)))
      (fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact hx)
  letI : Algebra (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ P.asIdeal) := φ.toAlgebra
  have hNp_card : Nat.card (𝓞 F ⧸ p.asIdeal) = Ideal.absNorm p.asIdeal := by
    rw [Ideal.absNorm_apply p.asIdeal, Submodule.cardQuot_apply]
  have hNP_card : Nat.card (𝓞 K ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal := by
    rw [Ideal.absNorm_apply P.asIdeal, Submodule.cardQuot_apply]
  have hNp_ne : Nat.card (𝓞 F ⧸ p.asIdeal) ≠ 0 := by
    rw [hNp_card]; exact mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
  have hNP_ne : Nat.card (𝓞 K ⧸ P.asIdeal) ≠ 0 := by
    rw [hNP_card]; exact mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot
  haveI : Finite (𝓞 F ⧸ p.asIdeal) := Nat.finite_of_card_ne_zero hNp_ne
  haveI : Finite (𝓞 K ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero hNP_ne
  letI : Fintype (𝓞 F ⧸ p.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ P.asIdeal) := Fintype.ofFinite _
  haveI : Module.Finite (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ P.asIdeal) :=
    ⟨⟨(Finset.univ : Finset (𝓞 K ⧸ P.asIdeal)),
      top_le_iff.mp fun x _ => Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_univ x))⟩⟩
  let b := Module.finBasis (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ P.asIdeal)
  have hcard_eq : Fintype.card (𝓞 K ⧸ P.asIdeal) =
      Fintype.card (𝓞 F ⧸ p.asIdeal) ^ Module.finrank (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ P.asIdeal) := by
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hNP_card, hNp_card] at hcard_eq
  have hP2 : 2 ≤ Ideal.absNorm P.asIdeal := by exact_mod_cast absNorm_real_ge_two K P
  have hd1 : 1 ≤ Module.finrank (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ P.asIdeal) := by
    by_contra h0
    have hd0 : Module.finrank (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ P.asIdeal) = 0 := by omega
    rw [hd0, pow_zero] at hcard_eq
    omega
  exact ⟨Module.finrank (𝓞 F ⧸ p.asIdeal) (𝓞 K ⧸ P.asIdeal), hd1, hcard_eq⟩

private lemma exists_sub_mem_of_absNorm_eq (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] (P : HeightOneSpectrum (𝓞 K))
    (heq : Ideal.absNorm P.asIdeal = Ideal.absNorm (underRing F K P).asIdeal)
    (ω : 𝓞 K) :
    ∃ a : 𝓞 F, ω - algebraMap (𝓞 F) (𝓞 K) a ∈ P.asIdeal := by
  set p := underRing F K P
  haveI : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
  haveI : P.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime P.ne_bot P.isPrime
  letI : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
  letI : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let φ : (𝓞 F ⧸ p.asIdeal) →+* (𝓞 K ⧸ P.asIdeal) :=
    Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk P.asIdeal).comp (algebraMap (𝓞 F) (𝓞 K)))
      (fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact hx)
  have hNp_card : Nat.card (𝓞 F ⧸ p.asIdeal) = Ideal.absNorm p.asIdeal := by
    rw [Ideal.absNorm_apply p.asIdeal, Submodule.cardQuot_apply]
  have hNP_card : Nat.card (𝓞 K ⧸ P.asIdeal) = Ideal.absNorm P.asIdeal := by
    rw [Ideal.absNorm_apply P.asIdeal, Submodule.cardQuot_apply]
  have hNp_ne : Nat.card (𝓞 F ⧸ p.asIdeal) ≠ 0 := by
    rw [hNp_card]; exact mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
  have hNP_ne : Nat.card (𝓞 K ⧸ P.asIdeal) ≠ 0 := by
    rw [hNP_card]; exact mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot
  haveI : Finite (𝓞 F ⧸ p.asIdeal) := Nat.finite_of_card_ne_zero hNp_ne
  haveI : Finite (𝓞 K ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero hNP_ne
  letI : Fintype (𝓞 F ⧸ p.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 K ⧸ P.asIdeal) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (𝓞 F ⧸ p.asIdeal) = Fintype.card (𝓞 K ⧸ P.asIdeal) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hNp_card, hNP_card, heq]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, hcard_eq⟩
  obtain ⟨y, hy⟩ := hbij.2 (Ideal.Quotient.mk P.asIdeal ω)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hmk : Ideal.Quotient.mk P.asIdeal (algebraMap (𝓞 F) (𝓞 K) a) =
      Ideal.Quotient.mk P.asIdeal ω := by
    simpa [φ] using hy
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk, sub_self]

private lemma exists_unique_pair_of_not_mem_range
    (F K : Type*) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    (hdeg : Module.finrank F K = 2) {α : K} (hα : α ∉ Set.range (algebraMap F K)) :
    ∃ e : (Fin 2 → F) ≃ₗ[F] K, ∀ c : Fin 2 → F,
      e c = algebraMap F K (c 0) + algebraMap F K (c 1) * α := by
  let L : (Fin 2 → F) →ₗ[F] K :=
    { toFun := fun c => algebraMap F K (c 0) + algebraMap F K (c 1) * α
      map_add' := fun c d => by simp only [Pi.add_apply, map_add]; ring
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul]
        ring }
  have hL_inj : Function.Injective L := by
    intro c d hcd
    have hsub : algebraMap F K (c 0 - d 0) + algebraMap F K (c 1 - d 1) * α = 0 := by
      have h : L c = L d := hcd
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at h
      rw [map_sub, map_sub]
      linear_combination h
    have hc1 : c 1 = d 1 := by
      by_contra hne
      have hsub1 : c 1 - d 1 ≠ 0 := sub_ne_zero.mpr hne
      have hne_K : algebraMap F K (c 1 - d 1) ≠ 0 :=
        mt (fun h => (algebraMap F K).injective (by simpa using h)) hsub1
      have hα_eq : α = algebraMap F K (-(c 0 - d 0) / (c 1 - d 1)) := by
        rw [map_div₀, map_neg]
        field_simp [hne_K]
        linear_combination hsub
      exact hα ⟨-(c 0 - d 0) / (c 1 - d 1), hα_eq.symm⟩
    have hc0 : c 0 = d 0 := by
      rw [hc1, sub_self, map_zero, zero_mul, add_zero] at hsub
      exact sub_eq_zero.mp ((algebraMap F K).injective (by simpa using hsub))
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
  have hL_range : LinearMap.range L = ⊤ := by
    have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hL_inj
    have hrank := LinearMap.finrank_range_add_finrank_ker L
    rw [hker] at hrank
    have hbot : Module.finrank F (⊥ : Submodule F (Fin 2 → F)) = 0 := by simp
    rw [hbot, add_zero, Module.finrank_fin_fun] at hrank
    exact Submodule.eq_top_of_finrank_eq (hrank.trans hdeg.symm)
  have hL_surj : Function.Surjective L := LinearMap.range_eq_top.mp hL_range
  exact ⟨LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩, fun c => rfl⟩

private lemma exists_quad_gen_and_conj (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] (hdeg : Module.finrank F K = 2) :
    ∃ (δ : 𝓞 F) (ω : 𝓞 K) (σ : 𝓞 K →+* 𝓞 K) (ψ₀ : 𝓞 K → 𝓞 F),
      δ ≠ 0 ∧
      ω ^ 2 = algebraMap (𝓞 F) (𝓞 K) δ ∧
      (∀ c : 𝓞 F, σ (algebraMap (𝓞 F) (𝓞 K) c) = algebraMap (𝓞 F) (𝓞 K) c) ∧
      σ ω = -ω ∧
      (∀ x : 𝓞 K, σ (σ x) = x) ∧
      (∀ x : 𝓞 K, algebraMap (𝓞 F) (𝓞 K) (ψ₀ x) = x + σ x) := by
  haveI : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have hnot_surj : ∃ α : K, α ∉ Set.range (algebraMap F K) := by
    by_contra h
    push_neg at h
    let L0 : F →ₗ[F] K := Algebra.linearMap F K
    have hbij : Function.Bijective L0 := ⟨(algebraMap F K).injective, fun y => h y⟩
    have hrank := (LinearEquiv.ofBijective L0 hbij).finrank_eq
    rw [Module.finrank_self] at hrank
    omega
  obtain ⟨α, hα⟩ := hnot_surj
  obtain ⟨e₀, he₀⟩ := exists_unique_pair_of_not_mem_range F K hdeg hα
  set c₀ : F := e₀.symm (α ^ 2) 0
  set c₁ : F := e₀.symm (α ^ 2) 1
  have hα_sq : α ^ 2 = algebraMap F K c₀ + algebraMap F K c₁ * α := by
    have h := he₀ (e₀.symm (α ^ 2))
    rwa [LinearEquiv.apply_symm_apply] at h
  set θ : K := 2 * α - algebraMap F K c₁
  have hθ_not_mem : θ ∉ Set.range (algebraMap F K) := by
    rintro ⟨r, hr⟩
    have h2 : (2 : F) ≠ 0 := by norm_num
    have h2K : (2 : K) ≠ 0 := by norm_num
    have hα_eq : α = algebraMap F K ((r + c₁) / 2) := by
      rw [map_div₀, map_add, map_ofNat]
      field_simp [h2K]
      linear_combination hr.symm
    exact hα ⟨(r + c₁) / 2, hα_eq.symm⟩
  have hθ_ne : θ ≠ 0 := fun h => hθ_not_mem ⟨0, by rw [map_zero, h]⟩
  set d₀ : F := 4 * c₀ + c₁ ^ 2
  have hθ_sq : θ ^ 2 = algebraMap F K d₀ := by
    have h : θ ^ 2 = 4 * α ^ 2 - 4 * algebraMap F K c₁ * α + (algebraMap F K c₁) ^ 2 := by
      dsimp only [θ]; ring
    rw [h, hα_sq]
    simp only [d₀, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, sq] at hθ_sq
    exact hθ_ne ((mul_eq_zero.mp hθ_sq).elim id id)
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 F)) d₀
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hab' : d₀ * (b : F) = (a : F) := hab
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hbF : (b : F) ≠ 0 := fun h => hb_ne (Subtype.ext h)
    have : d₀ * (b : F) = 0 := by rw [hab', ha0]; rfl
    exact (mul_ne_zero hd₀_ne hbF) this
  let δ : 𝓞 F := a * b
  have hδ_ne : δ ≠ 0 := mul_ne_zero ha_ne hb_ne
  set ω_K : K := algebraMap F K (b : F) * θ
  have hω_sq_K : ω_K ^ 2 = algebraMap F K (δ : F) := by
    have h1 : ω_K ^ 2 = (algebraMap F K (b : F)) ^ 2 * θ ^ 2 := by dsimp only [ω_K]; ring
    rw [h1, hθ_sq, ← map_pow, ← map_mul]
    congr 1
    have hδ_val : (δ : F) = (a : F) * (b : F) := rfl
    rw [hδ_val, ← hab']
    ring
  have hω_int : IsIntegral ℤ ω_K := by
    have hδ_int : IsIntegral ℤ (δ : F) := δ.2
    obtain ⟨p, hp_monic, hp_eval⟩ := hδ_int
    refine ⟨p.comp (Polynomial.X ^ 2),
      hp_monic.comp (Polynomial.monic_X_pow 2) (by rw [Polynomial.natDegree_X_pow]; norm_num), ?_⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_comp]
    simp only [map_pow, Polynomial.aeval_X, hω_sq_K]
    have hcomp : (algebraMap F K).comp (algebraMap ℤ F) = algebraMap ℤ K := by ext n; simp
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  let ω : 𝓞 K := ⟨ω_K, hω_int⟩
  have hω_sq : ω ^ 2 = algebraMap (𝓞 F) (𝓞 K) δ := by
    apply Subtype.ext
    have h1 : ((ω ^ 2 : 𝓞 K) : K) = ω_K ^ 2 := rfl
    have h2 : ((algebraMap (𝓞 F) (𝓞 K) δ : 𝓞 K) : K) = algebraMap F K (δ : F) := by
      change (algebraMap (𝓞 K) K) (algebraMap (𝓞 F) (𝓞 K) δ) =
        algebraMap F K ((algebraMap (𝓞 F) F) δ)
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K]
    exact h1.trans (hω_sq_K.trans h2.symm)
  have hω_not_mem : ω_K ∉ Set.range (algebraMap F K) := by
    rintro ⟨r, hr⟩
    have hbF : (b : F) ≠ 0 := fun h => hb_ne (Subtype.ext h)
    have hbK : algebraMap F K (b : F) ≠ 0 :=
      mt (fun h => (algebraMap F K).injective (by simpa using h)) hbF
    have hθ_eq : θ = algebraMap F K (r / (b : F)) := by
      rw [map_div₀]
      field_simp [hbK]
      linear_combination hr.symm
    exact hθ_not_mem ⟨r / (b : F), hθ_eq.symm⟩
  have hω_ne_K : ω_K ≠ 0 := fun h => hω_not_mem ⟨0, by rw [map_zero, h]⟩
  obtain ⟨e, he⟩ := exists_unique_pair_of_not_mem_range F K hdeg hω_not_mem
  have he_alg : ∀ r : F, e.symm (algebraMap F K r) = ![r, 0] := by
    intro r
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he]
    simp
  have he_ω : e.symm ω_K = ![0, 1] := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, he]
    simp
  have hσ_fun_mul : ∀ x y : K,
      algebraMap F K (e.symm (x * y) 0) - algebraMap F K (e.symm (x * y) 1) * ω_K =
        (algebraMap F K (e.symm x 0) - algebraMap F K (e.symm x 1) * ω_K) *
        (algebraMap F K (e.symm y 0) - algebraMap F K (e.symm y 1) * ω_K) := by
    intro x y
    set x0 := e.symm x 0
    set x1 := e.symm x 1
    set y0 := e.symm y 0
    set y1 := e.symm y 1
    have hx : x = algebraMap F K x0 + algebraMap F K x1 * ω_K := by
      have h := he (e.symm x); rwa [LinearEquiv.apply_symm_apply] at h
    have hy : y = algebraMap F K y0 + algebraMap F K y1 * ω_K := by
      have h := he (e.symm y); rwa [LinearEquiv.apply_symm_apply] at h
    have hxy : x * y = e ![x0 * y0 + x1 * y1 * (δ : F), x0 * y1 + x1 * y0] := by
      rw [he]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_mul]
      rw [hx, hy]
      have hring :
          (algebraMap F K x0 + algebraMap F K x1 * ω_K) *
            (algebraMap F K y0 + algebraMap F K y1 * ω_K) =
          algebraMap F K x0 * algebraMap F K y0 +
            algebraMap F K x1 * algebraMap F K y1 * ω_K ^ 2 +
            (algebraMap F K x0 * algebraMap F K y1 + algebraMap F K x1 * algebraMap F K y0) * ω_K := by
        ring
      rw [hring, hω_sq_K]
    have hsymm : e.symm (x * y) = ![x0 * y0 + x1 * y1 * (δ : F), x0 * y1 + x1 * y0] := by
      rw [hxy, LinearEquiv.symm_apply_apply]
    rw [hsymm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_add, map_mul]
    linear_combination -(algebraMap F K x1 * algebraMap F K y1) * hω_sq_K
  let σ_K : K →+* K :=
    { toFun := fun x => algebraMap F K (e.symm x 0) - algebraMap F K (e.symm x 1) * ω_K
      map_one' := by
        have h1 : (1 : K) = algebraMap F K 1 := (map_one _).symm
        rw [h1, he_alg]
        simp
      map_mul' := hσ_fun_mul
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, Pi.add_apply]
        ring }
  have hσ_K_alg : ∀ r : F, σ_K (algebraMap F K r) = algebraMap F K r := by
    intro r
    change algebraMap F K (e.symm (algebraMap F K r) 0) -
      algebraMap F K (e.symm (algebraMap F K r) 1) * ω_K = _
    rw [he_alg]
    simp
  have hσ_K_ω : σ_K ω_K = -ω_K := by
    change algebraMap F K (e.symm ω_K 0) - algebraMap F K (e.symm ω_K 1) * ω_K = _
    rw [he_ω]
    simp
  have hσ_K_invol : ∀ x : K, σ_K (σ_K x) = x := by
    intro x
    have hx : x = algebraMap F K (e.symm x 0) + algebraMap F K (e.symm x 1) * ω_K := by
      have h := he (e.symm x); rwa [LinearEquiv.apply_symm_apply] at h
    conv_lhs => rw [hx]
    simp only [map_add, map_mul, hσ_K_alg, hσ_K_ω, map_neg, neg_neg]
    exact hx.symm
  have hσ_int : ∀ x : 𝓞 K, IsIntegral ℤ (σ_K (x : K)) := fun x => by
    have hx_int : IsIntegral ℤ (x : K) := x.2
    obtain ⟨p, hp_monic, hp_eval⟩ := hx_int
    refine ⟨p, hp_monic, ?_⟩
    have hcomp : σ_K.comp (algebraMap ℤ K) = algebraMap ℤ K := by ext n; simp
    rw [← hcomp, ← Polynomial.hom_eval₂, hp_eval, map_zero]
  let σ : 𝓞 K →+* 𝓞 K :=
    { toFun := fun x => ⟨σ_K (x : K), hσ_int x⟩
      map_one' := Subtype.ext (map_one σ_K)
      map_mul' := fun x y => Subtype.ext (map_mul σ_K (x : K) (y : K))
      map_zero' := Subtype.ext (map_zero σ_K)
      map_add' := fun x y => Subtype.ext (map_add σ_K (x : K) (y : K)) }
  have hσ_F : ∀ c : 𝓞 F, σ (algebraMap (𝓞 F) (𝓞 K) c) = algebraMap (𝓞 F) (𝓞 K) c := by
    intro c
    apply Subtype.ext
    have hc : ((algebraMap (𝓞 F) (𝓞 K) c : 𝓞 K) : K) = algebraMap F K (c : F) := by
      change (algebraMap (𝓞 K) K) (algebraMap (𝓞 F) (𝓞 K) c) =
        algebraMap F K ((algebraMap (𝓞 F) F) c)
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K]
    change σ_K ((algebraMap (𝓞 F) (𝓞 K) c : 𝓞 K) : K) = ((algebraMap (𝓞 F) (𝓞 K) c : 𝓞 K) : K)
    rw [hc, hσ_K_alg]
  have hσ_ω : σ ω = -ω := Subtype.ext hσ_K_ω
  have hσ_invol : ∀ x : 𝓞 K, σ (σ x) = x := fun x => Subtype.ext (hσ_K_invol (x : K))
  have hex_fixed : ∀ z : 𝓞 K, σ z = z → ∃ r : 𝓞 F, algebraMap (𝓞 F) (𝓞 K) r = z := by
    intro z hz
    set z0 := e.symm (z : K) 0
    set z1 := e.symm (z : K) 1
    have hz_eq : (z : K) = algebraMap F K z0 + algebraMap F K z1 * ω_K := by
      have h := he (e.symm (z : K)); rwa [LinearEquiv.apply_symm_apply] at h
    have hσz : σ_K (z : K) = (z : K) := congrArg Subtype.val hz
    have hσz' : σ_K (z : K) = algebraMap F K z0 - algebraMap F K z1 * ω_K := rfl
    have h2z1 : 2 * (algebraMap F K z1 * ω_K) = 0 := by linear_combination hσz' - hσz - hz_eq
    have hz1_0 : z1 = 0 := by
      have hne2 : (2 : K) ≠ 0 := by norm_num
      have hprod0 : algebraMap F K z1 * ω_K = 0 := (mul_eq_zero.mp h2z1).resolve_left hne2
      have halg0 : algebraMap F K z1 = 0 := (mul_eq_zero.mp hprod0).resolve_right hω_ne_K
      exact (algebraMap F K).injective (by simpa using halg0)
    have hz_alg : (z : K) = algebraMap F K z0 := by
      rw [hz_eq, hz1_0, map_zero, zero_mul, add_zero]
    have hz0_int : IsIntegral ℤ z0 := by
      have hz_int : IsIntegral ℤ (z : K) := z.2
      obtain ⟨p, hp_monic, hp_eval⟩ := hz_int
      refine ⟨p, hp_monic, ?_⟩
      rw [hz_alg] at hp_eval
      have hcomp : (algebraMap F K).comp (algebraMap ℤ F) = algebraMap ℤ K := by ext n; simp
      rw [← hcomp, ← Polynomial.hom_eval₂] at hp_eval
      exact (algebraMap F K).injective (by simpa using hp_eval)
    obtain ⟨r, hr_val⟩ : ∃ r : 𝓞 F, (r : F) = z0 := ⟨⟨z0, hz0_int⟩, rfl⟩
    refine ⟨r, Subtype.ext ?_⟩
    have hr : ((algebraMap (𝓞 F) (𝓞 K) r : 𝓞 K) : K) = algebraMap F K (r : F) := by
      change (algebraMap (𝓞 K) K) (algebraMap (𝓞 F) (𝓞 K) r) =
        algebraMap F K ((algebraMap (𝓞 F) F) r)
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K,
          IsScalarTower.algebraMap_apply (𝓞 F) F K]
    exact (hr.trans (congrArg (algebraMap F K) hr_val)).trans hz_alg.symm
  let ψ₀ : 𝓞 K → 𝓞 F := fun x =>
    Classical.choose (hex_fixed (x + σ x) (by rw [map_add, hσ_invol]; ring))
  have hψ₀ : ∀ x : 𝓞 K, algebraMap (𝓞 F) (𝓞 K) (ψ₀ x) = x + σ x := fun x =>
    Classical.choose_spec (hex_fixed (x + σ x) (by rw [map_add, hσ_invol]; ring))
  exact ⟨δ, ω, σ, ψ₀, hδ_ne, hω_sq, hσ_F, hσ_ω, hσ_invol, hψ₀⟩

private lemma not_ramified_of_not_mem_two_mul_delta
    (F K : Type*) [Field F] [Field K] [Algebra F K] [NumberField F] [NumberField K]
    {δ : 𝓞 F} {ω : 𝓞 K} {σ : 𝓞 K →+* 𝓞 K}
    (hω_sq : ω ^ 2 = algebraMap (𝓞 F) (𝓞 K) δ)
    (hσ_F : ∀ c : 𝓞 F, σ (algebraMap (𝓞 F) (𝓞 K) c) = algebraMap (𝓞 F) (𝓞 K) c)
    (hσ_ω : σ ω = -ω)
    (P : HeightOneSpectrum (𝓞 K))
    (hnorm_eq : Ideal.absNorm P.asIdeal = Ideal.absNorm (underRing F K P).asIdeal)
    (hram : (underRing F K P).asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) = P.asIdeal ^ 2) :
    (2 : 𝓞 F) * δ ∈ (underRing F K P).asIdeal := by
  set p := underRing F K P
  by_contra hnotmem
  have h2_not : (2 : 𝓞 F) ∉ p.asIdeal := fun h => hnotmem (Ideal.mul_mem_right δ p.asIdeal h)
  have hδ_not : δ ∉ p.asIdeal := fun h => hnotmem (Ideal.mul_mem_left p.asIdeal 2 h)
  have h4δ_not : (4 : 𝓞 F) * δ ∉ p.asIdeal := by
    intro h
    have h' : (2 : 𝓞 F) * ((2 : 𝓞 F) * δ) ∈ p.asIdeal := by
      have heq : (2 : 𝓞 F) * ((2 : 𝓞 F) * δ) = (4 : 𝓞 F) * δ := by ring
      rwa [heq]
    rcases p.isPrime.mem_or_mem h' with h2 | h2δ
    · exact h2_not h2
    · exact hnotmem h2δ
  obtain ⟨a, ha⟩ := exists_sub_mem_of_absNorm_eq F K P hnorm_eq ω
  have h2ω_not : (2 : 𝓞 K) * ω ∉ P.asIdeal := by
    intro h
    have hsq : ((2 : 𝓞 K) * ω) ^ 2 ∈ P.asIdeal := by
      rw [sq]
      exact Ideal.mul_mem_left _ _ h
    have heq : ((2 : 𝓞 K) * ω) ^ 2 = algebraMap (𝓞 F) (𝓞 K) ((4 : 𝓞 F) * δ) := by
      rw [mul_pow, hω_sq, map_mul, map_ofNat]
      ring
    rw [heq] at hsq
    exact h4δ_not hsq
  have hplus_not : ω + algebraMap (𝓞 F) (𝓞 K) a ∉ P.asIdeal := by
    intro hplus
    have hsum : (ω - algebraMap (𝓞 F) (𝓞 K) a) + (ω + algebraMap (𝓞 F) (𝓞 K) a) ∈ P.asIdeal :=
      Ideal.add_mem _ ha hplus
    have heq : (ω - algebraMap (𝓞 F) (𝓞 K) a) + (ω + algebraMap (𝓞 F) (𝓞 K) a) =
        (2 : 𝓞 K) * ω := by ring
    rw [heq] at hsum
    exact h2ω_not hsum
  have hprod_eq : (ω - algebraMap (𝓞 F) (𝓞 K) a) * (ω + algebraMap (𝓞 F) (𝓞 K) a) =
      algebraMap (𝓞 F) (𝓞 K) (δ - a ^ 2) := by
    rw [map_sub, map_pow, ← hω_sq]
    ring
  have hdiff_mem_p : δ - a ^ 2 ∈ p.asIdeal := by
    change algebraMap (𝓞 F) (𝓞 K) (δ - a ^ 2) ∈ P.asIdeal
    rw [← hprod_eq]
    exact Ideal.mul_mem_right _ _ ha
  have hprod_mem_P2 :
      (ω - algebraMap (𝓞 F) (𝓞 K) a) * (ω + algebraMap (𝓞 F) (𝓞 K) a) ∈ P.asIdeal ^ 2 := by
    rw [hprod_eq, ← hram]
    exact Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 K)) hdiff_mem_p
  set u : 𝓞 K := ω - algebraMap (𝓞 F) (𝓞 K) a
  set v : 𝓞 K := ω + algebraMap (𝓞 F) (𝓞 K) a
  have hspan_prod : Ideal.span {u} * Ideal.span {v} ≤ P.asIdeal ^ 2 := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
    exact hprod_mem_P2
  have hP2_dvd : P.asIdeal ^ 2 ∣ Ideal.span {u} * Ideal.span {v} := Ideal.dvd_iff_le.mpr hspan_prod
  have hP_ndvd_v : ¬ P.asIdeal ∣ Ideal.span {v} := by
    intro h
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at h
    exact hplus_not h
  have hP_dvd_u : P.asIdeal ∣ Ideal.span {u} := by
    have h1 : P.asIdeal ∣ Ideal.span {u} * Ideal.span {v} :=
      dvd_trans (dvd_pow_self P.asIdeal (by norm_num)) hP2_dvd
    rw [Ideal.dvd_iff_le] at h1
    rcases P.isPrime.mul_le.mp h1 with hu | hv
    · exact Ideal.dvd_iff_le.mpr hu
    · exact absurd (Ideal.dvd_iff_le.mpr hv) hP_ndvd_v
  obtain ⟨L, hL⟩ := hP_dvd_u
  rw [hL, sq, mul_assoc] at hP2_dvd
  have hP_dvd_Lv : P.asIdeal ∣ L * Ideal.span {v} :=
    (mul_dvd_mul_iff_left (show P.asIdeal ≠ 0 from P.ne_bot)).mp hP2_dvd
  have hu_mem_P2 : u ∈ P.asIdeal ^ 2 := by
    rw [Ideal.dvd_iff_le] at hP_dvd_Lv
    rcases P.isPrime.mul_le.mp hP_dvd_Lv with hL_le | hv_le
    · have hP2_u : P.asIdeal ^ 2 ∣ Ideal.span {u} := by
        rw [hL, sq]
        exact mul_dvd_mul_left P.asIdeal (Ideal.dvd_iff_le.mpr hL_le)
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hP2_u
      exact hP2_u
    · exact absurd (Ideal.dvd_iff_le.mpr hv_le) hP_ndvd_v
  have hu_mem_map : u ∈ p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) := by rwa [hram]
  have hσ_map : ∀ x ∈ p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)),
      σ x ∈ p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) := by
    have hle : p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) ≤
        (p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).comap σ := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      change σ (algebraMap (𝓞 F) (𝓞 K) c) ∈ p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))
      rw [hσ_F c]
      exact Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 K)) hc
    exact fun x hx => hle hx
  have hσu_mem : σ u ∈ p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) := hσ_map u hu_mem_map
  have hsub_mem : u - σ u ∈ p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) :=
    Ideal.sub_mem _ hu_mem_map hσu_mem
  have hsub_eq : u - σ u = (2 : 𝓞 K) * ω := by
    simp only [u, map_sub, hσ_ω, hσ_F]
    ring
  rw [hsub_eq, hram] at hsub_mem
  exact h2ω_not (Ideal.pow_le_self (by norm_num) hsub_mem)

private lemma sum_inv_sq_primesLE_le (F : Type*) [Field F] [NumberField F] :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ TauCeti.primesLE F y, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ ≤ B₀ := by
  obtain ⟨B, hB, hB_bound⟩ := exists_card_idealsLE_sub_bound F
  have hρ : 0 < NumberField.dedekindZeta_residue F := NumberField.dedekindZeta_residue_pos F
  set C₁ : ℝ := B + NumberField.dedekindZeta_residue F
  have hC₁ : 0 ≤ C₁ := by linarith
  let w : ℕ → ℝ := fun n =>
    (((TauCeti.primesLE F (n : ℝ)).filter (fun p => Ideal.absNorm p.asIdeal = n)).card : ℝ)
  have hw : ∀ n, 0 ≤ w n := fun n => Nat.cast_nonneg _
  have hw1 : w 1 = 0 := by
    dsimp only [w]
    rw [Nat.cast_one, primesLE_eq_empty_of_lt_two F (by norm_num), Finset.filter_empty,
        Finset.card_empty, Nat.cast_zero]
  have hsum : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 m, w n ≤ C₁ * (m : ℝ) := by
    intro m
    by_cases hm : m < 2
    · by_cases hm0 : m = 0
      · subst hm0
        have h0 : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h0, Finset.sum_empty]; simp
      · have hm1 : m = 1 := by omega
        subst hm1
        rw [Finset.Icc_self, Finset.sum_singleton, hw1]
        nlinarith
    · push_neg at hm
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hfib := sum_primesLE_eq_sum_Icc_fiber F (fun _ => (1 : ℝ)) hm_r
      rw [Nat.floor_natCast, Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
      have hsum_eq : ∑ n ∈ Finset.Icc 1 m, w n = ((TauCeti.primesLE F (m : ℝ)).card : ℝ) := by
        rw [hIcc, Finset.sum_insert (by simp), hw1, zero_add, hfib]
        refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      let emb : HeightOneSpectrum (𝓞 F) → (Ideal (𝓞 F))⁰ := fun p =>
        ⟨p.asIdeal, mem_nonZeroDivisors_of_ne_zero (show p.asIdeal ≠ 0 from p.ne_bot)⟩
      have hemb_inj : Function.Injective emb := fun p q h =>
        HeightOneSpectrum.ext (congrArg Subtype.val h)
      have hsub : (TauCeti.primesLE F (m : ℝ)).image emb ⊆ TauCeti.idealsLE F (m : ℝ) := by
        intro I hI
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
        rw [mem_idealsLE_iff]
        exact (mem_primesLE_iff F).mp hp
      have hcard_le : (TauCeti.primesLE F (m : ℝ)).card ≤ (TauCeti.idealsLE F (m : ℝ)).card := by
        rw [← Finset.card_image_of_injective _ hemb_inj]
        exact Finset.card_le_card hsub
      have hcard_r : ((TauCeti.primesLE F (m : ℝ)).card : ℝ) ≤
          ((TauCeti.idealsLE F (m : ℝ)).card : ℝ) := by exact_mod_cast hcard_le
      have hbound := (abs_le.mp (hB_bound m (by omega))).2
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hd_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
      have hpow_le : (m : ℝ) ^ (1 - (Module.finrank ℚ F : ℝ)⁻¹) ≤ (m : ℝ) := by
        have hinv_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ)⁻¹ :=
          inv_pos.mpr (by exact_mod_cast hd_pos)
        calc (m : ℝ) ^ (1 - (Module.finrank ℚ F : ℝ)⁻¹)
            ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1_r (by linarith)
          _ = (m : ℝ) := Real.rpow_one _
      nlinarith
  refine ⟨4 * C₁, by linarith, fun y hy => ?_⟩
  set N := ⌊y⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by simpa using hy)
  have hfib := sum_primesLE_eq_sum_Icc_fiber F (fun p => ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹) hy
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have heq : ∑ p ∈ TauCeti.primesLE F y, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ =
      ∑ n ∈ Finset.Icc 1 N, w n / (n : ℝ) ^ 2 := by
    rw [hfib, hIcc, Finset.sum_insert (by simp), hw1, zero_div, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hterm :
        ∑ p ∈ (TauCeti.primesLE F (n : ℝ)).filter (fun p => Ideal.absNorm p.asIdeal = n),
            ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ =
          ∑ _p ∈ (TauCeti.primesLE F (n : ℝ)).filter (fun p => Ideal.absNorm p.asIdeal = n),
            ((n : ℝ) ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [heq]
  exact sum_dyadic_sq_le hw hC₁ hsum (by omega)

private lemma sum_inv_primesLE_sub_two_mul_split_le
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] (hdeg : Module.finrank F K = 2) :
    ∃ D : ℝ, ∀ y : ℝ, 3 ≤ y →
      |∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ -
        2 * ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
          (Ideal.absNorm p.asIdeal : ℝ)⁻¹| ≤ D := by
  obtain ⟨δ, ω, σ, ψ₀, hδ_ne, hω_sq, hσ_F, hσ_ω, hσ_invol, hψ₀⟩ :=
    exists_quad_gen_and_conj F K hdeg
  obtain ⟨B₀, hB₀, hB₀_bound⟩ := sum_inv_sq_primesLE_le F
  let M_ram : ℕ := Ideal.absNorm (Ideal.span {(2 : 𝓞 F) * δ})
  let M_ram_K : ℕ := Ideal.absNorm (Ideal.span {algebraMap (𝓞 F) (𝓞 K) ((2 : 𝓞 F) * δ)})
  have h2δ_ne : (2 : 𝓞 F) * δ ≠ 0 := mul_ne_zero (by norm_num) hδ_ne
  have h2δ_K_ne : algebraMap (𝓞 F) (𝓞 K) ((2 : 𝓞 F) * δ) ≠ 0 :=
    mt (fun h => algebraMap_ringOfIntegers_injective F K (by simpa using h)) h2δ_ne
  have hM_ram_pos : 0 < M_ram := by
    refine Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ?_)
    exact mt Ideal.span_singleton_eq_bot.mp h2δ_ne
  have hM_ram_K_pos : 0 < M_ram_K := by
    refine Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ?_)
    exact mt Ideal.span_singleton_eq_bot.mp h2δ_K_ne
  have hψ₀_zero : ψ₀ 0 = 0 := by
    apply algebraMap_ringOfIntegers_injective F K
    simp only [hψ₀, map_zero, add_zero]
  have hψ₀_add : ∀ x y : 𝓞 K, ψ₀ (x + y) = ψ₀ x + ψ₀ y := by
    intro x y
    apply algebraMap_ringOfIntegers_injective F K
    simp only [hψ₀, map_add]
    ring
  have hψ₀_mul_alg : ∀ (c : 𝓞 F) (a : 𝓞 K), ψ₀ (algebraMap (𝓞 F) (𝓞 K) c * a) = c * ψ₀ a := by
    intro c a
    apply algebraMap_ringOfIntegers_injective F K
    simp only [hψ₀, map_mul, hσ_F]
    ring
  have hmap_norm_good : ∀ p : HeightOneSpectrum (𝓞 F),
      (2 : 𝓞 F) * δ ∉ p.asIdeal →
      Ideal.absNorm (p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))) = Ideal.absNorm p.asIdeal ^ 2 := by
    intro p hnot
    have h2_not : (2 : 𝓞 F) ∉ p.asIdeal := fun h => hnot (Ideal.mul_mem_right δ p.asIdeal h)
    set J : Ideal (𝓞 K) := p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))
    let K_ideal : Ideal (𝓞 K) :=
      { carrier := {y : 𝓞 K | ∀ a : 𝓞 K, ψ₀ (a * y) ∈ p.asIdeal}
        zero_mem' := fun a => by rw [mul_zero, hψ₀_zero]; exact p.asIdeal.zero_mem
        add_mem' := fun hx hy a => by
          rw [mul_add, hψ₀_add]
          exact p.asIdeal.add_mem (hx a) (hy a)
        smul_mem' := fun r x hx a => by
          change ψ₀ (a * (r * x)) ∈ p.asIdeal
          rw [← mul_assoc]
          exact hx (a * r) }
    have hJ_le : J ≤ K_ideal := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      change ∀ a : 𝓞 K, ψ₀ (a * algebraMap (𝓞 F) (𝓞 K) c) ∈ p.asIdeal
      intro a
      rw [mul_comm, hψ₀_mul_alg]
      exact Ideal.mul_mem_right _ _ hc
    let π : (𝓞 F ⧸ p.asIdeal) →+* (𝓞 K ⧸ J) :=
      Ideal.Quotient.lift p.asIdeal ((Ideal.Quotient.mk J).comp (algebraMap (𝓞 F) (𝓞 K)))
        (fun c hc => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 K)) hc)
    let Φ : (𝓞 F ⧸ p.asIdeal) × (𝓞 F ⧸ p.asIdeal) → (𝓞 K ⧸ J) :=
      fun xy => π xy.1 + π xy.2 * Ideal.Quotient.mk J ω
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy
      obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨b₁, rfl⟩ := Ideal.Quotient.mk_surjective y₁
      obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      obtain ⟨b₂, rfl⟩ := Ideal.Quotient.mk_surjective y₂
      have hmk_eq : Ideal.Quotient.mk J (algebraMap (𝓞 F) (𝓞 K) a₁ + algebraMap (𝓞 F) (𝓞 K) b₁ * ω) =
          Ideal.Quotient.mk J (algebraMap (𝓞 F) (𝓞 K) a₂ + algebraMap (𝓞 F) (𝓞 K) b₂ * ω) := by
        simpa [Φ, π, map_add, map_mul] using hxy
      have hz_mem : algebraMap (𝓞 F) (𝓞 K) (a₁ - a₂) + algebraMap (𝓞 F) (𝓞 K) (b₁ - b₂) * ω ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have hsub : algebraMap (𝓞 F) (𝓞 K) (a₁ - a₂) + algebraMap (𝓞 F) (𝓞 K) (b₁ - b₂) * ω =
            (algebraMap (𝓞 F) (𝓞 K) a₁ + algebraMap (𝓞 F) (𝓞 K) b₁ * ω) -
            (algebraMap (𝓞 F) (𝓞 K) a₂ + algebraMap (𝓞 F) (𝓞 K) b₂ * ω) := by
          rw [map_sub, map_sub]; ring
        rw [hsub, map_sub, hmk_eq, sub_self]
      set z := algebraMap (𝓞 F) (𝓞 K) (a₁ - a₂) + algebraMap (𝓞 F) (𝓞 K) (b₁ - b₂) * ω
      have h1 : ψ₀ (1 * z) ∈ p.asIdeal := hJ_le hz_mem 1
      have hψz : ψ₀ (1 * z) = (2 : 𝓞 F) * (a₁ - a₂) := by
        apply algebraMap_ringOfIntegers_injective F K
        rw [one_mul, hψ₀]
        simp only [z, map_add, map_mul, hσ_F, hσ_ω, map_ofNat]
        ring
      rw [hψz] at h1
      have ha_mem : a₁ - a₂ ∈ p.asIdeal := (p.isPrime.mem_or_mem h1).resolve_left h2_not
      have h2 : ψ₀ (ω * z) ∈ p.asIdeal := hJ_le hz_mem ω
      have hψωz : ψ₀ (ω * z) = (2 : 𝓞 F) * δ * (b₁ - b₂) := by
        apply algebraMap_ringOfIntegers_injective F K
        rw [hψ₀]
        simp only [z, map_add, map_mul, hσ_F, hσ_ω, map_ofNat, ← hω_sq]
        ring
      rw [hψωz] at h2
      have hb_mem : b₁ - b₂ ∈ p.asIdeal := (p.isPrime.mem_or_mem h2).resolve_left hnot
      have ha_eq : Ideal.Quotient.mk p.asIdeal a₁ = Ideal.Quotient.mk p.asIdeal a₂ := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact ha_mem
      have hb_eq : Ideal.Quotient.mk p.asIdeal b₁ = Ideal.Quotient.mk p.asIdeal b₂ := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hb_mem
      exact Prod.ext ha_eq hb_eq
    have hΦ_surj : Function.Surjective Φ := by
      intro q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      haveI : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
      letI : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
      have hne0 : Ideal.Quotient.mk p.asIdeal ((2 : 𝓞 F) * δ) ≠ 0 := by
        intro h0
        exact hnot (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk p.asIdeal ((2 : 𝓞 F) * δ))⁻¹
      have hu_mem : (1 : 𝓞 F) - u * ((2 : 𝓞 F) * δ) ∈ p.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hu,
            inv_mul_cancel₀ hne0, sub_self]
      refine ⟨(Ideal.Quotient.mk p.asIdeal (u * δ * ψ₀ x),
               Ideal.Quotient.mk p.asIdeal (u * ψ₀ (ω * x))), ?_⟩
      have hΦ_eq : Φ (Ideal.Quotient.mk p.asIdeal (u * δ * ψ₀ x),
            Ideal.Quotient.mk p.asIdeal (u * ψ₀ (ω * x))) =
          Ideal.Quotient.mk J
            (algebraMap (𝓞 F) (𝓞 K) (u * δ * ψ₀ x) +
              algebraMap (𝓞 F) (𝓞 K) (u * ψ₀ (ω * x)) * ω) := by
        simp [Φ, π, map_add, map_mul]
      rw [hΦ_eq]
      have hdiff_eq : x - (algebraMap (𝓞 F) (𝓞 K) (u * δ * ψ₀ x) +
            algebraMap (𝓞 F) (𝓞 K) (u * ψ₀ (ω * x)) * ω) =
          algebraMap (𝓞 F) (𝓞 K) ((1 : 𝓞 F) - u * ((2 : 𝓞 F) * δ)) * x := by
        have h1 : algebraMap (𝓞 F) (𝓞 K) (ψ₀ x) = x + σ x := hψ₀ x
        have h2 : algebraMap (𝓞 F) (𝓞 K) (ψ₀ (ω * x)) = ω * x - ω * σ x := by
          rw [hψ₀, map_mul, hσ_ω]; ring
        simp only [map_sub, map_one, map_mul, map_ofNat, h1, h2, ← hω_sq]
        ring
      have hdiff_mem : x - (algebraMap (𝓞 F) (𝓞 K) (u * δ * ψ₀ x) +
            algebraMap (𝓞 F) (𝓞 K) (u * ψ₀ (ω * x)) * ω) ∈ J := by
        rw [hdiff_eq]
        exact Ideal.mul_mem_right x J (Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 K)) hu_mem)
      symm
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hdiff_mem
    have hNp_card : Nat.card (𝓞 F ⧸ p.asIdeal) = Ideal.absNorm p.asIdeal := by
      rw [Ideal.absNorm_apply p.asIdeal, Submodule.cardQuot_apply]
    have hNp_ne : Nat.card (𝓞 F ⧸ p.asIdeal) ≠ 0 := by
      rw [hNp_card]; exact mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
    haveI : Finite (𝓞 F ⧸ p.asIdeal) := Nat.finite_of_card_ne_zero hNp_ne
    letI : Fintype (𝓞 F ⧸ p.asIdeal) := Fintype.ofFinite _
    have hbij := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
    haveI : Finite (𝓞 K ⧸ J) := Finite.of_equiv _ hbij
    letI : Fintype (𝓞 K ⧸ J) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 K ⧸ J) = Fintype.card (𝓞 F ⧸ p.asIdeal) ^ 2 := by
      rw [← Fintype.card_congr hbij, Fintype.card_prod, sq]
    rw [Ideal.absNorm_apply J, Submodule.cardQuot_apply, Nat.card_eq_fintype_card,
        hcard, ← Nat.card_eq_fintype_card, hNp_card]
  have hdichot : ∀ p : HeightOneSpectrum (𝓞 F),
      (2 : 𝓞 F) * δ ∉ p.asIdeal →
      let S := (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
        (fun P => underRing F K P = p)
      (∀ P : HeightOneSpectrum (𝓞 K), underRing F K P = p → P ∈ S) ∧
      ((IsSplitPrime F K p ∧ S.card = 2 ∧ ∀ P ∈ S, Ideal.absNorm P.asIdeal = Ideal.absNorm p.asIdeal) ∨
       (¬ IsSplitPrime F K p ∧ S.card = 1 ∧ ∀ P ∈ S, Ideal.absNorm P.asIdeal = Ideal.absNorm p.asIdeal ^ 2)) := by
    intro p hnot S
    set J : Ideal (𝓞 K) := p.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))
    have hJ_norm : Ideal.absNorm J = Ideal.absNorm p.asIdeal ^ 2 := hmap_norm_good p hnot
    have hp2 : 2 ≤ Ideal.absNorm p.asIdeal := by exact_mod_cast absNorm_real_ge_two F p
    have hJ_pos : 0 < Ideal.absNorm J := by rw [hJ_norm]; exact Nat.pow_pos (by omega)
    have hmem_S : ∀ P : HeightOneSpectrum (𝓞 K), underRing F K P = p → P ∈ S := by
      intro P hP
      rw [Finset.mem_filter, mem_primesLE_iff]
      refine ⟨?_, hP⟩
      have hJ_le : J ≤ P.asIdeal := by
        rw [Ideal.map_le_iff_le_comap]
        have heq : P.asIdeal.under (𝓞 F) = p.asIdeal := congrArg HeightOneSpectrum.asIdeal hP
        rw [← heq]
      have hdvd : Ideal.absNorm P.asIdeal ∣ Ideal.absNorm J :=
        Ideal.absNorm_dvd_absNorm_of_le hJ_le
      have hle : Ideal.absNorm P.asIdeal ≤ Ideal.absNorm p.asIdeal ^ 2 := by
        rw [← hJ_norm]; exact Nat.le_of_dvd hJ_pos hdvd
      exact_mod_cast hle
    refine ⟨hmem_S, ?_⟩
    have hcard_eq_over : S.card = Nat.card (Ideal.primesOver p.asIdeal (𝓞 K)) := by
      let e : {P : HeightOneSpectrum (𝓞 K) // P ∈ S} ≃ Ideal.primesOver p.asIdeal (𝓞 K) :=
        { toFun := fun ⟨P, hP⟩ =>
            ⟨P.asIdeal, P.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal (Finset.mem_filter.mp hP).2).symm⟩⟩
          invFun := fun ⟨Q, hQ_prime, hQ_over⟩ =>
            let hQ_ne : Q ≠ ⊥ := fun h0 => p.ne_bot (by
              have h1 : p.asIdeal = Q.under (𝓞 F) := hQ_over.over
              rw [h1, h0]
              ext x
              simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot]
              exact ⟨fun h => algebraMap_ringOfIntegers_injective F K (by simpa using h),
                     fun h => by rw [h, map_zero]⟩)
            let P : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ_prime, hQ_ne⟩
            have hP_under : underRing F K P = p := HeightOneSpectrum.ext hQ_over.over.symm
            ⟨P, hmem_S P hP_under⟩
          left_inv := fun ⟨P, _⟩ => Subtype.ext (HeightOneSpectrum.ext rfl)
          right_inv := fun ⟨Q, _, _⟩ => Subtype.ext rfl }
      rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr e
    have hS_dvd : ∀ P ∈ S, P.asIdeal ∣ J := by
      intro P hP
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap]
      have heq : P.asIdeal.under (𝓞 F) = p.asIdeal :=
        congrArg HeightOneSpectrum.asIdeal (Finset.mem_filter.mp hP).2
      rw [← heq]
    have hprod_dvd : (∏ P ∈ S, P.asIdeal) ∣ J := prod_prime_dvd_of_forall_dvd K S J hS_dvd
    have hprod_norm_dvd : ∏ P ∈ S, Ideal.absNorm P.asIdeal ∣ Ideal.absNorm p.asIdeal ^ 2 := by
      rw [← map_prod, ← hJ_norm]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hprod_dvd)
    have hprod_norm_le : ∏ P ∈ S, Ideal.absNorm P.asIdeal ≤ Ideal.absNorm p.asIdeal ^ 2 :=
      Nat.le_of_dvd (Nat.pow_pos (by omega)) hprod_norm_dvd
    have hP_ge_p : ∀ P ∈ S, Ideal.absNorm p.asIdeal ≤ Ideal.absNorm P.asIdeal := by
      intro P hP
      obtain ⟨d, hd1, hPd⟩ := absNorm_eq_under_pow_rel F K P
      rw [(Finset.mem_filter.mp hP).2] at hPd
      rw [hPd]
      exact Nat.le_self_pow (by omega) _
    have hcard_le2 : S.card ≤ 2 := by
      have h1 : Ideal.absNorm p.asIdeal ^ S.card ≤ ∏ P ∈ S, Ideal.absNorm P.asIdeal := by
        calc Ideal.absNorm p.asIdeal ^ S.card = ∏ _P ∈ S, Ideal.absNorm p.asIdeal := by
              rw [Finset.prod_const]
          _ ≤ ∏ P ∈ S, Ideal.absNorm P.asIdeal := Finset.prod_le_prod' hP_ge_p
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < Ideal.absNorm p.asIdeal)).mp
        (le_trans h1 hprod_norm_le)
    have hS_nonempty : S.Nonempty := by
      have hJ_ne_top : J ≠ ⊤ := by
        intro htop
        rw [htop, ← Ideal.one_eq_top, map_one] at hJ_norm
        nlinarith
      obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJ_ne_top
      have hJ_ne_bot : J ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by omega)
      have hM_ne_bot : M ≠ ⊥ := fun h => hJ_ne_bot (le_bot_iff.mp (h ▸ hJM))
      let P : HeightOneSpectrum (𝓞 K) := ⟨M, hMmax.isPrime, hM_ne_bot⟩
      have hp_le : p.asIdeal ≤ P.asIdeal.under (𝓞 F) := Ideal.map_le_iff_le_comap.mp hJM
      have hp_max : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
      have hunder_eq : p.asIdeal = P.asIdeal.under (𝓞 F) :=
        hp_max.eq_of_le (Ideal.IsPrime.under (𝓞 F) P.asIdeal).ne_top hp_le
      exact ⟨P, hmem_S P (HeightOneSpectrum.ext hunder_eq.symm)⟩
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr hS_nonempty
    by_cases hcard2 : S.card = 2
    · left
      refine ⟨by unfold IsSplitPrime; rw [← hcard_eq_over, hcard2], hcard2, ?_⟩
      obtain ⟨P₁, P₂, hne, hS_eq⟩ := Finset.card_eq_two.mp hcard2
      rw [hS_eq] at hprod_norm_le hP_ge_p
      rw [Finset.prod_pair hne] at hprod_norm_le
      have h1 := hP_ge_p P₁ (Finset.mem_insert_self P₁ {P₂})
      have h2 := hP_ge_p P₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self P₂))
      have heq1 : Ideal.absNorm P₁.asIdeal = Ideal.absNorm p.asIdeal := by nlinarith
      have heq2 : Ideal.absNorm P₂.asIdeal = Ideal.absNorm p.asIdeal := by nlinarith
      intro P hP
      rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl
      · exact heq1
      · exact heq2
    · right
      have hcard1 : S.card = 1 := by omega
      have hnsplit : ¬ IsSplitPrime F K p := by
        unfold IsSplitPrime; rw [← hcard_eq_over, hcard1]; omega
      obtain ⟨P, hS_eq⟩ := Finset.card_eq_one.mp hcard1
      have hP_mem : P ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self P
      have hP_under : underRing F K P = p := (Finset.mem_filter.mp hP_mem).2
      obtain ⟨d, hd1, hPd⟩ := absNorm_eq_under_pow_rel F K P
      rw [hP_under] at hPd
      rw [hS_eq, Finset.prod_singleton, hPd] at hprod_norm_le
      have hd_le2 : d ≤ 2 :=
        (Nat.pow_le_pow_iff_right (by omega : 1 < Ideal.absNorm p.asIdeal)).mp hprod_norm_le
      by_cases hd2 : d = 2
      · refine ⟨hnsplit, hcard1, fun Q hQ => ?_⟩
        rw [hS_eq, Finset.mem_singleton] at hQ
        rw [hQ, hPd, hd2]
      · exfalso
        have hd1' : d = 1 := by omega
        have hP_norm_eq : Ideal.absNorm P.asIdeal = Ideal.absNorm p.asIdeal := by
          rw [hPd, hd1', pow_one]
        have hJ_eq_P2 : J = P.asIdeal ^ 2 := by
          obtain ⟨L, hJL⟩ := hS_dvd P hP_mem
          have hL_norm : Ideal.absNorm L = Ideal.absNorm p.asIdeal := by
            have h := hJ_norm
            rw [hJL, map_mul, hP_norm_eq, sq] at h
            exact Nat.eq_of_mul_eq_mul_left (by omega) h
          have hL_ne_top : L ≠ ⊤ := by
            intro htop
            rw [htop, ← Ideal.one_eq_top, map_one] at hL_norm
            omega
          obtain ⟨M, hMmax, hLM⟩ := Ideal.exists_le_maximal L hL_ne_top
          have hL_ne_bot : L ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr (by omega)
          have hM_ne_bot : M ≠ ⊥ := fun h => hL_ne_bot (le_bot_iff.mp (h ▸ hLM))
          let Q : HeightOneSpectrum (𝓞 K) := ⟨M, hMmax.isPrime, hM_ne_bot⟩
          have hJL_le : J ≤ L := Ideal.dvd_iff_le.mp ⟨P.asIdeal, by rw [hJL, mul_comm]⟩
          have hJM : J ≤ M := le_trans hJL_le hLM
          have hp_le : p.asIdeal ≤ Q.asIdeal.under (𝓞 F) := Ideal.map_le_iff_le_comap.mp hJM
          have hp_max : p.asIdeal.IsMaximal := Ring.DimensionLEOne.maximalOfPrime p.ne_bot p.isPrime
          have hQ_under : underRing F K Q = p :=
            HeightOneSpectrum.ext (hp_max.eq_of_le (Ideal.IsPrime.under (𝓞 F) Q.asIdeal).ne_top hp_le).symm
          have hQ_mem : Q ∈ S := hmem_S Q hQ_under
          rw [hS_eq, Finset.mem_singleton] at hQ_mem
          have hLP : L ≤ P.asIdeal := by
            have hMP : M = P.asIdeal := congrArg HeightOneSpectrum.asIdeal hQ_mem
            rwa [hMP] at hLM
          obtain ⟨L', hLL'⟩ := Ideal.dvd_iff_le.mpr hLP
          have hL'_norm : Ideal.absNorm L' = 1 := by
            have h := hL_norm
            rw [hLL', map_mul, hP_norm_eq] at h
            nlinarith
          have hL'_top : L' = ⊤ := ideal_eq_top_of_absNorm_eq_one K hL'_norm
          rw [hJL, hLL', hL'_top, ← Ideal.one_eq_top, mul_one, sq]
        have h2δ_mem : (2 : 𝓞 F) * δ ∈ p.asIdeal := by
          have hnorm' : Ideal.absNorm P.asIdeal = Ideal.absNorm (underRing F K P).asIdeal := by
            rw [hP_under, hP_norm_eq]
          have hram' : (underRing F K P).asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) = P.asIdeal ^ 2 := by
            rw [hP_under]; exact hJ_eq_P2
          have h := not_ramified_of_not_mem_two_mul_delta F K hω_sq hσ_F hσ_ω P hnorm' hram'
          rwa [hP_under] at h
        exact hnot h2δ_mem
  refine ⟨B₀ + ((TauCeti.primesLE K (M_ram_K : ℝ)).card : ℝ) +
      2 * ((TauCeti.primesLE F (M_ram : ℝ)).card : ℝ), fun y hy => ?_⟩
  have hmaps : ∀ P ∈ TauCeti.primesLE K y, underRing F K P ∈ TauCeti.primesLE F y := by
    intro P hP
    rw [mem_primesLE_iff] at hP ⊢
    obtain ⟨d, hd1, hPd⟩ := absNorm_eq_under_pow_rel F K P
    have hle : Ideal.absNorm (underRing F K P).asIdeal ≤ Ideal.absNorm P.asIdeal := by
      rw [hPd]; exact Nat.le_self_pow (by omega) _
    exact le_trans (by exact_mod_cast hle) hP
  have hfib :
      ∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
        ∑ p ∈ TauCeti.primesLE F y,
          ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps]
  set Good := (TauCeti.primesLE F y).filter (fun p => (2 : 𝓞 F) * δ ∉ p.asIdeal)
  set Bad := (TauCeti.primesLE F y).filter (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal)
  have hsplit_K :
      ∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
        (∑ p ∈ Bad, ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹) +
        (∑ p ∈ Good, ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹) := by
    rw [hfib]
    exact (Finset.sum_filter_add_sum_filter_not (TauCeti.primesLE F y)
      (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal) _).symm
  have hsplit_F :
      ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K), (Ideal.absNorm p.asIdeal : ℝ)⁻¹ =
        (∑ p ∈ ((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
            (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal), (Ideal.absNorm p.asIdeal : ℝ)⁻¹) +
        (∑ p ∈ Good.filter (IsSplitPrime F K), (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not
      ((TauCeti.primesLE F y).filter (IsSplitPrime F K))
      (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal) (fun p => (Ideal.absNorm p.asIdeal : ℝ)⁻¹)).symm
    have hset : ((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
        (fun p => (2 : 𝓞 F) * δ ∉ p.asIdeal) = Good.filter (IsSplitPrime F K) := by
      ext p
      simp only [Good, Finset.mem_filter]
      tauto
    rw [h1, hset]
  have hgood_split :
      ∑ p ∈ Good.filter (IsSplitPrime F K),
          ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
        2 * ∑ p ∈ Good.filter (IsSplitPrime F K), (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hp_good := Finset.mem_filter.mp hp.1
    obtain ⟨hmem_S, hcases⟩ := hdichot p hp_good.2
    rcases hcases with ⟨_, hcard2, hnorm_eq⟩ | ⟨hns, _, _⟩
    · have hfilt_eq :
          (TauCeti.primesLE K y).filter (fun P => underRing F K P = p) =
            (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
              (fun P => underRing F K P = p) := by
        ext P
        simp only [Finset.mem_filter, mem_primesLE_iff]
        constructor
        · rintro ⟨_, hunder⟩
          have hmem := hmem_S P hunder
          rw [Finset.mem_filter, mem_primesLE_iff] at hmem
          exact hmem
        · rintro ⟨hle, hunder⟩
          have hmem : P ∈ (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
              (fun P => underRing F K P = p) :=
            Finset.mem_filter.mpr ⟨(mem_primesLE_iff K).mpr hle, hunder⟩
          rw [hnorm_eq P hmem]
          exact ⟨(mem_primesLE_iff F).mp hp_good.1, hunder⟩
      rw [hfilt_eq]
      have hterm :
          ∑ P ∈ (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
              (fun P => underRing F K P = p), (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
            ∑ _P ∈ (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
              (fun P => underRing F K P = p), (Ideal.absNorm p.asIdeal : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun P hP => by rw [hnorm_eq P hP]
      rw [hterm, Finset.sum_const, hcard2, nsmul_eq_mul]
      norm_num
    · exact absurd hp.2 hns
  have hgood_inert_nn :
      0 ≤ ∑ p ∈ Good.filter (fun p => ¬ IsSplitPrime F K p),
            ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
              (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hgood_inert_le :
      ∑ p ∈ Good.filter (fun p => ¬ IsSplitPrime F K p),
          ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ B₀ := by
    have hterm_le :
        ∀ p ∈ Good.filter (fun p => ¬ IsSplitPrime F K p),
          ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
              (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤ ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_good := Finset.mem_filter.mp hp.1
      obtain ⟨hmem_S, hcases⟩ := hdichot p hp_good.2
      rcases hcases with ⟨hs, _, _⟩ | ⟨_, hcard1, hnorm_sq⟩
      · exact absurd hs hp.2
      · have hsub : (TauCeti.primesLE K y).filter (fun P => underRing F K P = p) ⊆
            (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
              (fun P => underRing F K P = p) := fun P hP => hmem_S P (Finset.mem_filter.mp hP).2
        calc ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
                (Ideal.absNorm P.asIdeal : ℝ)⁻¹
            ≤ ∑ P ∈ (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
                (fun P => underRing F K P = p), (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ∑ _P ∈ (TauCeti.primesLE K ((Ideal.absNorm p.asIdeal ^ 2 : ℕ) : ℝ)).filter
                (fun P => underRing F K P = p), ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ :=
              Finset.sum_congr rfl fun P hP => by rw [hnorm_sq P hP, Nat.cast_pow]
          _ = ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_const, hcard1, one_smul]
    have hsub_F : Good.filter (fun p => ¬ IsSplitPrime F K p) ⊆ TauCeti.primesLE F y :=
      fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    calc ∑ p ∈ Good.filter (fun p => ¬ IsSplitPrime F K p),
            ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
              (Ideal.absNorm P.asIdeal : ℝ)⁻¹
        ≤ ∑ p ∈ Good.filter (fun p => ¬ IsSplitPrime F K p),
            ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm_le
      _ ≤ ∑ p ∈ TauCeti.primesLE F y, ((Ideal.absNorm p.asIdeal : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_F fun _ _ _ => by positivity
      _ ≤ B₀ := hB₀_bound y (by linarith)
  have hbad_K_nn :
      0 ≤ ∑ p ∈ Bad, ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hbad_K_le :
      ∑ p ∈ Bad, ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
          (Ideal.absNorm P.asIdeal : ℝ)⁻¹ ≤
        ((TauCeti.primesLE K (M_ram_K : ℝ)).card : ℝ) := by
    have hfib_bad :
        ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => (2 : 𝓞 F) * δ ∈ (underRing F K P).asIdeal),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
          ∑ p ∈ Bad, ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹ := by
      have hmaps_bad : ∀ P ∈ (TauCeti.primesLE K y).filter
          (fun P => (2 : 𝓞 F) * δ ∈ (underRing F K P).asIdeal),
          underRing F K P ∈ Bad := by
        intro P hP
        rw [Finset.mem_filter] at hP ⊢
        exact ⟨hmaps P hP.1, hP.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_bad]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext P
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hPy, _⟩, hunder⟩; exact ⟨hPy, hunder⟩
      · rintro ⟨hPy, hunder⟩; exact ⟨⟨hPy, hunder ▸ hp.2⟩, hunder⟩
    rw [← hfib_bad]
    have hsub_K : (TauCeti.primesLE K y).filter
        (fun P => (2 : 𝓞 F) * δ ∈ (underRing F K P).asIdeal) ⊆
        TauCeti.primesLE K (M_ram_K : ℝ) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [mem_primesLE_iff]
      have hmem_P : algebraMap (𝓞 F) (𝓞 K) ((2 : 𝓞 F) * δ) ∈ P.asIdeal := hP.2
      have hspan_le : Ideal.span {algebraMap (𝓞 F) (𝓞 K) ((2 : 𝓞 F) * δ)} ≤ P.asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact hmem_P
      have hdvd : Ideal.absNorm P.asIdeal ∣ M_ram_K := Ideal.absNorm_dvd_absNorm_of_le hspan_le
      exact_mod_cast Nat.le_of_dvd hM_ram_K_pos hdvd
    calc ∑ P ∈ (TauCeti.primesLE K y).filter
            (fun P => (2 : 𝓞 F) * δ ∈ (underRing F K P).asIdeal),
            (Ideal.absNorm P.asIdeal : ℝ)⁻¹
        ≤ ∑ _P ∈ (TauCeti.primesLE K y).filter
            (fun P => (2 : 𝓞 F) * δ ∈ (underRing F K P).asIdeal), (1 : ℝ) := by
          refine Finset.sum_le_sum fun P _ => ?_
          have hP2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := absNorm_real_ge_two K P
          rw [inv_le_one_iff₀]; right; linarith
      _ = (((TauCeti.primesLE K y).filter
            (fun P => (2 : 𝓞 F) * δ ∈ (underRing F K P).asIdeal)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((TauCeti.primesLE K (M_ram_K : ℝ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_K
  have hbad_F_nn :
      0 ≤ ∑ p ∈ ((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
            (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal), (Ideal.absNorm p.asIdeal : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hbad_F_le :
      ∑ p ∈ ((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
          (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal), (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
        ((TauCeti.primesLE F (M_ram : ℝ)).card : ℝ) := by
    have hsub_F : ((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
        (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal) ⊆ TauCeti.primesLE F (M_ram : ℝ) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [mem_primesLE_iff]
      have hspan_le : Ideal.span {(2 : 𝓞 F) * δ} ≤ p.asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact hp.2
      have hdvd : Ideal.absNorm p.asIdeal ∣ M_ram := Ideal.absNorm_dvd_absNorm_of_le hspan_le
      exact_mod_cast Nat.le_of_dvd hM_ram_pos hdvd
    calc ∑ p ∈ ((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
            (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal), (Ideal.absNorm p.asIdeal : ℝ)⁻¹
        ≤ ∑ _p ∈ ((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
            (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hp2 : (2 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := absNorm_real_ge_two F p
          rw [inv_le_one_iff₀]; right; linarith
      _ = ((((TauCeti.primesLE F y).filter (IsSplitPrime F K)).filter
            (fun p => (2 : 𝓞 F) * δ ∈ p.asIdeal)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((TauCeti.primesLE F (M_ram : ℝ)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_F
  have hgood_decomp :
      ∑ p ∈ Good, ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
          (Ideal.absNorm P.asIdeal : ℝ)⁻¹ =
        (∑ p ∈ Good.filter (IsSplitPrime F K),
            ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
              (Ideal.absNorm P.asIdeal : ℝ)⁻¹) +
        (∑ p ∈ Good.filter (fun p => ¬ IsSplitPrime F K p),
            ∑ P ∈ (TauCeti.primesLE K y).filter (fun P => underRing F K P = p),
              (Ideal.absNorm P.asIdeal : ℝ)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not Good (IsSplitPrime F K) _).symm
  rw [hsplit_K, hsplit_F, hgood_decomp, hgood_split]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Mertens' theorem for split primes in a quadratic extension `K/F` (`[K : F] = 2`):
`∑_{p split, N(p) ≤ y} 1 / N(p) = (1/2) log (log y) + O_{F,K}(1)` uniformly for `y ≥ 3`. -/
theorem mertens_split_primes_quad (F K : Type*) [Field F] [Field K] [Algebra F K]
    [NumberField F] [NumberField K] (hdeg : Module.finrank F K = 2) :
    ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
      |∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
          (Ideal.absNorm p.asIdeal : ℝ)⁻¹ -
        (1 / 2 : ℝ) * Real.log (Real.log y)| ≤ C := by
  obtain ⟨M, C₁, hM⟩ := mertens_second_numberField K
  obtain ⟨D, hD⟩ := sum_inv_primesLE_sub_two_mul_split_le F K hdeg
  refine ⟨(|C₁| / Real.log 3 + |M| + D) / 2, fun y hy => ?_⟩
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogy : Real.log 3 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlog3 hlogy
  have hm := hM y hy2
  have hd := hD y hy
  have hC1_div : C₁ / Real.log y ≤ |C₁| / Real.log 3 := by
    rw [div_le_iff₀ hlogy_pos]
    have h3 : |C₁| / Real.log 3 * Real.log 3 = |C₁| := div_mul_cancel₀ _ (ne_of_gt hlog3)
    have h4 : 0 ≤ |C₁| / Real.log 3 := div_nonneg (abs_nonneg C₁) hlog3.le
    nlinarith [le_abs_self C₁]
  have h2 :
      |2 * ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ -
          Real.log (Real.log y)| ≤ |C₁| / Real.log 3 + |M| + D := by
    have hsplit :
        2 * ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ - Real.log (Real.log y) =
          ((∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ -
              Real.log (Real.log y) - M) + M) +
          -(∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ -
            2 * ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
              (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by ring
    rw [hsplit]
    have h1 := abs_add_le
      ((∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ -
          Real.log (Real.log y) - M) + M)
      (-(∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ -
        2 * ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
          (Ideal.absNorm p.asIdeal : ℝ)⁻¹))
    rw [abs_neg] at h1
    have h1' := abs_add_le
      (∑ P ∈ TauCeti.primesLE K y, (Ideal.absNorm P.asIdeal : ℝ)⁻¹ -
        Real.log (Real.log y) - M) M
    linarith
  have hmul :
      |2 * (∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ -
          (1 / 2 : ℝ) * Real.log (Real.log y))| =
      2 * |∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ -
          (1 / 2 : ℝ) * Real.log (Real.log y)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have heq :
      2 * (∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ -
          (1 / 2 : ℝ) * Real.log (Real.log y)) =
      2 * ∑ p ∈ (TauCeti.primesLE F y).filter (IsSplitPrime F K),
            (Ideal.absNorm p.asIdeal : ℝ)⁻¹ -
          Real.log (Real.log y) := by ring
  rw [heq] at hmul
  linarith

end

end PlanarDistinctDistances
