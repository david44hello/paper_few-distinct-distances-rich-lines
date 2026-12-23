-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Proofs.Thm56Setup
public import PlanarDistinctDistances.Proofs.Thm56BlockSieve
public import PlanarDistinctDistances.Proofs.Thm56Overlap

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5.6 Step 1 — Split-Prime Residue Recovery, `k`-th Moment, & Overlap Exponential Bound

Proves Step 1 (`eq:cover-overlap`) of Theorem 5.6:
Given a set `Z` of `≥ √n / X^4` pins with common denominator `Q₀ < 2 X`, `Q₀ * H(z) < 2 X`,
and injective projection `π ∈ {coord₁ ω, coord₂ ω}` on `Z`, choosing at each split prime `p ∈ T`
(`X^δ < N(p) ≤ n^η`, `p ∤ Q₀`) the less frequent side among `(resSide0, resSide1)` yields
`E_{z,z' ∈ Z} [exp(2 ∑_{p ∈ T} I_p(z, z') / N(p))] ≤ 1 + ε'`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors Classical
open NumberField IsDedekindDomain

namespace PlanarDistinctDistances

noncomputable section

/-! ### Elementary real and combinatorial helpers -/

private lemma nat_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma bernoulli_pow_ge (α : ℝ) (hα : 1 ≤ α) (m : ℕ) :
    1 + (m : ℝ) * (α - 1) ≤ α ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : (1 + (k : ℝ) * (α - 1)) * α ≤ α ^ k * α :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hdiff : (1 + (k : ℝ) * (α - 1)) * α =
        1 + ((k : ℝ) + 1) * (α - 1) + (k : ℝ) * (α - 1) ^ 2 := by ring
    have hsq : 0 ≤ (k : ℝ) * (α - 1) ^ 2 := mul_nonneg hk0 (sq_nonneg (α - 1))
    linarith

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma single_le_prod_ge_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) :
    f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 1 ≤ ∏ i ∈ s.erase a, f i :=
    one_le_prod_real (s.erase a) f fun i hi => hf i (Finset.mem_of_mem_erase hi)
  have hfa : 1 ≤ f a := hf a ha
  nlinarith

private lemma pow_le_one_real {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) : a ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [pow_nonneg ha0 k]

private lemma pow_le_pow_of_le_one_real {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : ℕ}
    (h : m ≤ n) : a ^ n ≤ a ^ m := by
  rw [show n = m + (n - m) by omega, pow_add]
  have hle1 : a ^ (n - m) ≤ 1 := pow_le_one_real ha0 ha1 (n - m)
  simpa using mul_le_mul_of_nonneg_left hle1 (pow_nonneg ha0 m)

private lemma one_le_pow_real {a : ℝ} (ha1 : 1 ≤ a) (k : ℕ) : 1 ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith

private lemma pow_le_pow_of_one_le_real {a : ℝ} (ha1 : 1 ≤ a) {m n : ℕ}
    (h : m ≤ n) : a ^ m ≤ a ^ n := by
  rw [show n = m + (n - m) by omega, pow_add]
  have h1 : 1 ≤ a ^ (n - m) := one_le_pow_real ha1 (n - m)
  have h0 : 0 ≤ a ^ m := pow_nonneg (by linarith) m
  nlinarith

private lemma pow_lt_pow_real {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    a ^ k < b ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa using hab
    | succ m =>
      rw [pow_succ a (m + 1), pow_succ b (m + 1)]
      have hih : a ^ (m + 1) < b ^ (m + 1) := ih (by omega)
      have hb_pow : 0 < b ^ (m + 1) := pow_pos (by linarith) _
      calc a ^ (m + 1) * a
          ≤ b ^ (m + 1) * a := mul_le_mul_of_nonneg_right hih.le ha
        _ < b ^ (m + 1) * b := mul_lt_mul_of_pos_left hab hb_pow

private lemma le_of_pow_le_pow_real {a b : ℝ} (hb : 0 ≤ b) {k : ℕ} (hk : 1 ≤ k)
    (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push_neg at hlt
  linarith [pow_lt_pow_real hb hlt hk]

private def divInt (z : ℤ) (q : ℕ) : ℤ :=
  match z with
  | Int.ofNat n => ((n / q : ℕ) : ℤ)
  | Int.negSucc n =>
    if (n + 1) % q = 0 then -(((n + 1) / q : ℕ) : ℤ)
    else -((((n + 1) / q + 1 : ℕ) : ℤ))

private def modNat (z : ℤ) (q : ℕ) : ℕ :=
  match z with
  | Int.ofNat n => n % q
  | Int.negSucc n =>
    if (n + 1) % q = 0 then 0
    else q - (n + 1) % q

private lemma modNat_lt (z : ℤ) (q : ℕ) (hq : 0 < q) : modNat z q < q := by
  cases z with
  | ofNat n => exact Nat.mod_lt n hq
  | negSucc n =>
    simp only [modNat]
    split_ifs with h
    · exact hq
    · have hlt := Nat.mod_lt (n + 1) hq
      omega

private lemma divInt_add_modNat (z : ℤ) (q : ℕ) (hq : 0 < q) :
    (q : ℤ) * divInt z q + (modNat z q : ℤ) = z := by
  cases z with
  | ofNat n =>
    simp only [divInt, modNat, Int.ofNat_eq_natCast]
    exact_mod_cast Nat.div_add_mod n q
  | negSucc n =>
    simp only [divInt, modNat]
    have hdm : q * ((n + 1) / q) + (n + 1) % q = n + 1 := Nat.div_add_mod (n + 1) q
    have hlt : (n + 1) % q < q := Nat.mod_lt (n + 1) hq
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg]
    split_ifs with h
    · have hdm' : (q : ℤ) * (((n + 1) / q : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
        exact_mod_cast (show q * ((n + 1) / q) = n + 1 by omega)
      push_cast at hdm' ⊢
      linear_combination -hdm'
    · have hdm' : (q : ℤ) * (((n + 1) / q : ℕ) : ℤ) + (((n + 1) % q : ℕ) : ℤ) =
          ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hdm
      have hsub : ((q - (n + 1) % q : ℕ) : ℤ) = (q : ℤ) - (((n + 1) % q : ℕ) : ℤ) :=
        Nat.cast_sub (le_of_lt hlt)
      rw [hsub]
      push_cast at hdm' ⊢
      linear_combination -hdm'

private lemma sum_range_geom_le (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    ∑ j ∈ Finset.range N, r ^ j ≤ 2 * (1 - r ^ N) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : 0 ≤ r ^ k := pow_nonneg hr0 k
    nlinarith

private lemma sum_fin_geom_le_two (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (N : ℕ) :
    ∑ j : Fin N, r ^ ((j : ℕ) + 1) ≤ 2 * r := by
  have h1 : ∑ j : Fin N, r ^ ((j : ℕ) + 1) = r * ∑ j ∈ Finset.range N, r ^ j := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
  rw [h1]
  have h2 := sum_range_geom_le r hr0 hr N
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  nlinarith

private lemma prod_one_add_eq_sum_powerset {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (u : ι → ℝ) :
    ∏ i ∈ I, (1 + u i) = ∑ S ∈ I.powerset, ∏ i ∈ S, u i := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
      exact ha ((Finset.mem_powerset.mp hT1) (Finset.mem_insert_self a S))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ι)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have ha₁ : a ∉ S₁ := fun h => ha ((Finset.mem_powerset.mp (Finset.mem_coe.mp hS₁)) h)
      have ha₂ : a ∉ S₂ := fun h => ha ((Finset.mem_powerset.mp (Finset.mem_coe.mp hS₂)) h)
      ext x
      constructor
      · intro hx
        have hmem : x ∈ insert a S₂ := heq ▸ Finset.mem_insert_of_mem hx
        rcases Finset.mem_insert.mp hmem with rfl | hx2
        · exact (ha₁ hx).elim
        · exact hx2
      · intro hx
        have hmem : x ∈ insert a S₁ := heq.symm ▸ Finset.mem_insert_of_mem hx
        rcases Finset.mem_insert.mp hmem with rfl | hx1
        · exact (ha₂ hx).elim
        · exact hx1
    rw [Finset.sum_image hinj]
    have himg : ∑ S ∈ s.powerset, ∏ i ∈ insert a S, u i =
        u a * ∑ S ∈ s.powerset, ∏ i ∈ S, u i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have haS : a ∉ S := fun h => ha ((Finset.mem_powerset.mp hS) h)
      rw [Finset.prod_insert haS]
    rw [himg]
    ring

private lemma sum_pow_eq_sum_piFinset {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℝ) (k : ℕ) :
    (∑ a ∈ s, g a) ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => s), ∏ i : Fin k, g (f i) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have h1 : ∑ f ∈ Fintype.piFinset (fun _ : Fin 0 => s), (∏ i : Fin 0, g (f i)) =
        ∑ _f ∈ Fintype.piFinset (fun _ : Fin 0 => s), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun _ _ => Finset.prod_empty
    rw [h1, Finset.sum_const, Fintype.card_piFinset]
    simp
  | succ k ih =>
    rw [pow_succ', ih, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij (fun p : α × (Fin k → α) => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hp.1
      · intro j; simpa using hp.2 j
    · intro p₁ _ p₂ _ heq
      ext
      · simpa using congrFun heq 0
      · rename_i j
        simpa using congrFun heq j.succ
    · intro f hf
      simp only [Finset.mem_coe, Fintype.mem_piFinset] at hf
      refine ⟨(f 0, fun j => f j.succ), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨hf 0, fun j => hf j.succ⟩
      · funext i
        refine Fin.cases rfl (fun _ => rfl) i
    · intro p _
      rw [Fin.prod_univ_succ]
      simp

private lemma card_image_le_card_image_of_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) :
    (s.image f).card ≤ (s.image g).card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  · let ψ : γ → β := fun c => if hc : ∃ a ∈ s, g a = c then f hc.choose else f a₀
    have hsub : s.image f ⊆ (s.image g).image ψ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨g a, Finset.mem_image_of_mem g ha, ?_⟩
      have hex : ∃ b ∈ s, g b = g a := ⟨a, ha, rfl⟩
      simp only [ψ, dif_pos hex]
      exact h hex.choose hex.choose_spec.1 a ha hex.choose_spec.2
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma prod_ite_one_zero {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∏ i ∈ s, if P i then (1 : ℝ) else 0) = if ∀ i ∈ s, P i then 1 else 0 := by
  by_cases h : ∀ i ∈ s, P i
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i hi => if_pos (h i hi)
  · rw [if_neg h]
    push_neg at h
    rcases h with ⟨i, hi, hni⟩
    exact Finset.prod_eq_zero hi (if_neg hni)

private lemma sum_ite_one_zero {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∑ i ∈ s, if P i then (1 : ℝ) else 0) = ((s.filter P).card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma prod_le_prod_image_mul_inv_pow {α : Type*} [DecidableEq α]
    (k : ℕ) (f : Fin k → α) (u : α → ℝ) (Y : ℝ) (hY : 0 < Y)
    (hu0 : ∀ i : Fin k, 0 ≤ u (f i)) (huY : ∀ i : Fin k, u (f i) ≤ Y⁻¹) :
    (∏ i : Fin k, u (f i)) ≤
      (∏ a ∈ Finset.univ.image f, u a) * (Y⁻¹) ^ (k - (Finset.univ.image f).card) := by
  set S : Finset α := Finset.univ.image f
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)), f i ∈ S :=
    fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) hmaps]
  have hfib_le : ∀ a ∈ S,
      (∏ i ∈ Finset.univ.filter (fun i : Fin k => f i = a), u (f i)) ≤
        u a * (Y⁻¹) ^ ((Finset.univ.filter (fun i : Fin k => f i = a)).card - 1) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i₀, _, rfl⟩
    set Fa := Finset.univ.filter (fun i : Fin k => f i = f i₀)
    have hcard_pos : 1 ≤ Fa.card := by
      have : i₀ ∈ Fa := by simp [Fa]
      exact Finset.one_le_card.mpr ⟨i₀, this⟩
    have hprod_eq : ∏ i ∈ Fa, u (f i) = (u (f i₀)) ^ Fa.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hprod_eq]
    have hpow_split : (u (f i₀)) ^ Fa.card = u (f i₀) * (u (f i₀)) ^ (Fa.card - 1) := by
      conv_lhs => rw [show Fa.card = (Fa.card - 1) + 1 by omega]
      rw [pow_succ']
    rw [hpow_split]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu0 i₀) (huY i₀) _) (hu0 i₀)
  have hnonneg : ∀ a ∈ S,
      0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin k => f i = a), u (f i) := by
    intro a _
    exact Finset.prod_nonneg fun i _ => hu0 i
  calc ∏ a ∈ S, ∏ i ∈ Finset.univ.filter (fun i : Fin k => f i = a), u (f i)
      ≤ ∏ a ∈ S, (u a * (Y⁻¹) ^ ((Finset.univ.filter (fun i : Fin k => f i = a)).card - 1)) :=
        prod_le_prod_nonneg S _ _ hnonneg hfib_le
    _ = (∏ a ∈ S, u a) *
          (∏ a ∈ S, (Y⁻¹) ^ ((Finset.univ.filter (fun i : Fin k => f i = a)).card - 1)) :=
        Finset.prod_mul_distrib
    _ = (∏ a ∈ S, u a) *
          (Y⁻¹) ^ (∑ a ∈ S, ((Finset.univ.filter (fun i : Fin k => f i = a)).card - 1)) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = (∏ a ∈ S, u a) * (Y⁻¹) ^ (k - S.card) := by
        congr 2
        have hsum_card :
            ∑ a ∈ S, (Finset.univ.filter (fun i : Fin k => f i = a)).card = k := by
          have hc := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := S) hmaps
          simpa using hc.symm
        have hadd :
            (∑ a ∈ S, ((Finset.univ.filter (fun i : Fin k => f i = a)).card - 1)) + S.card =
              ∑ a ∈ S, (Finset.univ.filter (fun i : Fin k => f i = a)).card := by
          have h1 : S.card = ∑ _a ∈ S, (1 : ℕ) := by simp
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          rcases Finset.mem_image.mp ha with ⟨i₀, _, rfl⟩
          have : 1 ≤ (Finset.univ.filter (fun i : Fin k => f i = f i₀)).card :=
            Finset.one_le_card.mpr ⟨i₀, by simp⟩
          omega
        omega

/-! ### Algebraic setup for `K / realSubfield K` -/

private lemma ext_OK {K : IntermediateField ℚ ℂ} {x y : 𝓞 K}
    (h : ((x : K) : ℂ) = ((y : K) : ℂ)) : x = y :=
  Subtype.ext (Subtype.ext h)

private lemma isIntegral_coe_OK (K : IntermediateField ℚ ℂ) (y : 𝓞 K) :
    IsIntegral ℤ ((y : K) : ℂ) :=
  (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).2 y.2

private lemma coord_decomp (ω z : ℂ) (hωim : ω.im ≠ 0) :
    z = (coord₁ ω z : ℂ) + (coord₂ ω z : ℂ) * ω := by
  apply Complex.ext
  · simp only [coord₁, coord₂, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · simp only [coord₁, coord₂, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero, zero_add]
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hωim, mul_one]

private lemma coord_mem_realSubfield (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) (z : ℂ) (hzK : z ∈ K) :
    (coord₁ ω z : ℂ) ∈ realSubfield K ∧ (coord₂ ω z : ℂ) ∈ realSubfield K := by
  have hω_sub_ne : ω - conj ω ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    apply hωim
    linarith
  have hc2_eq : (coord₂ ω z : ℂ) = (z - conj z) / (ω - conj ω) := by
    rw [eq_div_iff hω_sub_ne]
    apply Complex.ext
    · simp only [coord₂, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im]
      ring
    · simp only [coord₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.conj_re, Complex.sub_im, Complex.conj_im]
      have hdiv : z.im / ω.im * ω.im = z.im := by
        rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hωim, mul_one]
      linear_combination 2 * hdiv
  have hc2K : (coord₂ ω z : ℂ) ∈ K := by
    rw [hc2_eq]
    exact K.div_mem (K.sub_mem hzK (hconj z hzK)) (K.sub_mem hωK (hconj ω hωK))
  have hc2F : (coord₂ ω z : ℂ) ∈ realSubfield K := ⟨hc2K, Complex.ofReal_im _⟩
  have hc1_eq : (coord₁ ω z : ℂ) = z - (coord₂ ω z : ℂ) * ω := by
    have hd := coord_decomp ω z hωim
    linear_combination -hd
  have hc1K : (coord₁ ω z : ℂ) ∈ K := by
    rw [hc1_eq]
    exact K.sub_mem hzK (K.mul_mem hc2K hωK)
  exact ⟨⟨hc1K, Complex.ofReal_im _⟩, hc2F⟩

private lemma finrank_K_eq_two_mul (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    Module.finrank ℚ K = 2 * Module.finrank ℚ (realSubfield K) := by
  let e : K ≃ₗ[realSubfield K] (realSubfield K × realSubfield K) :=
    { toFun := fun z => phiCoords K ω (z : ℂ)
      invFun := fun p => ⟨(p.1 : ℂ) + (p.2 : ℂ) * ω, K.add_mem p.1.2.1 (K.mul_mem p.2.2.1 hωK)⟩
      map_add' := fun x y => by
        have hx := coord_mem_realSubfield K hconj ω hωK hωim (x : ℂ) x.2
        have hy := coord_mem_realSubfield K hconj ω hωK hωim (y : ℂ) y.2
        have hxy := coord_mem_realSubfield K hconj ω hωK hωim ((x + y : K) : ℂ) (x + y).2
        have hxy_coe : ((x + y : K) : ℂ) = (x : ℂ) + (y : ℂ) := rfl
        apply Prod.ext
        · apply Subtype.ext
          simp only [phiCoords, dif_pos hx, dif_pos hy, dif_pos hxy, Prod.fst_add]
          change (coord₁ ω ((x + y : K) : ℂ) : ℂ) = (coord₁ ω (x : ℂ) : ℂ) + (coord₁ ω (y : ℂ) : ℂ)
          rw [hxy_coe, ← Complex.ofReal_add]
          congr 1
          simp only [coord₁, coord₂, Complex.add_re, Complex.add_im]
          ring
        · apply Subtype.ext
          simp only [phiCoords, dif_pos hx, dif_pos hy, dif_pos hxy, Prod.snd_add]
          change (coord₂ ω ((x + y : K) : ℂ) : ℂ) = (coord₂ ω (x : ℂ) : ℂ) + (coord₂ ω (y : ℂ) : ℂ)
          rw [hxy_coe, ← Complex.ofReal_add]
          congr 1
          simp only [coord₂, Complex.add_im]
          ring
      map_smul' := fun c x => by
        have hx := coord_mem_realSubfield K hconj ω hωK hωim (x : ℂ) x.2
        have hcx := coord_mem_realSubfield K hconj ω hωK hωim ((c • x : K) : ℂ) (c • x).2
        have hcre : (((c : ℂ).re : ℝ) : ℂ) = (c : ℂ) := by
          apply Complex.ext <;> simp [c.2.2]
        have hcsmul_coe : ((c • x : K) : ℂ) = (c : ℂ) * (x : ℂ) := rfl
        apply Prod.ext
        · apply Subtype.ext
          simp only [phiCoords, dif_pos hx, dif_pos hcx, RingHom.id_apply, Prod.smul_fst]
          change (coord₁ ω ((c • x : K) : ℂ) : ℂ) = (c : ℂ) * (coord₁ ω (x : ℂ) : ℂ)
          rw [hcsmul_coe, ← hcre, ← Complex.ofReal_mul]
          congr 1
          simp only [coord₁, coord₂, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im]
          ring
        · apply Subtype.ext
          simp only [phiCoords, dif_pos hx, dif_pos hcx, RingHom.id_apply, Prod.smul_snd]
          change (coord₂ ω ((c • x : K) : ℂ) : ℂ) = (c : ℂ) * (coord₂ ω (x : ℂ) : ℂ)
          rw [hcsmul_coe, ← hcre, ← Complex.ofReal_mul]
          congr 1
          simp only [coord₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
      left_inv := fun x => by
        have hx := coord_mem_realSubfield K hconj ω hωK hωim (x : ℂ) x.2
        apply Subtype.ext
        simp only [phiCoords, dif_pos hx]
        exact (coord_decomp ω (x : ℂ) hωim).symm
      right_inv := fun p => by
        have hzK : (p.1 : ℂ) + (p.2 : ℂ) * ω ∈ K := K.add_mem p.1.2.1 (K.mul_mem p.2.2.1 hωK)
        have hz := coord_mem_realSubfield K hconj ω hωK hωim _ hzK
        have hp1re : (((p.1 : ℂ).re : ℝ) : ℂ) = (p.1 : ℂ) := by
          apply Complex.ext <;> simp [p.1.2.2]
        have hp2re : (((p.2 : ℂ).re : ℝ) : ℂ) = (p.2 : ℂ) := by
          apply Complex.ext <;> simp [p.2.2.2]
        have hc2 : coord₂ ω ((p.1 : ℂ) + (p.2 : ℂ) * ω) = (p.2 : ℂ).re := by
          simp only [coord₂, Complex.add_im, Complex.mul_im, p.1.2.2, p.2.2.2, zero_mul,
            add_zero, zero_add]
          rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hωim, mul_one]
        have hc1 : coord₁ ω ((p.1 : ℂ) + (p.2 : ℂ) * ω) = (p.1 : ℂ).re := by
          simp only [coord₁, hc2, Complex.add_re, Complex.mul_re, p.2.2.2, zero_mul, sub_zero]
          ring
        apply Prod.ext
        · apply Subtype.ext
          simp only [phiCoords, dif_pos hz]
          change (coord₁ ω ((p.1 : ℂ) + (p.2 : ℂ) * ω) : ℂ) = (p.1 : ℂ)
          rw [hc1, hp1re]
        · apply Subtype.ext
          simp only [phiCoords, dif_pos hz]
          change (coord₂ ω ((p.1 : ℂ) + (p.2 : ℂ) * ω) : ℂ) = (p.2 : ℂ)
          rw [hc2, hp2re] }
  have hfin2 : Module.finrank (realSubfield K) K = 2 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hmul := Module.finrank_mul_finrank ℚ (realSubfield K) K
  rw [hfin2] at hmul
  omega

private lemma algebraMap_OF_OK_coe (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (a : 𝓞 (realSubfield K)) :
    (((algebraMap (𝓞 (realSubfield K)) (𝓞 K) a : 𝓞 K) : K) : ℂ) =
      ((a : realSubfield K) : ℂ) := by
  have h : (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a : K) =
      algebraMap (realSubfield K) K (a : realSubfield K) := by
    change algebraMap (𝓞 K) K (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) =
      algebraMap (realSubfield K) K (algebraMap (𝓞 (realSubfield K)) (realSubfield K) a)
    rw [← IsScalarTower.algebraMap_apply (𝓞 (realSubfield K)) (𝓞 K) K,
        ← IsScalarTower.algebraMap_apply (𝓞 (realSubfield K)) (realSubfield K) K]
  rw [h]
  rfl

private lemma conjInt_algebraMap_OF (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (a : 𝓞 (realSubfield K)) :
    conjInt K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) =
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) a := by
  apply ext_OK
  change ((conjEquiv K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a : K) : K) : ℂ) =
    (((algebraMap (𝓞 (realSubfield K)) (𝓞 K) a : 𝓞 K) : K) : ℂ)
  rw [conjEquiv_coe, algebraMap_OF_OK_coe]
  exact Complex.conj_eq_iff_im.mpr a.1.2.2

private def omegaOK (K : IntermediateField ℚ ℂ) (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) :
    𝓞 K :=
  ⟨⟨ω, hωK⟩, (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).1 hωint⟩

private def omegaDiffSqOF (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) : 𝓞 (realSubfield K) :=
  let δ : 𝓞 K := omegaOK K ω hωK hωint - conjInt K hconj (omegaOK K ω hωK hωint)
  have hval : (((δ ^ 2 : 𝓞 K) : K) : ℂ) = (ω - conj ω) ^ 2 := by
    change ((δ : K) : ℂ) ^ 2 = (ω - conj ω) ^ 2
    have hδ : ((δ : K) : ℂ) = ω - conj ω := by
      change ω - ((conjEquiv K hconj ⟨ω, hωK⟩ : K) : ℂ) = ω - conj ω
      rw [conjEquiv_coe]
    rw [hδ]
  have him : ((((δ ^ 2 : 𝓞 K) : K) : ℂ)).im = 0 := by
    rw [hval]
    simp only [sq, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hF : (((δ ^ 2 : 𝓞 K) : K) : ℂ) ∈ realSubfield K := ⟨(δ ^ 2 : 𝓞 K).1.2, him⟩
  have hintC : IsIntegral ℤ (((δ ^ 2 : 𝓞 K) : K) : ℂ) := isIntegral_coe_OK K (δ ^ 2)
  ⟨⟨_, hF⟩, (isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := ℂ)).1 hintC⟩

private lemma omegaDiffSqOF_ne_zero (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0) :
    omegaDiffSqOF K hconj ω hωK hωint ≠ 0 := by
  intro h
  have hC : ((omegaDiffSqOF K hconj ω hωK hωint : realSubfield K) : ℂ) = 0 := by
    rw [h]; rfl
  have hval : ((omegaDiffSqOF K hconj ω hωK hωint : realSubfield K) : ℂ) = (ω - conj ω) ^ 2 := by
    dsimp only [omegaDiffSqOF]
    change ((omegaOK K ω hωK hωint - conjInt K hconj (omegaOK K ω hωK hωint) : K) : ℂ) ^ 2 = _
    have hδ : ((omegaOK K ω hωK hωint - conjInt K hconj (omegaOK K ω hωK hωint) : K) : ℂ) =
        ω - conj ω := by
      change ω - ((conjEquiv K hconj ⟨ω, hωK⟩ : K) : ℂ) = ω - conj ω
      rw [conjEquiv_coe]
    rw [hδ]
  rw [hval] at hC
  have hre := congrArg Complex.re hC
  simp only [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.zero_re] at hre
  apply hωim
  nlinarith

private lemma algebraMap_omegaDiffSqOF (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) :
    algebraMap (𝓞 (realSubfield K)) (𝓞 K) (omegaDiffSqOF K hconj ω hωK hωint) =
      (omegaOK K ω hωK hωint - conjInt K hconj (omegaOK K ω hωK hωint)) ^ 2 := by
  apply ext_OK
  rw [algebraMap_OF_OK_coe]
  rfl

/-- Every nonzero algebraic integer of `F` divides a positive rational integer in `𝓞 F`. -/
private lemma exists_pos_nat_mul_eq (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (b : 𝓞 (realSubfield K)) (hb : b ≠ 0) :
    ∃ (c : ℕ) (d : 𝓞 (realSubfield K)), 0 < c ∧ b * d = (c : 𝓞 (realSubfield K)) := by
  rcases b.2 with ⟨P, hP_monic, hP_eval⟩
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have heval_O : P.eval₂ (algebraMap ℤ (𝓞 (realSubfield K))) b = 0 := by
    apply Subtype.ext
    change algebraMap (𝓞 (realSubfield K)) (realSubfield K)
      (P.eval₂ (algebraMap ℤ (𝓞 (realSubfield K))) b) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp :
        (algebraMap (𝓞 (realSubfield K)) (realSubfield K)).comp
          (algebraMap ℤ (𝓞 (realSubfield K))) = algebraMap ℤ (realSubfield K) := by
      ext z; simp
    rw [hcomp]
    exact hP_eval
  have hex : ∃ i : ℕ, P.coeff i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP_ne (Polynomial.ext fun i => by simpa using h i)
  let k₀ : ℕ := Nat.find hex
  have hk₀_ne : P.coeff k₀ ≠ 0 := Nat.find_spec hex
  have hk₀_min : ∀ i < k₀, P.coeff i = 0 := fun i hi => by
    by_contra hne
    exact Nat.find_min hex hi hne
  have hk₀_le : k₀ ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hk₀_ne
  rw [Polynomial.eval₂_eq_sum_range] at heval_O
  have hfactor :
      (∑ i ∈ Finset.range (P.natDegree + 1), algebraMap ℤ (𝓞 (realSubfield K)) (P.coeff i) * b ^ i) =
        b ^ k₀ * ∑ i ∈ Finset.range (P.natDegree + 1),
          if k₀ ≤ i then (P.coeff i : 𝓞 (realSubfield K)) * b ^ (i - k₀) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hki : k₀ ≤ i
    · rw [if_pos hki, eq_intCast]
      calc (P.coeff i : 𝓞 (realSubfield K)) * b ^ i
          = (P.coeff i : 𝓞 (realSubfield K)) * (b ^ k₀ * b ^ (i - k₀)) := by
            rw [← pow_add, Nat.add_sub_of_le hki]
        _ = b ^ k₀ * ((P.coeff i : 𝓞 (realSubfield K)) * b ^ (i - k₀)) := by ring
    · rw [if_neg hki, hk₀_min i (by omega), map_zero, zero_mul, mul_zero]
  rw [hfactor] at heval_O
  have hbk_ne : b ^ k₀ ≠ 0 := pow_ne_zero k₀ hb
  have hsum0 :
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (if k₀ ≤ i then (P.coeff i : 𝓞 (realSubfield K)) * b ^ (i - k₀) else 0) = 0 :=
    (mul_eq_zero.mp heval_O).resolve_left hbk_ne
  have hk₀_mem : k₀ ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hk₀_mem] at hsum0
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hsum0
  let rest : 𝓞 (realSubfield K) :=
    ∑ i ∈ (Finset.range (P.natDegree + 1)).erase k₀,
      if k₀ < i then (P.coeff i : 𝓞 (realSubfield K)) * b ^ (i - k₀ - 1) else 0
  have hrest :
      (∑ i ∈ (Finset.range (P.natDegree + 1)).erase k₀,
        if k₀ ≤ i then (P.coeff i : 𝓞 (realSubfield K)) * b ^ (i - k₀) else 0) = b * rest := by
    simp only [rest, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
    by_cases hlt : k₀ < i
    · rw [if_pos (le_of_lt hlt), if_pos hlt]
      have hpow : b ^ (i - k₀) = b * b ^ (i - k₀ - 1) := by
        conv_lhs => rw [show i - k₀ = (i - k₀ - 1) + 1 by omega]
        rw [pow_succ']
      rw [hpow]; ring
    · have hnotle : ¬ k₀ ≤ i := by omega
      rw [if_neg hnotle, if_neg hlt, mul_zero]
  rw [hrest] at hsum0
  have hbd : b * (-rest) = (P.coeff k₀ : 𝓞 (realSubfield K)) := by
    linear_combination -hsum0
  rcases lt_or_gt_of_ne hk₀_ne with hneg | hpos
  · refine ⟨(-P.coeff k₀).toNat, rest, by omega, ?_⟩
    have hcast : (((-P.coeff k₀).toNat : ℕ) : 𝓞 (realSubfield K)) =
        -(P.coeff k₀ : 𝓞 (realSubfield K)) := by
      have h1 : (((-P.coeff k₀).toNat : ℕ) : ℤ) = -P.coeff k₀ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [hcast]
    linear_combination -hbd
  · refine ⟨(P.coeff k₀).toNat, -rest, by omega, ?_⟩
    have hcast : (((P.coeff k₀).toNat : ℕ) : 𝓞 (realSubfield K)) =
        (P.coeff k₀ : 𝓞 (realSubfield K)) := by
      have h1 : (((P.coeff k₀).toNat : ℕ) : ℤ) = P.coeff k₀ := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [hcast]
    exact hbd

private def q0Coord1OF (K : IntermediateField ℚ ℂ) (ω : ℂ) (Q₀ : ℕ) (z : ℂ) :
    𝓞 (realSubfield K) :=
  if h : IsIntegral ℤ ((Q₀ : realSubfield K) * (phiCoords K ω z).1) then
    ⟨(Q₀ : realSubfield K) * (phiCoords K ω z).1, h⟩
  else 0

private def q0Coord2OF (K : IntermediateField ℚ ℂ) (ω : ℂ) (Q₀ : ℕ) (z : ℂ) :
    𝓞 (realSubfield K) :=
  if h : IsIntegral ℤ ((Q₀ : realSubfield K) * (phiCoords K ω z).2) then
    ⟨(Q₀ : realSubfield K) * (phiCoords K ω z).2, h⟩
  else 0

private def piInt (K : IntermediateField ℚ ℂ) (ω : ℂ) (Q₀ : ℕ) (useSecond : Bool) (z : ℂ) :
    𝓞 (realSubfield K) :=
  if useSecond then q0Coord2OF K ω Q₀ z else q0Coord1OF K ω Q₀ z

private lemma q0_mul_coords_integral (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (Q₀ : ℕ) (z : ℂ) (hQ : denomQ K ω z = Q₀) :
    IsIntegral ℤ ((Q₀ : realSubfield K) * (phiCoords K ω z).1) ∧
    IsIntegral ℤ ((Q₀ : realSubfield K) * (phiCoords K ω z).2) := by
  have hmem : (Q₀ : 𝓞 (realSubfield K)) ∈ denomIdealOf K ω z := by
    rw [← hQ]
    exact Ideal.absNorm_mem (denomIdealOf K ω z)
  have h1 : IsIntegral ℤ ((((Q₀ : realSubfield K) * (phiCoords K ω z).1 : realSubfield K) : ℂ)) := by
    simpa [denomIdealOf] using hmem.1
  have h2 : IsIntegral ℤ ((((Q₀ : realSubfield K) * (phiCoords K ω z).2 : realSubfield K) : ℂ)) := by
    simpa [denomIdealOf] using hmem.2
  exact ⟨(isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := ℂ)).1 h1,
         (isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := ℂ)).1 h2⟩

private lemma q0Coord1OF_coe (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (Q₀ : ℕ) (z : ℂ) (hQ : denomQ K ω z = Q₀) :
    (q0Coord1OF K ω Q₀ z : realSubfield K) = (Q₀ : realSubfield K) * (phiCoords K ω z).1 := by
  have hint := (q0_mul_coords_integral K ω Q₀ z hQ).1
  have h : q0Coord1OF K ω Q₀ z = ⟨(Q₀ : realSubfield K) * (phiCoords K ω z).1, hint⟩ := by
    unfold q0Coord1OF
    exact dif_pos hint
  exact congrArg (fun x : 𝓞 (realSubfield K) => (x : realSubfield K)) h

private lemma q0Coord2OF_coe (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (Q₀ : ℕ) (z : ℂ) (hQ : denomQ K ω z = Q₀) :
    (q0Coord2OF K ω Q₀ z : realSubfield K) = (Q₀ : realSubfield K) * (phiCoords K ω z).2 := by
  have hint := (q0_mul_coords_integral K ω Q₀ z hQ).2
  have h : q0Coord2OF K ω Q₀ z = ⟨(Q₀ : realSubfield K) * (phiCoords K ω z).2, hint⟩ := by
    unfold q0Coord2OF
    exact dif_pos hint
  exact congrArg (fun x : 𝓞 (realSubfield K) => (x : realSubfield K)) h

private lemma q0MulOK_eq (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (Q₀ : ℕ) (z : ℂ) (hzK : z ∈ K) (hQ : denomQ K ω z = Q₀) :
    q0MulOK K Q₀ z =
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) (q0Coord1OF K ω Q₀ z) +
        algebraMap (𝓞 (realSubfield K)) (𝓞 K) (q0Coord2OF K ω Q₀ z) *
          omegaOK K ω hωK hωint := by
  let rhs : 𝓞 K :=
    algebraMap (𝓞 (realSubfield K)) (𝓞 K) (q0Coord1OF K ω Q₀ z) +
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) (q0Coord2OF K ω Q₀ z) *
        omegaOK K ω hωK hωint
  have hphi := coord_mem_realSubfield K hconj ω hωK hωim z hzK
  have hmul_coe : ∀ (a b : realSubfield K), ((a * b : realSubfield K) : ℂ) = (a : ℂ) * (b : ℂ) :=
    fun _ _ => rfl
  have hnat_coe : ((Q₀ : realSubfield K) : ℂ) = (Q₀ : ℂ) := map_natCast (realSubfield K).val Q₀
  have hrhs_coe : ((rhs : K) : ℂ) = (Q₀ : ℂ) * z := by
    change (((algebraMap (𝓞 (realSubfield K)) (𝓞 K) (q0Coord1OF K ω Q₀ z) : 𝓞 K) : K) : ℂ) +
      (((algebraMap (𝓞 (realSubfield K)) (𝓞 K) (q0Coord2OF K ω Q₀ z) : 𝓞 K) : K) : ℂ) * ω =
        (Q₀ : ℂ) * z
    rw [algebraMap_OF_OK_coe, algebraMap_OF_OK_coe, q0Coord1OF_coe K ω Q₀ z hQ,
        q0Coord2OF_coe K ω Q₀ z hQ]
    simp only [phiCoords, dif_pos hphi, hmul_coe, hnat_coe]
    have hd := coord_decomp ω z hωim
    linear_combination -(Q₀ : ℂ) * hd
  have hex : ∃ hK : (Q₀ : ℂ) * z ∈ K, IsIntegral ℤ (⟨(Q₀ : ℂ) * z, hK⟩ : K) := by
    refine ⟨hrhs_coe ▸ rhs.1.2, ?_⟩
    have heq : (⟨(Q₀ : ℂ) * z, hrhs_coe ▸ rhs.1.2⟩ : K) = (rhs : K) :=
      Subtype.ext hrhs_coe.symm
    rw [heq]
    exact rhs.2
  have hq0 : q0MulOK K Q₀ z = ⟨⟨(Q₀ : ℂ) * z, hex.1⟩, hex.2⟩ := by
    unfold q0MulOK
    exact dif_pos hex
  exact ext_OK ((congrArg (fun x : 𝓞 K => ((x : K) : ℂ)) hq0).trans hrhs_coe.symm)

private lemma piInt_injOn (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀) (Z : Finset ℂ) (useSecond : Bool)
    (hZ : ∀ z ∈ Z, z ∈ K ∧ denomQ K ω z = Q₀)
    (hinj : Set.InjOn (if useSecond then coord₂ ω else coord₁ ω) (↑Z : Set ℂ)) :
    Set.InjOn (piInt K ω Q₀ useSecond) (↑Z : Set ℂ) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hz₁' := hZ z₁ hz₁
  have hz₂' := hZ z₂ hz₂
  have hphi₁ := coord_mem_realSubfield K hconj ω hωK hωim z₁ hz₁'.1
  have hphi₂ := coord_mem_realSubfield K hconj ω hωK hωim z₂ hz₂'.1
  have hQne : (Q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : ((piInt K ω Q₀ useSecond z₁ : realSubfield K) : ℂ) =
      ((piInt K ω Q₀ useSecond z₂ : realSubfield K) : ℂ) := by
    rw [heq]
  cases useSecond
  · simp only [piInt, Bool.false_eq_true, ↓reduceIte] at hC hinj ⊢
    rw [q0Coord1OF_coe K ω Q₀ z₁ hz₁'.2, q0Coord1OF_coe K ω Q₀ z₂ hz₂'.2] at hC
    simp only [phiCoords, dif_pos hphi₁, dif_pos hphi₂, Subring.coe_mul, map_natCast] at hC
    exact hinj hz₁ hz₂ (Complex.ofReal_injective (mul_left_cancel₀ hQne hC))
  · simp only [piInt, ↓reduceIte] at hC hinj ⊢
    rw [q0Coord2OF_coe K ω Q₀ z₁ hz₁'.2, q0Coord2OF_coe K ω Q₀ z₂ hz₂'.2] at hC
    simp only [phiCoords, dif_pos hphi₁, dif_pos hphi₂, Subring.coe_mul, map_natCast] at hC
    exact hinj hz₁ hz₂ (Complex.ofReal_injective (mul_left_cancel₀ hQne hC))

/-! ### Split-prime residue recovery -/

private lemma boxElemOF_add (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (u v : Fin (Module.finrank ℚ (realSubfield K)) → ℤ) :
    boxElemOF K (fun i => u i + v i) = boxElemOF K u + boxElemOF K v := by
  change (basisOF K).equivFun.symm (u + v) = _
  exact map_add _ u v

private lemma boxElemOF_add_nat_smul (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (u w : Fin (Module.finrank ℚ (realSubfield K)) → ℤ) (c : ℕ) :
    boxElemOF K (fun i => u i + (c : ℤ) * w i) =
      boxElemOF K u + (c : 𝓞 (realSubfield K)) * boxElemOF K w := by
  have h : (fun i => u i + (c : ℤ) * w i) = u + (c : ℤ) • w := by
    funext i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h]
  unfold boxElemOF
  rw [map_add, map_zsmul, zsmul_eq_mul, Int.cast_natCast]

private lemma boxElemOF_mod_surj (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) (c : ℕ) (hc : 0 < c)
    (hmem : (c : 𝓞 (realSubfield K)) ∈ p.asIdeal) :
    Function.Surjective (fun r : Fin (Module.finrank ℚ (realSubfield K)) → Fin c =>
      Ideal.Quotient.mk p.asIdeal (boxElemOF K (fun i => (r i : ℤ)))) := by
  intro y
  rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
  let v := (basisOF K).equivFun x
  let r : Fin (Module.finrank ℚ (realSubfield K)) → Fin c := fun i =>
    ⟨modNat (v i) c, modNat_lt (v i) c hc⟩
  refine ⟨r, ?_⟩
  let qv : Fin (Module.finrank ℚ (realSubfield K)) → ℤ := fun i => divInt (v i) c
  have hv_eq : v = fun i => (r i : ℤ) + (c : ℤ) * qv i := by
    funext i
    have hdm := divInt_add_modNat (v i) c hc
    change v i = (modNat (v i) c : ℤ) + (c : ℤ) * divInt (v i) c
    linarith
  have hx_eq : x = boxElemOF K (fun i => (r i : ℤ)) +
      (c : 𝓞 (realSubfield K)) * boxElemOF K qv := by
    have h1 : x = boxElemOF K v := ((basisOF K).equivFun.symm_apply_apply x).symm
    rw [h1, hv_eq, boxElemOF_add_nat_smul]
  rw [hx_eq, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul, add_zero]

private lemma finite_quotient_of_nat_mem (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) (c : ℕ) (hc : 0 < c)
    (hmem : (c : 𝓞 (realSubfield K)) ∈ p.asIdeal) :
    Finite (𝓞 (realSubfield K) ⧸ p.asIdeal) :=
  Finite.of_surjective _ (boxElemOF_mod_surj K p c hc hmem)

private lemma absNorm_eq_fintype_card (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    [Fintype (𝓞 (realSubfield K) ⧸ p.asIdeal)] :
    Ideal.absNorm p.asIdeal = Fintype.card (𝓞 (realSubfield K) ⧸ p.asIdeal) := by
  rw [Ideal.absNorm_apply]
  exact @Nat.card_eq_fintype_card (𝓞 (realSubfield K) ⧸ p.asIdeal) ‹_›

private lemma absNorm_le_pow_of_nat_mem (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) (c : ℕ) (hc : 0 < c)
    (hmem : (c : 𝓞 (realSubfield K)) ∈ p.asIdeal) :
    Ideal.absNorm p.asIdeal ≤ c ^ Module.finrank ℚ (realSubfield K) := by
  haveI : Finite (𝓞 (realSubfield K) ⧸ p.asIdeal) :=
    finite_quotient_of_nat_mem K p c hc hmem
  letI : Fintype (𝓞 (realSubfield K) ⧸ p.asIdeal) := Fintype.ofFinite _
  rw [absNorm_eq_fintype_card K p]
  calc Fintype.card (𝓞 (realSubfield K) ⧸ p.asIdeal)
      ≤ Fintype.card (Fin (Module.finrank ℚ (realSubfield K)) → Fin c) :=
        Fintype.card_le_of_surjective _ (boxElemOF_mod_surj K p c hc hmem)
    _ = c ^ Module.finrank ℚ (realSubfield K) := by simp

private lemma resModP_mul_cancel (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (Q₀ : ℕ) (P : HeightOneSpectrum (𝓞 K)) (hQ : (Q₀ : 𝓞 K) ∉ P.asIdeal) (z : ℂ) :
    Ideal.Quotient.mk P.asIdeal (Q₀ : 𝓞 K) * resModP K Q₀ P z =
      Ideal.Quotient.mk P.asIdeal (q0MulOK K Q₀ z) := by
  haveI : P.asIdeal.IsMaximal := P.isMaximal
  letI : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  have hu_ne : Ideal.Quotient.mk P.asIdeal (Q₀ : 𝓞 K) ≠ 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).not.mpr hQ
  rcases isUnit_iff_ne_zero.mpr hu_ne with ⟨u, hu⟩
  unfold resModP
  rw [← mul_assoc, ← hu, Ring.inverse_unit, Units.mul_inv, one_mul]

private lemma piInt_mk_eq_of_resSide_eq (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (Q₀ : ℕ) (useSecond : Bool) (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (hQp : (Q₀ : 𝓞 (realSubfield K)) ∉ p.asIdeal)
    (hD : omegaDiffSqOF K hconj ω hωK hωint ∉ p.asIdeal)
    (z z' : ℂ) (hzK : z ∈ K) (hzQ : denomQ K ω z = Q₀)
    (hz'K : z' ∈ K) (hz'Q : denomQ K ω z' = Q₀)
    (h0 : resSide0 K hconj Q₀ p z = resSide0 K hconj Q₀ p z')
    (h1 : resSide1 K hconj Q₀ p z = resSide1 K hconj Q₀ p z') :
    Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) =
      Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z') := by
  set P₀ := splitPrime₀ K p
  set P₁ := splitPrime₁ K hconj p
  have hover : ∀ a : 𝓞 (realSubfield K),
      a ∈ p.asIdeal ↔ algebraMap (𝓞 (realSubfield K)) (𝓞 K) a ∈ P₀.asIdeal := by
    intro a
    rw [(splitPrime₀_mem_primesOver K p).2.over]
    rfl
  have hQP₀ : (Q₀ : 𝓞 K) ∉ P₀.asIdeal := by
    intro hmem
    apply hQp
    rw [hover, map_natCast]
    exact hmem
  have hQP₁ : (Q₀ : 𝓞 K) ∉ P₁.asIdeal := by
    intro hmem
    apply hQP₀
    have hconjQ : conjInt K hconj (Q₀ : 𝓞 K) = (Q₀ : 𝓞 K) := map_natCast (conjInt K hconj) Q₀
    change conjInt K hconj (Q₀ : 𝓞 K) ∈ P₀.asIdeal at hmem
    rwa [hconjQ] at hmem
  have hr0 : resModP K Q₀ P₀ z = resModP K Q₀ P₀ z' := Sum.inl.inj h0
  have hr1 : resModP K Q₀ P₁ z = resModP K Q₀ P₁ z' := Sum.inr.inj h1
  have hmk0 : Ideal.Quotient.mk P₀.asIdeal (q0MulOK K Q₀ z) =
      Ideal.Quotient.mk P₀.asIdeal (q0MulOK K Q₀ z') := by
    rw [← resModP_mul_cancel K Q₀ P₀ hQP₀ z, ← resModP_mul_cancel K Q₀ P₀ hQP₀ z', hr0]
  have hmk1 : Ideal.Quotient.mk P₁.asIdeal (q0MulOK K Q₀ z) =
      Ideal.Quotient.mk P₁.asIdeal (q0MulOK K Q₀ z') := by
    rw [← resModP_mul_cancel K Q₀ P₁ hQP₁ z, ← resModP_mul_cancel K Q₀ P₁ hQP₁ z', hr1]
  have hdiff0 : q0MulOK K Q₀ z - q0MulOK K Q₀ z' ∈ P₀.asIdeal :=
    Ideal.Quotient.eq.mp hmk0
  have hdiff1 : conjInt K hconj (q0MulOK K Q₀ z - q0MulOK K Q₀ z') ∈ P₀.asIdeal :=
    Ideal.Quotient.eq.mp hmk1
  let Δ₁ : 𝓞 (realSubfield K) := q0Coord1OF K ω Q₀ z - q0Coord1OF K ω Q₀ z'
  let Δ₂ : 𝓞 (realSubfield K) := q0Coord2OF K ω Q₀ z - q0Coord2OF K ω Q₀ z'
  let ωO : 𝓞 K := omegaOK K ω hωK hωint
  have hsub_eq : q0MulOK K Q₀ z - q0MulOK K Q₀ z' =
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₁ +
        algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₂ * ωO := by
    rw [q0MulOK_eq K hconj ω hωK hωint hωim Q₀ z hzK hzQ,
        q0MulOK_eq K hconj ω hωK hωint hωim Q₀ z' hz'K hz'Q]
    simp only [Δ₁, Δ₂, ωO, map_sub]
    ring
  have hconj_sub_eq : conjInt K hconj (q0MulOK K Q₀ z - q0MulOK K Q₀ z') =
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₁ +
        algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₂ * conjInt K hconj ωO := by
    rw [hsub_eq, map_add, map_mul, conjInt_algebraMap_OF, conjInt_algebraMap_OF]
  rw [hsub_eq] at hdiff0
  rw [hconj_sub_eq] at hdiff1
  have hmul_mem : algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₂ * (ωO - conjInt K hconj ωO) ∈
      P₀.asIdeal := by
    have hsub := P₀.asIdeal.sub_mem hdiff0 hdiff1
    convert hsub using 1
    ring
  have hδ_not_mem : ωO - conjInt K hconj ωO ∉ P₀.asIdeal := by
    intro hmem
    apply hD
    rw [hover, algebraMap_omegaDiffSqOF]
    rw [sq]
    exact P₀.asIdeal.mul_mem_left _ hmem
  have hΔ₂_P₀ : algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₂ ∈ P₀.asIdeal :=
    (P₀.isPrime.mem_or_mem hmul_mem).resolve_right hδ_not_mem
  have hΔ₁_P₀ : algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₁ ∈ P₀.asIdeal := by
    have h2 : algebraMap (𝓞 (realSubfield K)) (𝓞 K) Δ₂ * ωO ∈ P₀.asIdeal :=
      P₀.asIdeal.mul_mem_right ωO hΔ₂_P₀
    have h1 := P₀.asIdeal.sub_mem hdiff0 h2
    simpa using h1
  rw [Ideal.Quotient.eq]
  cases useSecond
  · exact (hover Δ₁).mpr hΔ₁_P₀
  · exact (hover Δ₂).mpr hΔ₂_P₀

/-! ### Coordinate bound on `basisOF K` -/

private lemma ringHom_linear_indep {F : Type*} [Field F] (s : Finset (F →+* ℂ))
    (a : (F →+* ℂ) → ℂ) (h : ∀ y : F, ∑ σ ∈ s, a σ * σ y = 0) :
    ∀ σ ∈ s, a σ = 0 := by
  induction s using Finset.strongInduction generalizing a with
  | H s ih =>
    intro σ hσ
    by_cases hs : s.erase σ = ∅
    · have hsing : s = {σ} := by
        ext τ
        simp only [Finset.mem_singleton]
        constructor
        · intro hτ
          by_contra hne
          have : τ ∈ s.erase σ := Finset.mem_erase.mpr ⟨hne, hτ⟩
          rw [hs] at this
          exact Finset.notMem_empty τ this
        · rintro rfl; exact hσ
      have h1 := h 1
      rw [hsing, Finset.sum_singleton, map_one, mul_one] at h1
      exact h1
    · rcases Finset.nonempty_iff_ne_empty.mpr hs with ⟨τ, hτ⟩
      have hτs : τ ∈ s := (Finset.mem_erase.mp hτ).2
      have hτne : τ ≠ σ := (Finset.mem_erase.mp hτ).1
      have hex : ∃ x : F, τ x ≠ σ x := by
        by_contra hall
        push_neg at hall
        exact hτne (RingHom.ext hall)
      rcases hex with ⟨x, hx⟩
      have hdiff : ∀ y : F, ∑ ρ ∈ s.erase σ, (a ρ * (ρ x - σ x)) * ρ y = 0 := by
        intro y
        have hxy := h (x * y)
        have hy := h y
        have hsub : ∑ ρ ∈ s, (a ρ * (ρ x - σ x)) * ρ y = 0 := by
          have h1 : ∑ ρ ∈ s, (a ρ * (ρ x - σ x)) * ρ y =
              (∑ ρ ∈ s, a ρ * ρ (x * y)) - σ x * (∑ ρ ∈ s, a ρ * ρ y) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [map_mul]; ring
          rw [h1, hxy, hy, mul_zero, sub_zero]
        rw [← Finset.add_sum_erase _ _ hσ] at hsub
        simpa using hsub
      have hker := ih (s.erase σ) (Finset.erase_ssubset hσ) (fun ρ => a ρ * (ρ x - σ x)) hdiff
      have hτ0 : a τ = 0 := by
        have h0 := hker τ hτ
        exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hx)
      have heraseτ : ∀ y : F, ∑ ρ ∈ s.erase τ, a ρ * ρ y = 0 := by
        intro y
        have hy := h y
        rw [← Finset.add_sum_erase _ _ hτs, hτ0, zero_mul, zero_add] at hy
        exact hy
      exact ih (s.erase τ) (Finset.erase_ssubset hτs) a heraseτ σ
        (Finset.mem_erase.mpr ⟨hτne.symm, hσ⟩)

private lemma basisOF_coord_bound (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ C_coord : ℝ, 0 < C_coord ∧
      ∀ (x : 𝓞 (realSubfield K)) (R : ℝ), 0 ≤ R →
        (∀ σ : realSubfield K →+* ℂ, ‖σ (x : realSubfield K)‖ ≤ R) →
        ∀ i : Fin (Module.finrank ℚ (realSubfield K)),
          |(((basisOF K).equivFun x i : ℤ) : ℝ)| ≤ C_coord * R := by
  set F := realSubfield K
  set m := Module.finrank ℚ F
  let e : (F →+* ℂ) ≃ Fin m :=
    Fintype.equivOfCardEq ((NumberField.Embeddings.card F ℂ).trans (Fintype.card_fin m).symm)
  let T : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun c i => ∑ j : Fin m, (e.symm j) (basisOF K i : F) * c j
      map_add' := fun c₁ c₂ => by
        funext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hO : ∀ x : 𝓞 F, ∑ j : Fin m, (e.symm j) (x : F) * c j = 0 := by
      intro x
      have hx : x = ∑ i : Fin m, (basisOF K).equivFun x i • basisOF K i := by
        simpa [Module.Basis.equivFun_symm_apply] using ((basisOF K).equivFun.symm_apply_apply x).symm
      have hmap : ∀ j : Fin m,
          (e.symm j) (x : F) =
            ∑ i : Fin m, (((basisOF K).equivFun x i : ℤ) : ℂ) * (e.symm j) (basisOF K i : F) := by
        intro j
        conv_lhs => rw [hx]
        change (e.symm j) (algebraMap (𝓞 F) F (∑ i : Fin m, (basisOF K).equivFun x i • basisOF K i)) = _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, map_zsmul, zsmul_eq_mul]
      calc ∑ j : Fin m, (e.symm j) (x : F) * c j
          = ∑ j : Fin m, (∑ i : Fin m, (((basisOF K).equivFun x i : ℤ) : ℂ) *
              (e.symm j) (basisOF K i : F)) * c j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hmap j]
        _ = ∑ i : Fin m, (((basisOF K).equivFun x i : ℤ) : ℂ) *
              (∑ j : Fin m, (e.symm j) (basisOF K i : F) * c j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun i _ => by
            have hci := congrFun hc i
            change ∑ j : Fin m, (e.symm j) (basisOF K i : F) * c j = 0 at hci
            rw [hci, mul_zero]
    have hF : ∀ y : F, ∑ j : Fin m, (e.symm j) y * c j = 0 := by
      intro y
      rcases IsLocalization.surj (𝓞 F)⁰ y with ⟨⟨a, b⟩, hab⟩
      have hb_ne : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
      rcases exists_pos_nat_mul_eq K b.1 hb_ne with ⟨k, d, hk, hbd⟩
      have hky : (k : F) * y = ((d * a : 𝓞 F) : F) := by
        have hbdF : (b.1 : F) * (d : F) = (k : F) := by
          have := congrArg (algebraMap (𝓞 F) F) hbd
          simpa using this
        have habF : y * (b.1 : F) = (a : F) := hab
        calc (k : F) * y = (b.1 : F) * (d : F) * y := by rw [hbdF]
          _ = (d : F) * (y * (b.1 : F)) := by ring
          _ = (d : F) * (a : F) := by rw [habF]
          _ = ((d * a : 𝓞 F) : F) := rfl
      have hda := hO (d * a)
      rw [← hky] at hda
      have hpull : (k : ℂ) * ∑ j : Fin m, (e.symm j) y * c j = 0 := by
        rw [Finset.mul_sum]
        convert hda using 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_natCast, mul_assoc]
      exact (mul_eq_zero.mp hpull).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hF_emb : ∀ y : F, ∑ σ ∈ (Finset.univ : Finset (F →+* ℂ)), c (e σ) * σ y = 0 := by
      intro y
      have heq : ∑ σ : F →+* ℂ, c (e σ) * σ y = ∑ j : Fin m, (e.symm j) y * c j := by
        refine Fintype.sum_equiv e _ _ fun σ => ?_
        simp [mul_comm]
      rw [heq]
      exact hF y
    have hall := ringHom_linear_indep Finset.univ (fun σ => c (e σ)) hF_emb
    funext j
    have := hall (e.symm j) (Finset.mem_univ _)
    simpa using this
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  let g : Fin m → Fin m → ℂ := fun i => (hT_surj (Pi.single i 1)).choose
  have hg : ∀ i k : Fin m,
      ∑ j : Fin m, (e.symm j) (basisOF K k : F) * g i j = if k = i then 1 else 0 := by
    intro i k
    have hspec := congrFun (hT_surj (Pi.single i 1)).choose_spec k
    simpa [T, g, Pi.single_apply] using hspec
  refine ⟨1 + ∑ i : Fin m, ∑ j : Fin m, ‖g i j‖, by positivity, ?_⟩
  intro x R hR hbound i
  have hx : x = ∑ k : Fin m, (basisOF K).equivFun x k • basisOF K k := by
    simpa [Module.Basis.equivFun_symm_apply] using ((basisOF K).equivFun.symm_apply_apply x).symm
  have hmap : ∀ j : Fin m,
      (e.symm j) (x : F) =
        ∑ k : Fin m, (((basisOF K).equivFun x k : ℤ) : ℂ) * (e.symm j) (basisOF K k : F) := by
    intro j
    conv_lhs => rw [hx]
    change (e.symm j) (algebraMap (𝓞 F) F (∑ k : Fin m, (basisOF K).equivFun x k • basisOF K k)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul]
  have hvi : (((basisOF K).equivFun x i : ℤ) : ℂ) = ∑ j : Fin m, (e.symm j) (x : F) * g i j := by
    symm
    calc ∑ j : Fin m, (e.symm j) (x : F) * g i j
        = ∑ j : Fin m, (∑ k : Fin m, (((basisOF K).equivFun x k : ℤ) : ℂ) *
            (e.symm j) (basisOF K k : F)) * g i j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hmap j]
      _ = ∑ k : Fin m, (((basisOF K).equivFun x k : ℤ) : ℂ) *
            (∑ j : Fin m, (e.symm j) (basisOF K k : F) * g i j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ k : Fin m, (((basisOF K).equivFun x k : ℤ) : ℂ) * (if k = i then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ => by rw [hg i k]
      _ = (((basisOF K).equivFun x i : ℤ) : ℂ) := by simp
  have habs_eq : |(((basisOF K).equivFun x i : ℤ) : ℝ)| =
      ‖(((basisOF K).equivFun x i : ℤ) : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    simp
  rw [habs_eq, hvi]
  have hsum_le : ∑ j : Fin m, ‖g i j‖ ≤ 1 + ∑ i' : Fin m, ∑ j : Fin m, ‖g i' j‖ := by
    have h1 : ∑ j : Fin m, ‖g i j‖ ≤ ∑ i' : Fin m, ∑ j : Fin m, ‖g i' j‖ :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
        (Finset.mem_univ i)
    linarith
  calc ‖∑ j : Fin m, (e.symm j) (x : F) * g i j‖
      ≤ ∑ j : Fin m, ‖(e.symm j) (x : F) * g i j‖ := norm_sum_le _ _
    _ = ∑ j : Fin m, ‖(e.symm j) (x : F)‖ * ‖g i j‖ := by simp [norm_mul]
    _ ≤ ∑ j : Fin m, R * ‖g i j‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hbound (e.symm j)) (norm_nonneg _)
    _ = (∑ j : Fin m, ‖g i j‖) * R := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (1 + ∑ i' : Fin m, ∑ j : Fin m, ‖g i' j‖) * R :=
        mul_le_mul_of_nonneg_right hsum_le hR

private lemma piInt_embedding_bound (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (ω : ℂ) (n Q₀ : ℕ) (hn : 2 ≤ n) (X : ℝ) (useSecond : Bool) (z : ℂ)
    (hQ : denomQ K ω z = Q₀) (hH : (Q₀ : ℝ) * heightH K ω n z < 2 * X)
    (σ : realSubfield K →+* ℂ) :
    ‖σ (piInt K ω Q₀ useSecond z : realSubfield K)‖ ≤
      2 * X * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) := by
  set B : ℝ := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n) _
  let w : InfinitePlace (realSubfield K) := InfinitePlace.mk σ
  have hfac_ge_one : ∀ w' : InfinitePlace (realSubfield K),
      1 ≤ max 1 (placeNorm w' (phiCoords K ω z) / B) ^ w'.mult :=
    fun w' => one_le_pow₀ (le_max_left _ _)
  have hw_le_H : max 1 (placeNorm w (phiCoords K ω z) / B) ^ w.mult ≤ heightH K ω n z :=
    single_le_prod_ge_one Finset.univ _ (fun w' _ => hfac_ge_one w') (Finset.mem_univ w)
  have hw_mult : w.mult ≠ 0 := by
    rw [InfinitePlace.mult]
    split_ifs <;> omega
  have hmax_le : max 1 (placeNorm w (phiCoords K ω z) / B) ≤ heightH K ω n z :=
    le_trans (le_self_pow₀ (le_max_left _ _) hw_mult) hw_le_H
  have hpn_le : placeNorm w (phiCoords K ω z) ≤ B * heightH K ω n z := by
    have hdiv : placeNorm w (phiCoords K ω z) / B ≤ heightH K ω n z :=
      le_trans (le_max_right _ _) hmax_le
    rw [mul_comm]
    exact (div_le_iff₀ hB_pos).mp hdiv
  have hσw : ∀ y : realSubfield K, ‖σ y‖ = w y := by
    intro y
    first | simp [w] | simp [w, InfinitePlace.mk] | rfl
  have hcoord_le : ‖σ (if useSecond then (phiCoords K ω z).2 else (phiCoords K ω z).1)‖ ≤
      placeNorm w (phiCoords K ω z) := by
    cases useSecond
    · simp only [Bool.false_eq_true, ↓reduceIte, placeNorm, hσw]
      exact le_max_left _ _
    · simp only [↓reduceIte, placeNorm, hσw]
      exact le_max_right _ _
  have hpi_coe : (piInt K ω Q₀ useSecond z : realSubfield K) =
      (Q₀ : realSubfield K) * (if useSecond then (phiCoords K ω z).2 else (phiCoords K ω z).1) := by
    cases useSecond
    · simpa [piInt] using q0Coord1OF_coe K ω Q₀ z hQ
    · simpa [piInt] using q0Coord2OF_coe K ω Q₀ z hQ
  rw [hpi_coe, map_mul, norm_mul, map_natCast, Complex.norm_natCast]
  calc (Q₀ : ℝ) * ‖σ (if useSecond then (phiCoords K ω z).2 else (phiCoords K ω z).1)‖
      ≤ (Q₀ : ℝ) * placeNorm w (phiCoords K ω z) :=
        mul_le_mul_of_nonneg_left hcoord_le (Nat.cast_nonneg Q₀)
    _ ≤ (Q₀ : ℝ) * (B * heightH K ω n z) :=
        mul_le_mul_of_nonneg_left hpn_le (Nat.cast_nonneg Q₀)
    _ = ((Q₀ : ℝ) * heightH K ω n z) * B := by ring
    _ ≤ (2 * X) * B := mul_le_mul_of_nonneg_right hH.le hB_pos.le

/-! ### CRT and periodic box counting -/

private lemma crt_idempotent (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (S : Finset (HeightOneSpectrum (𝓞 (realSubfield K)))) (hp : p ∉ S) :
    ∃ e : 𝓞 (realSubfield K), e - 1 ∈ p.asIdeal ∧ ∀ q ∈ S, e ∈ q.asIdeal := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, by simp, fun q hq => (Finset.notMem_empty q hq).elim⟩
  | insert q s hqs ih =>
    have hpq : p ≠ q := fun h => hp (h ▸ Finset.mem_insert_self q s)
    have hps : p ∉ s := fun h => hp (Finset.mem_insert_of_mem h)
    rcases ih hps with ⟨e₁, he₁p, he₁s⟩
    have hne : p.asIdeal ≠ q.asIdeal := fun h => hpq (HeightOneSpectrum.ext h)
    have hnotle : ¬ q.asIdeal ≤ p.asIdeal := fun hle =>
      hne ((q.isMaximal.eq_of_le p.isMaximal.ne_top hle).symm)
    have hsup : p.asIdeal ⊔ q.asIdeal = ⊤ := by
      by_contra hne_top
      have heq : p.asIdeal = p.asIdeal ⊔ q.asIdeal :=
        p.isMaximal.eq_of_le hne_top le_sup_left
      exact hnotle (heq ▸ le_sup_right)
    have h1 : (1 : 𝓞 (realSubfield K)) ∈ p.asIdeal ⊔ q.asIdeal := by
      rw [hsup]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
    refine ⟨e₁ * b, ?_, ?_⟩
    · have hbm1 : b - 1 ∈ p.asIdeal := by
        have : b - 1 = -a := by linear_combination hab
        rw [this]
        exact p.asIdeal.neg_mem ha
      have hdecomp : e₁ * b - 1 = (e₁ - 1) * b + (b - 1) := by ring
      rw [hdecomp]
      exact p.asIdeal.add_mem (p.asIdeal.mul_mem_right b he₁p) hbm1
    · intro q' hq'
      rcases Finset.mem_insert.mp hq' with rfl | hq's
      · exact q'.asIdeal.mul_mem_left e₁ hb
      · exact q'.asIdeal.mul_mem_right b (he₁s q' hq's)

private lemma crt_surjective (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (S : Finset (HeightOneSpectrum (𝓞 (realSubfield K)))) :
    Function.Surjective (fun x : 𝓞 (realSubfield K) =>
      fun p : S => Ideal.Quotient.mk p.1.asIdeal x) := by
  induction S using Finset.induction_on with
  | empty =>
    intro y
    exact ⟨0, funext fun p => (Finset.notMem_empty p.1 p.2).elim⟩
  | insert p s hps ih =>
    intro y
    let ys : ∀ q : s, 𝓞 (realSubfield K) ⧸ q.1.asIdeal :=
      fun q => y ⟨q.1, Finset.mem_insert_of_mem q.2⟩
    rcases ih ys with ⟨xs, hxs⟩
    rcases Ideal.Quotient.mk_surjective (y ⟨p, Finset.mem_insert_self p s⟩) with ⟨xp, hxp⟩
    rcases crt_idempotent K p s hps with ⟨e, hep, hes⟩
    refine ⟨xs + e * (xp - xs), funext fun ⟨q, hq⟩ => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · rw [← hxp, Ideal.Quotient.eq]
      have hsub : xs + e * (xp - xs) - xp = (e - 1) * (xp - xs) := by ring
      rw [hsub]
      exact q.asIdeal.mul_mem_right _ hep
    · have hq_eq : Ideal.Quotient.mk q.asIdeal xs = y ⟨q, Finset.mem_insert_of_mem hqs⟩ :=
        congrFun hxs ⟨q, hqs⟩
      rw [← hq_eq, Ideal.Quotient.eq]
      have hsub : xs + e * (xp - xs) - xs = e * (xp - xs) := by ring
      rw [hsub]
      exact q.asIdeal.mul_mem_right _ (hes q hqs)

private lemma card_cube_filter_crt (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (S : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hS_pos : ∀ p ∈ S, 0 < Ideal.absNorm p.asIdeal)
    (E : ∀ p : HeightOneSpectrum (𝓞 (realSubfield K)), Finset (𝓞 (realSubfield K) ⧸ p.asIdeal)) :
    let m := Module.finrank ℚ (realSubfield K)
    let Q_prod : ℕ := ∏ p ∈ S, Ideal.absNorm p.asIdeal
    (((Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r =>
        ∀ p ∈ S, Ideal.Quotient.mk p.asIdeal (boxElemOF K (fun i => (r i : ℤ))) ∈ E p)).card : ℝ) =
      (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) * (Q_prod : ℝ) ^ m := by
  intro m Q_prod
  have hQ_pos : 0 < Q_prod := Finset.prod_pos fun p hp => hS_pos p hp
  have hQ_mem : ∀ p ∈ S, (Q_prod : 𝓞 (realSubfield K)) ∈ p.asIdeal := by
    intro p hp
    have hdvd : Ideal.absNorm p.asIdeal ∣ Q_prod := Finset.dvd_prod_of_mem _ hp
    rcases hdvd with ⟨t, ht⟩
    rw [ht, Nat.cast_mul]
    exact p.asIdeal.mul_mem_right _ (Ideal.absNorm_mem p.asIdeal)
  letI : ∀ p : S, Finite (𝓞 (realSubfield K) ⧸ p.1.asIdeal) :=
    fun p => finite_quotient_of_nat_mem K p.1 (Ideal.absNorm p.1.asIdeal) (hS_pos p.1 p.2)
      (Ideal.absNorm_mem p.1.asIdeal)
  letI : ∀ p : S, Fintype (𝓞 (realSubfield K) ⧸ p.1.asIdeal) :=
    fun p => Fintype.ofFinite _
  let H := ∀ p : S, 𝓞 (realSubfield K) ⧸ p.1.asIdeal
  let ψ : (Fin m → Fin Q_prod) → H := fun r p =>
    Ideal.Quotient.mk p.1.asIdeal (boxElemOF K (fun i => (r i : ℤ)))
  have hψ_surj : Function.Surjective ψ := by
    intro y
    rcases crt_surjective K S y with ⟨x, rfl⟩
    let v := (basisOF K).equivFun x
    let r : Fin m → Fin Q_prod := fun i =>
      ⟨modNat (v i) Q_prod, modNat_lt (v i) Q_prod hQ_pos⟩
    refine ⟨r, funext fun p => ?_⟩
    let qv : Fin m → ℤ := fun i => divInt (v i) Q_prod
    have hv_eq : v = fun i => (r i : ℤ) + (Q_prod : ℤ) * qv i := by
      funext i
      have hdm := divInt_add_modNat (v i) Q_prod hQ_pos
      change v i = (modNat (v i) Q_prod : ℤ) + (Q_prod : ℤ) * divInt (v i) Q_prod
      linarith
    have hx_eq : x = boxElemOF K (fun i => (r i : ℤ)) +
        (Q_prod : 𝓞 (realSubfield K)) * boxElemOF K qv := by
      have h1 : x = boxElemOF K v := ((basisOF K).equivFun.symm_apply_apply x).symm
      rw [h1, hv_eq, boxElemOF_add_nat_smul]
    change Ideal.Quotient.mk p.1.asIdeal (boxElemOF K (fun i => (r i : ℤ))) =
      Ideal.Quotient.mk p.1.asIdeal x
    rw [hx_eq, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hQ_mem p.1 p.2),
        zero_mul, add_zero]
  let shift (r₀ r : Fin m → Fin Q_prod) : Fin m → Fin Q_prod :=
    fun i => ⟨((r₀ i : ℕ) + (r i : ℕ)) % Q_prod, Nat.mod_lt _ hQ_pos⟩
  let negR (r₀ : Fin m → Fin Q_prod) : Fin m → Fin Q_prod :=
    fun i => ⟨(Q_prod - (r₀ i : ℕ)) % Q_prod, Nat.mod_lt _ hQ_pos⟩
  have hshift_left : ∀ r₀ r, shift (negR r₀) (shift r₀ r) = r := by
    intro r₀ r
    funext i
    apply Fin.ext
    simp only [shift, negR]
    rw [← Nat.add_mod, ← add_assoc, Nat.sub_add_cancel (le_of_lt (r₀ i).2),
        Nat.add_mod_left, Nat.mod_eq_of_lt (r i).2]
  have hshift_right : ∀ r₀ r, shift r₀ (shift (negR r₀) r) = r := by
    intro r₀ r
    funext i
    apply Fin.ext
    simp only [shift, negR]
    have hinner : ((r₀ i : ℕ) + (Q_prod - (r₀ i : ℕ)) % Q_prod) % Q_prod = 0 := by
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (le_of_lt (r₀ i).2), Nat.mod_self]
    rw [Nat.add_mod_mod, ← add_assoc, Nat.add_mod ((r₀ i : ℕ) + _), hinner, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (r i).2]
  have hψ_shift : ∀ r₀ r, ψ (shift r₀ r) = ψ r₀ + ψ r := by
    intro r₀ r
    funext p
    let qv : Fin m → ℤ := fun i => -((((r₀ i : ℕ) + (r i : ℕ)) / Q_prod : ℕ) : ℤ)
    have hvec : (fun i => ((shift r₀ r i : ℕ) : ℤ)) =
        fun i => ((r₀ i : ℤ) + (r i : ℤ)) + (Q_prod : ℤ) * qv i := by
      funext i
      simp only [shift, qv]
      have hmd : ((((r₀ i : ℕ) + (r i : ℕ)) % Q_prod : ℕ) : ℤ) +
          (Q_prod : ℤ) * ((((r₀ i : ℕ) + (r i : ℕ)) / Q_prod : ℕ) : ℤ) =
          (r₀ i : ℤ) + (r i : ℤ) := by
        exact_mod_cast Nat.mod_add_div ((r₀ i : ℕ) + (r i : ℕ)) Q_prod
      linarith
    have hbox : boxElemOF K (fun i => ((shift r₀ r i : ℕ) : ℤ)) =
        boxElemOF K (fun i => (r₀ i : ℤ)) + boxElemOF K (fun i => (r i : ℤ)) +
          (Q_prod : 𝓞 (realSubfield K)) * boxElemOF K qv := by
      rw [hvec, boxElemOF_add_nat_smul, boxElemOF_add]
    change Ideal.Quotient.mk p.1.asIdeal (boxElemOF K (fun i => ((shift r₀ r i : ℕ) : ℤ))) =
      Ideal.Quotient.mk p.1.asIdeal (boxElemOF K (fun i => (r₀ i : ℤ))) +
        Ideal.Quotient.mk p.1.asIdeal (boxElemOF K (fun i => (r i : ℤ)))
    rw [hbox, map_add, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hQ_mem p.1 p.2),
        zero_mul, add_zero]
  let K₀ : ℕ := ((Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r => ψ r = 0)).card
  have hfib : ∀ y : H,
      ((Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r => ψ r = y)).card = K₀ := by
    intro y
    rcases hψ_surj y with ⟨r₀, hr₀⟩
    symm
    refine Finset.card_nbij (shift r₀) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [hψ_shift, hr₀, hr, add_zero]
    · intro r₁ _ r₂ _ heq
      have := congrArg (shift (negR r₀)) heq
      simpa [hshift_left] using this
    · intro r' hr'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      refine ⟨shift (negR r₀) r', ?_, hshift_right r₀ r'⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : ψ r' = y + ψ (shift (negR r₀) r') := by
        conv_lhs => rw [← hshift_right r₀ r']
        rw [hψ_shift, hr₀]
      rw [hr'] at h1
      have h2 : y + 0 = y + ψ (shift (negR r₀) r') := by simpa using h1
      exact (add_left_cancel h2).symm
  have htotal : Q_prod ^ m = Fintype.card H * K₀ := by
    have hcard_dom : (Finset.univ : Finset (Fin m → Fin Q_prod)).card = Q_prod ^ m := by simp
    rw [← hcard_dom]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := ψ)
      (s := (Finset.univ : Finset (Fin m → Fin Q_prod))) (t := (Finset.univ : Finset H))
      (fun _ _ => Finset.mem_univ _)
    rw [hsum]
    simp_rw [hfib]
    simp [Finset.sum_const, smul_eq_mul]
  let A : Finset H := Fintype.piFinset (fun p : S => E p.1)
  have hfilt_eq :
      (Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r =>
          ∀ p ∈ S, Ideal.Quotient.mk p.asIdeal (boxElemOF K (fun i => (r i : ℤ))) ∈ E p) =
        (Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r => ψ r ∈ A) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (∀ p ∈ S, Ideal.Quotient.mk p.asIdeal (boxElemOF K (fun i => (r i : ℤ))) ∈ E p) ↔
      (fun p : S => Ideal.Quotient.mk p.1.asIdeal (boxElemOF K (fun i => (r i : ℤ)))) ∈
        Fintype.piFinset (fun p : S => E p.1)
    rw [Fintype.mem_piFinset]
    exact ⟨fun h p => h p.1 p.2, fun h p hp => h ⟨p, hp⟩⟩
  rw [hfilt_eq]
  have hcount_A :
      ((Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r => ψ r ∈ A)).card =
        A.card * K₀ := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := ψ)
      (s := (Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r => ψ r ∈ A)) (t := A)
      (fun r hr => (Finset.mem_filter.mp hr).2)
    rw [hsum]
    have hterm : ∀ y ∈ A,
        (((Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r => ψ r ∈ A)).filter
          (fun r => ψ r = y)).card = K₀ := by
      intro y hy
      rw [← hfib y]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hcardH : Fintype.card H = Q_prod := by
    change Fintype.card (∀ p : S, 𝓞 (realSubfield K) ⧸ p.1.asIdeal) = ∏ p ∈ S, Ideal.absNorm p.asIdeal
    rw [Fintype.card_pi, ← Finset.prod_coe_sort S (fun p => Ideal.absNorm p.asIdeal)]
    refine Finset.prod_congr rfl fun (p : S) _ => (absNorm_eq_fintype_card K p.1).symm
  have hcardA : A.card = ∏ p ∈ S, (E p).card := by
    change (Fintype.piFinset (fun p : S => E p.1)).card = ∏ p ∈ S, (E p).card
    rw [Fintype.card_piFinset]
    exact Finset.prod_coe_sort S (fun p => (E p).card)
  have hH_pos : (0 : ℝ) < (Q_prod : ℝ) := by exact_mod_cast hQ_pos
  have hprod_eq : (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) =
      (A.card : ℝ) / (Q_prod : ℝ) := by
    rw [Finset.prod_div_distrib, hcardA]
    simp only [Q_prod, Nat.cast_prod]
  rw [hprod_eq, hcount_A, Nat.cast_mul]
  have htotalR : (Q_prod : ℝ) ^ m = (Q_prod : ℝ) * (K₀ : ℝ) := by
    have : Q_prod ^ m = Q_prod * K₀ := hcardH ▸ htotal
    exact_mod_cast this
  rw [htotalR]
  have hne : (Q_prod : ℝ) ≠ 0 := ne_of_gt hH_pos
  calc (A.card : ℝ) * (K₀ : ℝ)
      = (A.card : ℝ) * (K₀ : ℝ) * ((Q_prod : ℝ) * (Q_prod : ℝ)⁻¹) := by
        rw [mul_inv_cancel₀ hne, mul_one]
    _ = (A.card : ℝ) / (Q_prod : ℝ) * ((Q_prod : ℝ) * (K₀ : ℝ)) := by
        rw [div_eq_mul_inv]; ring

private lemma card_box_filter_crt_le (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (N_F : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hS_pos : ∀ p ∈ S, 0 < Ideal.absNorm p.asIdeal)
    (E : ∀ p : HeightOneSpectrum (𝓞 (realSubfield K)), Finset (𝓞 (realSubfield K) ⧸ p.asIdeal)) :
    let m := Module.finrank ℚ (realSubfield K)
    let Q_prod : ℕ := ∏ p ∈ S, Ideal.absNorm p.asIdeal
    let M_side : ℕ := N_F / Q_prod + 1
    (((intBox (fun _ : Fin m => -(N_F : ℤ)) (fun _ => 2 * N_F + 1)).filter (fun v =>
        ∀ p ∈ S, Ideal.Quotient.mk p.asIdeal (boxElemOF K v) ∈ E p)).card : ℝ) ≤
      (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) *
        ((2 * M_side * Q_prod : ℕ) : ℝ) ^ m := by
  intro m Q_prod M_side
  have hQ_pos : 0 < Q_prod := Finset.prod_pos fun p hp => hS_pos p hp
  have hM_pos : 0 < 2 * M_side := Nat.mul_pos (by norm_num) (Nat.succ_pos _)
  have hNM : N_F < M_side * Q_prod := by
    have hdiv := Nat.div_add_mod N_F Q_prod
    have hmod := Nat.mod_lt N_F hQ_pos
    have : M_side * Q_prod = Q_prod * (N_F / Q_prod) + Q_prod := by
      simp only [M_side]; ring
    omega
  have hQ_mem : ∀ p ∈ S, (Q_prod : 𝓞 (realSubfield K)) ∈ p.asIdeal := by
    intro p hp
    have hdvd : Ideal.absNorm p.asIdeal ∣ Q_prod := Finset.dvd_prod_of_mem _ hp
    rcases hdvd with ⟨t, ht⟩
    rw [ht, Nat.cast_mul]
    exact p.asIdeal.mul_mem_right _ (Ideal.absNorm_mem p.asIdeal)
  set box := intBox (fun _ : Fin m => -(N_F : ℤ)) (fun _ => 2 * N_F + 1)
  let P_S : (Fin m → ℤ) → Prop :=
    fun v => ∀ p ∈ S, Ideal.Quotient.mk p.asIdeal (boxElemOF K v) ∈ E p
  have hper : ∀ v w : Fin m → ℤ, P_S (fun i => v i + (Q_prod : ℤ) * w i) ↔ P_S v := by
    intro v w
    have hbox : boxElemOF K (fun i => v i + (Q_prod : ℤ) * w i) =
        boxElemOF K v + (Q_prod : 𝓞 (realSubfield K)) * boxElemOF K w :=
      boxElemOF_add_nat_smul K v w Q_prod
    refine forall₂_congr fun p hp => ?_
    rw [hbox, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hQ_mem p hp),
        zero_mul, add_zero]
  let t (v : Fin m → ℤ) (i : Fin m) : ℕ := (v i + ((M_side * Q_prod : ℕ) : ℤ)).toNat
  let Φ (v : Fin m → ℤ) : (Fin m → Fin (2 * M_side)) × (Fin m → Fin Q_prod) :=
    (fun i => ⟨(t v i / Q_prod) % (2 * M_side), Nat.mod_lt _ hM_pos⟩,
     fun i => ⟨t v i % Q_prod, Nat.mod_lt _ hQ_pos⟩)
  have hdecomp : ∀ v ∈ box, ∀ i : Fin m,
      v i = ((Φ v).2 i : ℤ) + (Q_prod : ℤ) * (((Φ v).1 i : ℤ) - (M_side : ℤ)) := by
    intro v hv i
    have hvi := (Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hv) i))
    have hlo : -(N_F : ℤ) ≤ v i := hvi.1
    have hhi : v i ≤ (N_F : ℤ) := by push_cast at hvi; omega
    have hnonneg : 0 ≤ v i + ((M_side * Q_prod : ℕ) : ℤ) := by
      have : (N_F : ℤ) < ((M_side * Q_prod : ℕ) : ℤ) := by exact_mod_cast hNM
      omega
    have hlt : t v i < 2 * M_side * Q_prod := by
      have hto : (t v i : ℤ) = v i + ((M_side * Q_prod : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
      have hNMZ : (N_F : ℤ) < ((M_side * Q_prod : ℕ) : ℤ) := by exact_mod_cast hNM
      have : (t v i : ℤ) < ((2 * M_side * Q_prod : ℕ) : ℤ) := by
        push_cast at hNMZ hto ⊢
        rw [mul_assoc]
        linarith
      exact_mod_cast this
    have hdiv_lt : t v i / Q_prod < 2 * M_side := by
      by_contra hge
      push_neg at hge
      have h1 := Nat.mul_le_mul_right Q_prod hge
      have h2 := Nat.div_mul_le_self (t v i) Q_prod
      omega
    have h1 : ((Φ v).1 i : ℕ) = t v i / Q_prod := Nat.mod_eq_of_lt hdiv_lt
    have h2 : ((Φ v).2 i : ℕ) = t v i % Q_prod := rfl
    have hmd : (t v i : ℤ) = (Q_prod : ℤ) * ((t v i / Q_prod : ℕ) : ℤ) + ((t v i % Q_prod : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (t v i) Q_prod).symm
    have hto : (t v i : ℤ) = v i + ((M_side * Q_prod : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
    rw [h1, h2]
    push_cast at hto
    linear_combination hmd - hto
  set cube_good := (Finset.univ : Finset (Fin m → Fin Q_prod)).filter (fun r => P_S (fun i => (r i : ℤ)))
  have hcard_le : (box.filter P_S).card ≤
      ((Finset.univ : Finset (Fin m → Fin (2 * M_side))) ×ˢ cube_good).card := by
    refine Finset.card_le_card_of_injOn Φ ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
        cube_good, Finset.mem_filter]
      have hP := hv.2
      have hv_eq : v = fun i => ((Φ v).2 i : ℤ) + (Q_prod : ℤ) * (((Φ v).1 i : ℤ) - (M_side : ℤ)) :=
        funext (hdecomp v hv.1)
      rw [hv_eq] at hP
      exact (hper _ _).mp hP
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := hdecomp v₁ (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).1
      have h2 := hdecomp v₂ (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).1
      funext i
      rw [h1 i, h2 i, heq]
  have hcard_leR : ((box.filter P_S).card : ℝ) ≤ ((2 * M_side : ℕ) : ℝ) ^ m * (cube_good.card : ℝ) := by
    have hprod : ((Finset.univ : Finset (Fin m → Fin (2 * M_side))) ×ˢ cube_good).card =
        (2 * M_side) ^ m * cube_good.card := by
      simp [Finset.card_product]
    have hnat : (box.filter P_S).card ≤ (2 * M_side) ^ m * cube_good.card := hprod ▸ hcard_le
    exact_mod_cast hnat
  have hcrt : (cube_good.card : ℝ) =
      (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) * (Q_prod : ℝ) ^ m :=
    card_cube_filter_crt K S hS_pos E
  calc ((box.filter P_S).card : ℝ)
      ≤ ((2 * M_side : ℕ) : ℝ) ^ m * (cube_good.card : ℝ) := hcard_leR
    _ = ((2 * M_side : ℕ) : ℝ) ^ m *
          ((∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) * (Q_prod : ℝ) ^ m) := by
        rw [hcrt]
    _ = (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) *
          (((2 * M_side : ℕ) : ℝ) * (Q_prod : ℝ)) ^ m := by
        rw [mul_pow]; ring
    _ = (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) *
          ((2 * M_side * Q_prod : ℕ) : ℝ) ^ m := by
        push_cast; rfl

/-! ### Block `k`-th moment and first-moment overlap bound -/

private lemma block_overlap_mean_le
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (δ C_M C_coord : ℝ) (hδ : 0 < δ) (hCM : 1 ≤ C_M) (hCc : 0 < C_coord)
    (k : ℕ) (hk1 : 1 ≤ k) (hk_bound : (Module.finrank ℚ (realSubfield K) : ℝ) + 4 ≤ δ * (k : ℝ) / 4)
    (η : ℝ) (hη : 0 < η) (hηk : η * (k : ℝ) ≤ 1 / (Module.finrank ℚ K : ℝ))
    (n : ℕ) (hn : 2 ≤ n) (X : ℝ) (hX2 : 2 ≤ X) (Q₀ : ℕ) (hQ₀ : 1 ≤ Q₀)
    (Z : Finset ℂ) (hZ : Z.Nonempty) (useSecond : Bool)
    (hZ_prop : ∀ z ∈ Z, z ∈ K ∧ denomQ K ω z = Q₀ ∧ (Q₀ : ℝ) * heightH K ω n z < 2 * X)
    (hZ_inj : Set.InjOn (if useSecond then coord₂ ω else coord₁ ω) (↑Z : Set ℂ))
    (hZ_card : Real.sqrt (n : ℝ) / X ^ 4 ≤ (Z.card : ℝ))
    (hcoord_bd : ∀ (x : 𝓞 (realSubfield K)) (R : ℝ), 0 ≤ R →
      (∀ σ : realSubfield K →+* ℂ, ‖σ (x : realSubfield K)‖ ≤ R) →
      ∀ i : Fin (Module.finrank ℚ (realSubfield K)),
        |(((basisOF K).equivFun x i : ℤ) : ℝ)| ≤ C_coord * R)
    (Y : ℝ) (hXY : X ^ δ ≤ Y)
    (B_Y : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hBY_prop : ∀ p ∈ B_Y,
      Y < (Ideal.absNorm p.asIdeal : ℝ) ∧
      (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η ∧
      (Q₀ : 𝓞 (realSubfield K)) ∉ p.asIdeal ∧
      omegaDiffSqOF K hconj ω hωK hωint ∉ p.asIdeal)
    (hBY_mertens : ∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤ C_M) :
    let m := Module.finrank ℚ (realSubfield K)
    let C_box : ℝ := (4 * C_coord + 4) ^ m
    let C₁ : ℝ := max (C_box * (k : ℝ) ^ k * Real.exp C_M) 1
    (∑ z ∈ Z, ∑ z' ∈ Z,
      ∑ p ∈ B_Y, sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
        (Ideal.absNorm p.asIdeal : ℝ)) / ((Z.card : ℝ) ^ 2) ≤
      (C_M + C₁) * Y ^ (-(1 / 4 : ℝ)) := by
  intro m C_box C₁
  set d := Module.finrank ℚ K
  have hd : d = 2 * m := finrank_K_eq_two_mul K hconj ω hωK hωim
  have hm_pos : 0 < m := Module.finrank_pos
  have hX_pos : 0 < X := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hCM_pos : 0 < C_M := by linarith
  have hCbox_pos : 0 < C_box := by positivity
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow (by linarith) hδ.le) hXY
  have hY_pos : 0 < Y := by linarith
  have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr hZ.card_pos
  set B : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hB1 : 1 ≤ B := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
  have hB_pos : 0 < B := by linarith
  have hBm : B ^ m = Real.sqrt (n : ℝ) := by
    simp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
    congr 1
    rw [hd]
    push_cast
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (1 : ℝ) / (2 * (m : ℝ)) * (m : ℝ)
        = (1 / 2 : ℝ) * ((m : ℝ) / (m : ℝ)) := by ring
      _ = 1 / 2 := by rw [div_self hm_ne, mul_one]
  have hp_pos : ∀ p ∈ B_Y, 0 < Ideal.absNorm p.asIdeal := by
    intro p hp
    have hgt : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := lt_trans hY_pos (hBY_prop p hp).1
    exact_mod_cast hgt
  -- Bad residue sets E_p and indicators b_p
  let r₀ := fun p => resSide0 K hconj Q₀ p
  let r₁ := fun p => resSide1 K hconj Q₀ p
  let heavy : HeightOneSpectrum (𝓞 (realSubfield K)) → Finset ℂ := fun p =>
    Z.filter (fun z => (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 4 : ℝ)) <
      chosenFreq Z (r₀ p) (r₁ p) z)
  let E : ∀ p : HeightOneSpectrum (𝓞 (realSubfield K)), Finset (𝓞 (realSubfield K) ⧸ p.asIdeal) :=
    fun p => (heavy p).image (fun z => Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z))
  let b : HeightOneSpectrum (𝓞 (realSubfield K)) → ℂ → ℝ := fun p z =>
    if Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p then 1 else 0
  -- Bound |E_p| ≤ q_p^(1/2)
  have hE_card : ∀ p ∈ B_Y, ((E p).card : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) := by
    intro p hp
    have hq_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast hp_pos p hp
    have hcard_le : (E p).card ≤ ((heavy p).image (fun z => (r₀ p z, r₁ p z))).card := by
      refine card_image_le_card_image_of_eq (heavy p) _ _ fun z₁ hz₁ z₂ hz₂ heq => ?_
      have hz₁Z : z₁ ∈ Z := (Finset.mem_filter.mp hz₁).1
      have hz₂Z : z₂ ∈ Z := (Finset.mem_filter.mp hz₂).1
      have hpair := Prod.ext_iff.mp heq
      exact piInt_mk_eq_of_resSide_eq K hconj ω hωK hωint hωim Q₀ useSecond p
        (hBY_prop p hp).2.2.1 (hBY_prop p hp).2.2.2 z₁ z₂
        (hZ_prop z₁ hz₁Z).1 (hZ_prop z₁ hz₁Z).2.1 (hZ_prop z₂ hz₂Z).1 (hZ_prop z₂ hz₂Z).2.1
        hpair.1 hpair.2
    have hcard_leR : ((E p).card : ℝ) ≤ (((heavy p).image (fun z => (r₀ p z, r₁ p z))).card : ℝ) :=
      by exact_mod_cast hcard_le
    exact le_trans hcard_leR (card_heavy_pairs_le Z hZ (r₀ p) (r₁ p) _ hq_pos)
  -- Coordinate box containing all piInt z for z ∈ Z
  let N_F : ℕ := ⌈2 * C_coord * X * B⌉₊
  let v_of : ℂ → Fin m → ℤ := fun z => (basisOF K).equivFun (piInt K ω Q₀ useSecond z)
  have hv_inj : Set.InjOn v_of (↑Z : Set ℂ) := by
    have hpi := piInt_injOn K hconj ω hωK hωim Q₀ hQ₀ Z useSecond
      (fun z hz => ⟨(hZ_prop z hz).1, (hZ_prop z hz).2.1⟩) hZ_inj
    intro z₁ hz₁ z₂ hz₂ heq
    exact hpi hz₁ hz₂ ((basisOF K).equivFun.injective heq)
  have hv_in_box : ∀ z ∈ Z, v_of z ∈ intBox (fun _ : Fin m => -(N_F : ℤ)) (fun _ => 2 * N_F + 1) := by
    intro z hz
    rw [intBox, Fintype.mem_piFinset]
    intro i
    have hbd := hcoord_bd (piInt K ω Q₀ useSecond z) (2 * X * B) (by positivity)
      (fun σ => piInt_embedding_bound K ω n Q₀ hn X useSecond z (hZ_prop z hz).2.1
        (hZ_prop z hz).2.2 σ) i
    have hceil : 2 * C_coord * X * B ≤ (N_F : ℝ) := Nat.le_ceil _
    have habs : |((v_of z i : ℤ) : ℝ)| ≤ (N_F : ℝ) := by
      have : C_coord * (2 * X * B) = 2 * C_coord * X * B := by ring
      linarith
    have hle1 : -(N_F : ℝ) ≤ ((v_of z i : ℤ) : ℝ) := (abs_le.mp habs).1
    have hle2 : ((v_of z i : ℤ) : ℝ) ≤ (N_F : ℝ) := (abs_le.mp habs).2
    have hlo : -(N_F : ℤ) ≤ v_of z i := by exact_mod_cast hle1
    have hhi : v_of z i ≤ (N_F : ℤ) := by exact_mod_cast hle2
    rw [Finset.mem_Ico]
    constructor
    · exact hlo
    · push_cast; omega
  -- Joint moment bound for any S ⊆ B_Y with S.card ≤ k
  have hjoint : ∀ S ⊆ B_Y, S.card ≤ k →
      (∑ z ∈ Z, ∏ p ∈ S, b p z) / (Z.card : ℝ) ≤
        C_box * X ^ (m + 4) * ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro S hSB hSk
    have hS_pos : ∀ p ∈ S, 0 < Ideal.absNorm p.asIdeal := fun p hp => hp_pos p (hSB hp)
    set Q_prod : ℕ := ∏ p ∈ S, Ideal.absNorm p.asIdeal
    set M_side : ℕ := N_F / Q_prod + 1
    have hQ_pos : 0 < Q_prod := Finset.prod_pos hS_pos
    have hQ_le_B : (Q_prod : ℝ) ≤ B := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hnη1 : 1 ≤ (n : ℝ) ^ η := Real.one_le_rpow hn1 hη.le
      calc (Q_prod : ℝ)
          = ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) := by simp [Q_prod]
        _ ≤ ∏ _p ∈ S, (n : ℝ) ^ η := prod_le_prod_nonneg S _ _
            (fun p _ => Nat.cast_nonneg _) (fun p hp => (hBY_prop p (hSB hp)).2.1)
        _ = ((n : ℝ) ^ η) ^ S.card := by simp
        _ ≤ ((n : ℝ) ^ η) ^ k := pow_le_pow_of_one_le_real hnη1 hSk
        _ = (n : ℝ) ^ (η * (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hηk
    have hside_le : ((2 * M_side * Q_prod : ℕ) : ℝ) ≤ (4 * C_coord + 4) * X * B := by
      have hMQ_le : M_side * Q_prod ≤ N_F + Q_prod := by
        have h1 := Nat.div_mul_le_self N_F Q_prod
        have : M_side * Q_prod = (N_F / Q_prod) * Q_prod + Q_prod := by
          simp only [M_side]; ring
        omega
      have hNF_lt : (N_F : ℝ) < 2 * C_coord * X * B + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1XB : 1 ≤ X * B := by nlinarith
      have hBXB : B ≤ X * B := by nlinarith
      have h2MQ : ((2 * M_side * Q_prod : ℕ) : ℝ) ≤ 2 * ((N_F : ℝ) + (Q_prod : ℝ)) := by
        have : 2 * M_side * Q_prod ≤ 2 * (N_F + Q_prod) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2 hMQ_le
        exact_mod_cast this
      have hrew : (4 * C_coord + 4) * X * B = 2 * (2 * C_coord * X * B) + 4 * (X * B) := by ring
      linarith
    -- Relate sum over Z to filtered box count
    have hsum_eq : (∑ z ∈ Z, ∏ p ∈ S, b p z) =
        ((Z.filter (fun z => ∀ p ∈ S,
          Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p)).card : ℝ) := by
      have h1 : ∀ z ∈ Z, (∏ p ∈ S, b p z) =
          if ∀ p ∈ S, Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p then 1 else 0 :=
        fun z _ => prod_ite_one_zero S _
      rw [Finset.sum_congr rfl h1, sum_ite_one_zero]
    set box := intBox (fun _ : Fin m => -(N_F : ℤ)) (fun _ => 2 * N_F + 1)
    have hZ_le_box :
        (Z.filter (fun z => ∀ p ∈ S,
          Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p)).card ≤
        (box.filter (fun v => ∀ p ∈ S, Ideal.Quotient.mk p.asIdeal (boxElemOF K v) ∈ E p)).card := by
      refine Finset.card_le_card_of_injOn v_of ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, Finset.mem_filter] at hz ⊢
        refine ⟨hv_in_box z hz.1, fun p hp => ?_⟩
        have hboxv : boxElemOF K (v_of z) = piInt K ω Q₀ useSecond z :=
          (basisOF K).equivFun.symm_apply_apply _
        rw [hboxv]
        exact hz.2 p hp
      · exact hv_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hbox_le := card_box_filter_crt_le K N_F S hS_pos E
    have hdens_le : (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤
        ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine prod_le_prod_nonneg S _ _ (fun p _ => by positivity) fun p hp => ?_
      have hq_pos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast hS_pos p hp
      calc ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)
          ≤ (Ideal.absNorm p.asIdeal : ℝ) ^ (1 / 2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) :=
            div_le_div_of_nonneg_right (hE_card p (hSB hp)) hq_pos.le
        _ = (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hq_pos]
            congr 1
            norm_num
    have hnum_le : (∑ z ∈ Z, ∏ p ∈ S, b p z) ≤
        C_box * X ^ m * Real.sqrt (n : ℝ) *
          ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [hsum_eq]
      have h1 : ((Z.filter (fun z => ∀ p ∈ S,
          Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p)).card : ℝ) ≤
          ((box.filter (fun v => ∀ p ∈ S,
            Ideal.Quotient.mk p.asIdeal (boxElemOF K v) ∈ E p)).card : ℝ) := by
        exact_mod_cast hZ_le_box
      have hpow_le : ((2 * M_side * Q_prod : ℕ) : ℝ) ^ m ≤ C_box * X ^ m * Real.sqrt (n : ℝ) := by
        calc ((2 * M_side * Q_prod : ℕ) : ℝ) ^ m
            ≤ ((4 * C_coord + 4) * X * B) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hside_le m
          _ = C_box * X ^ m * B ^ m := by simp only [C_box, mul_pow]
          _ = C_box * X ^ m * Real.sqrt (n : ℝ) := by rw [hBm]
      have hprod_nonneg : 0 ≤ ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc ((Z.filter (fun z => ∀ p ∈ S,
              Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p)).card : ℝ)
          ≤ ((box.filter (fun v => ∀ p ∈ S,
              Ideal.Quotient.mk p.asIdeal (boxElemOF K v) ∈ E p)).card : ℝ) := h1
        _ ≤ (∏ p ∈ S, ((E p).card : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) *
              ((2 * M_side * Q_prod : ℕ) : ℝ) ^ m := hbox_le
        _ ≤ (∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) *
              (C_box * X ^ m * Real.sqrt (n : ℝ)) :=
            mul_le_mul hdens_le hpow_le (by positivity) hprod_nonneg
        _ = C_box * X ^ m * Real.sqrt (n : ℝ) *
              ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    have hX4_pos : 0 < X ^ 4 := by positivity
    have hX4_ne : X ^ 4 ≠ 0 := ne_of_gt hX4_pos
    rw [div_le_iff₀ hZ_pos]
    calc (∑ z ∈ Z, ∏ p ∈ S, b p z)
        ≤ C_box * X ^ m * Real.sqrt (n : ℝ) *
            ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) := hnum_le
      _ = (C_box * X ^ (m + 4) * ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) *
            (Real.sqrt (n : ℝ) / X ^ 4) := by
          rw [pow_add]
          calc C_box * X ^ m * Real.sqrt (n : ℝ) *
                ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))
              = C_box * X ^ m * Real.sqrt (n : ℝ) *
                  (∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) *
                  (X ^ 4 * (X ^ 4)⁻¹) := by rw [mul_inv_cancel₀ hX4_ne, mul_one]
            _ = (C_box * (X ^ m * X ^ 4) *
                  ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) *
                  (Real.sqrt (n : ℝ) / X ^ 4) := by rw [div_eq_mul_inv]; ring
      _ ≤ (C_box * X ^ (m + 4) * ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) *
            (Z.card : ℝ) := by
          refine mul_le_mul_of_nonneg_left hZ_card ?_
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ =>
            Real.rpow_nonneg (Nat.cast_nonneg _) _)
  -- k-th moment of ∑_{p ∈ B_Y} b_p(z) / q_p
  let X_Y : ℂ → ℝ := fun z => ∑ p ∈ B_Y, b p z * (Ideal.absNorm p.asIdeal : ℝ)⁻¹
  have hXY_nonneg : ∀ z ∈ Z, 0 ≤ X_Y z := fun z _ =>
    Finset.sum_nonneg fun p _ => mul_nonneg (by simp only [b]; split_ifs <;> norm_num) (by positivity)
  have hmom_k :
      (∑ z ∈ Z, (X_Y z) ^ k) / (Z.card : ℝ) ≤
        C_box * (k : ℝ) ^ k * Real.exp C_M * X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k := by
    set Pk := Fintype.piFinset (fun _ : Fin k => B_Y)
    have hexpand : ∀ z ∈ Z, (X_Y z) ^ k =
        ∑ f ∈ Pk, (∏ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹) *
          (∏ p ∈ Finset.univ.image f, b p z) := by
      intro z _
      rw [show X_Y z = ∑ p ∈ B_Y, b p z * (Ideal.absNorm p.asIdeal : ℝ)⁻¹ from rfl]
      rw [sum_pow_eq_sum_piFinset]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, mul_comm]
      congr 1
      simp only [b]
      rw [prod_ite_one_zero, prod_ite_one_zero]
      by_cases hP : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          Ideal.Quotient.mk (f i).asIdeal (piInt K ω Q₀ useSecond z) ∈ E (f i)
      · have hQ : ∀ p ∈ Finset.univ.image f,
            Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          exact hP i (Finset.mem_univ i)
        rw [if_pos hP, if_pos hQ]
      · have hQ : ¬ ∀ p ∈ Finset.univ.image f,
            Ideal.Quotient.mk p.asIdeal (piInt K ω Q₀ useSecond z) ∈ E p := by
          intro hQ
          apply hP
          intro i _
          exact hQ (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
        rw [if_neg hP, if_neg hQ]
    have havg_eq : (∑ z ∈ Z, (X_Y z) ^ k) / (Z.card : ℝ) =
        ∑ f ∈ Pk, (∏ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹) *
          ((∑ z ∈ Z, ∏ p ∈ Finset.univ.image f, b p z) / (Z.card : ℝ)) := by
      rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [havg_eq]
    have hterm_le : ∀ f ∈ Pk,
        (∏ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹) *
            ((∑ z ∈ Z, ∏ p ∈ Finset.univ.image f, b p z) / (Z.card : ℝ)) ≤
          C_box * X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k *
            ∏ p ∈ Finset.univ.image f, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
      intro f hf
      have hfB : ∀ i : Fin k, f i ∈ B_Y := Fintype.mem_piFinset.mp hf
      set S := Finset.univ.image f
      have hSB : S ⊆ B_Y := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact hfB i
      have hSk : S.card ≤ k := le_trans Finset.card_image_le (by simp)
      have hq_inv_le : ∀ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹ ≤ Y⁻¹ := fun i =>
        inv_anti₀ hY_pos (hBY_prop (f i) (hfB i)).1.le
      have hprod_f := prod_le_prod_image_mul_inv_pow k f (fun p => (Ideal.absNorm p.asIdeal : ℝ)⁻¹)
        Y hY_pos (fun i => by positivity) hq_inv_le
      have hhalf_le : ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (Y ^ (-(1 / 2 : ℝ))) ^ S.card := by
        calc ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))
            ≤ ∏ _p ∈ S, Y ^ (-(1 / 2 : ℝ)) :=
              prod_le_prod_nonneg S _ _ (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (fun p hp => Real.rpow_le_rpow_of_nonpos hY_pos (hBY_prop p (hSB hp)).1.le (by norm_num))
          _ = (Y ^ (-(1 / 2 : ℝ))) ^ S.card := by simp
      have hY_inv_le : Y⁻¹ ≤ Y ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      have hY_pow : (Y⁻¹) ^ (k - S.card) * (Y ^ (-(1 / 2 : ℝ))) ^ S.card ≤
          (Y ^ (-(1 / 2 : ℝ))) ^ k := by
        calc (Y⁻¹) ^ (k - S.card) * (Y ^ (-(1 / 2 : ℝ))) ^ S.card
            ≤ (Y ^ (-(1 / 2 : ℝ))) ^ (k - S.card) * (Y ^ (-(1 / 2 : ℝ))) ^ S.card :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hY_inv_le _) (by positivity)
          _ = (Y ^ (-(1 / 2 : ℝ))) ^ (k - S.card + S.card) := (pow_add _ _ _).symm
          _ = (Y ^ (-(1 / 2 : ℝ))) ^ k := by rw [Nat.sub_add_cancel hSk]
      have hprod_nonneg : 0 ≤ ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ :=
        Finset.prod_nonneg fun p _ => by positivity
      calc (∏ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹) *
              ((∑ z ∈ Z, ∏ p ∈ S, b p z) / (Z.card : ℝ))
          ≤ (∏ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹) *
              (C_box * X ^ (m + 4) * ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hjoint S hSB hSk) (Finset.prod_nonneg fun _ _ => by positivity)
        _ = C_box * X ^ (m + 4) *
              ((∏ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹) *
                (∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 2 : ℝ)))) := by ring
        _ ≤ C_box * X ^ (m + 4) *
              (((∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) * (Y⁻¹) ^ (k - S.card)) *
                (Y ^ (-(1 / 2 : ℝ))) ^ S.card) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hprod_f hhalf_le
                (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
                (mul_nonneg hprod_nonneg (by positivity)))
              (by positivity)
        _ = C_box * X ^ (m + 4) *
              ((∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) *
                ((Y⁻¹) ^ (k - S.card) * (Y ^ (-(1 / 2 : ℝ))) ^ S.card)) := by ring
        _ ≤ C_box * X ^ (m + 4) *
              ((∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) * (Y ^ (-(1 / 2 : ℝ))) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_pow hprod_nonneg) (by positivity)
        _ = C_box * X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k *
              ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by ring
    -- Sum over f ∈ Pk by grouping on S = Finset.univ.image f
    have hsum_Pk : ∑ f ∈ Pk, ∏ p ∈ Finset.univ.image f, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
        (k : ℝ) ^ k * Real.exp C_M := by
      have hmaps : ∀ f ∈ Pk, Finset.univ.image f ∈ B_Y.powerset := by
        intro f hf
        rw [Finset.mem_powerset]
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact Fintype.mem_piFinset.mp hf i
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib_S : ∀ S ∈ B_Y.powerset,
          ∑ f ∈ Pk.filter (fun f => Finset.univ.image f = S),
              ∏ p ∈ Finset.univ.image f, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ ≤
            (k : ℝ) ^ k * ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
        intro S _
        have hconst : ∑ f ∈ Pk.filter (fun f => Finset.univ.image f = S),
            ∏ p ∈ Finset.univ.image f, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ =
            ((Pk.filter (fun f => Finset.univ.image f = S)).card : ℝ) *
              ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
          rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2]),
              Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
        rcases (Pk.filter (fun f => Finset.univ.image f = S)).eq_empty_or_nonempty with hemp | ⟨f₀, hf₀⟩
        · rw [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hSk : S.card ≤ k := by
            rw [← (Finset.mem_filter.mp hf₀).2]
            exact le_trans Finset.card_image_le (by simp)
          have hsub : Pk.filter (fun f => Finset.univ.image f = S) ⊆
              Fintype.piFinset (fun _ : Fin k => S) := by
            intro f hf
            rw [Fintype.mem_piFinset]
            intro i
            rw [← (Finset.mem_filter.mp hf).2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)
          have hcard : (Pk.filter (fun f => Finset.univ.image f = S)).card ≤ k ^ k := by
            calc (Pk.filter (fun f => Finset.univ.image f = S)).card
                ≤ (Fintype.piFinset (fun _ : Fin k => S)).card := Finset.card_le_card hsub
              _ = S.card ^ k := by simp [Fintype.card_piFinset]
              _ ≤ k ^ k := Nat.pow_le_pow_left hSk k
          exact_mod_cast hcard
      calc ∑ S ∈ B_Y.powerset, ∑ f ∈ Pk.filter (fun f => Finset.univ.image f = S),
              ∏ p ∈ Finset.univ.image f, (Ideal.absNorm p.asIdeal : ℝ)⁻¹
          ≤ ∑ S ∈ B_Y.powerset, (k : ℝ) ^ k * ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ :=
            Finset.sum_le_sum hfib_S
        _ = (k : ℝ) ^ k * ∑ S ∈ B_Y.powerset, ∏ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
        _ = (k : ℝ) ^ k * ∏ p ∈ B_Y, (1 + (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
            rw [prod_one_add_eq_sum_powerset]
        _ ≤ (k : ℝ) ^ k * ∏ p ∈ B_Y, Real.exp ((Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
            refine mul_le_mul_of_nonneg_left (prod_le_prod_nonneg B_Y _ _ (fun p _ => by positivity)
              fun p _ => ?_) (by positivity)
            rw [add_comm]
            exact Real.add_one_le_exp _
        _ = (k : ℝ) ^ k * Real.exp (∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) := by
            rw [← Real.exp_sum]
        _ ≤ (k : ℝ) ^ k * Real.exp C_M :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hBY_mertens) (by positivity)
    calc ∑ f ∈ Pk, (∏ i : Fin k, (Ideal.absNorm (f i).asIdeal : ℝ)⁻¹) *
            ((∑ z ∈ Z, ∏ p ∈ Finset.univ.image f, b p z) / (Z.card : ℝ))
        ≤ ∑ f ∈ Pk, C_box * X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k *
            ∏ p ∈ Finset.univ.image f, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ :=
          Finset.sum_le_sum hterm_le
      _ = C_box * X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k *
            ∑ f ∈ Pk, ∏ p ∈ Finset.univ.image f, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ C_box * X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k * ((k : ℝ) ^ k * Real.exp C_M) :=
          mul_le_mul_of_nonneg_left hsum_Pk (by positivity)
      _ = C_box * (k : ℝ) ^ k * Real.exp C_M * X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k := by ring
  -- Absorb X^(m+4) into Y^(k/4) and take k-th roots via power comparison
  have hX_absorb : X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k ≤ (Y ^ (-(1 / 4 : ℝ))) ^ k := by
    have hX0 : 0 ≤ X := by linarith
    have hX_le : X ^ (m + 4) ≤ (Y ^ (1 / 4 : ℝ)) ^ k := by
      calc X ^ (m + 4)
          = X ^ ((m + 4 : ℕ) : ℝ) := (Real.rpow_natCast X (m + 4)).symm
        _ ≤ X ^ (δ * (k : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        _ = (X ^ δ) ^ ((1 / 4 : ℝ) * (k : ℝ)) := by
            rw [← Real.rpow_mul hX0]; congr 1; ring
        _ ≤ Y ^ ((1 / 4 : ℝ) * (k : ℝ)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hX0 δ) hXY (by positivity)
        _ = (Y ^ (1 / 4 : ℝ)) ^ (k : ℝ) := Real.rpow_mul hY_pos.le (1 / 4 : ℝ) (k : ℝ)
        _ = (Y ^ (1 / 4 : ℝ)) ^ k := Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) k
    calc X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k
        ≤ (Y ^ (1 / 4 : ℝ)) ^ k * (Y ^ (-(1 / 2 : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_right hX_le (by positivity)
      _ = (Y ^ (1 / 4 : ℝ) * Y ^ (-(1 / 2 : ℝ))) ^ k := (mul_pow _ _ _).symm
      _ = (Y ^ (-(1 / 4 : ℝ))) ^ k := by
          rw [← Real.rpow_add hY_pos]
          congr 2
          norm_num
  have havg_XY : (∑ z ∈ Z, X_Y z) / (Z.card : ℝ) ≤ C₁ * Y ^ (-(1 / 4 : ℝ)) := by
    have hC1_ge1 : 1 ≤ C₁ := le_max_right _ _
    have hC_le_C1k : C_box * (k : ℝ) ^ k * Real.exp C_M ≤ C₁ ^ k :=
      le_trans (le_max_left _ _) (le_self_pow₀ hC1_ge1 (by omega))
    have hpow : ((∑ z ∈ Z, X_Y z) / (Z.card : ℝ)) ^ k ≤ (C₁ * Y ^ (-(1 / 4 : ℝ))) ^ k := by
      calc ((∑ z ∈ Z, X_Y z) / (Z.card : ℝ)) ^ k
          ≤ (∑ z ∈ Z, (X_Y z) ^ k) / (Z.card : ℝ) := avg_pow_le_avg_rpow Z hZ X_Y hXY_nonneg k hk1
        _ ≤ C_box * (k : ℝ) ^ k * Real.exp C_M * (X ^ (m + 4) * (Y ^ (-(1 / 2 : ℝ))) ^ k) := by
            rw [← mul_assoc]
            exact hmom_k
        _ ≤ C_box * (k : ℝ) ^ k * Real.exp C_M * (Y ^ (-(1 / 4 : ℝ))) ^ k :=
            mul_le_mul_of_nonneg_left hX_absorb (by positivity)
        _ ≤ C₁ ^ k * (Y ^ (-(1 / 4 : ℝ))) ^ k :=
            mul_le_mul_of_nonneg_right hC_le_C1k (by positivity)
        _ = (C₁ * Y ^ (-(1 / 4 : ℝ))) ^ k := (mul_pow _ _ _).symm
    exact le_of_pow_le_pow_real (by positivity) hk1 hpow
  -- Bound chosenFreq by q^(-1/4) + b_p and pass to sideOverlap
  have hchosen_le : ∀ p ∈ B_Y, ∀ z ∈ Z,
      chosenFreq Z (r₀ p) (r₁ p) z ≤ Y ^ (-(1 / 4 : ℝ)) + b p z := by
    intro p hp z hz
    have hq_le : (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Y ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hY_pos (hBY_prop p hp).1.le (by norm_num)
    by_cases hlt : (Ideal.absNorm p.asIdeal : ℝ) ^ (-(1 / 4 : ℝ)) <
        chosenFreq Z (r₀ p) (r₁ p) z
    · have hz_heavy : z ∈ heavy p := Finset.mem_filter.mpr ⟨hz, hlt⟩
      have hb1 : b p z = 1 := if_pos (Finset.mem_image_of_mem _ hz_heavy)
      have hfreq_le1 : chosenFreq Z (r₀ p) (r₁ p) z ≤ 1 := by
        have hrf : resFreq Z (r₀ p) z ≤ 1 := by
          unfold resFreq
          rw [div_le_one hZ_pos]
          exact_mod_cast Finset.card_filter_le Z _
        exact le_trans (min_le_left _ _) hrf
      rw [hb1]
      have : 0 ≤ Y ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hY_pos.le _
      linarith
    · push_neg at hlt
      have hb0 : 0 ≤ b p z := by simp only [b]; split_ifs <;> norm_num
      linarith
  calc (∑ z ∈ Z, ∑ z' ∈ Z,
          ∑ p ∈ B_Y, sideOverlap Z (r₀ p) (r₁ p) z z' / (Ideal.absNorm p.asIdeal : ℝ)) /
          ((Z.card : ℝ) ^ 2)
      = ∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ *
          ((∑ z ∈ Z, ∑ z' ∈ Z, sideOverlap Z (r₀ p) (r₁ p) z z') / ((Z.card : ℝ) ^ 2)) := by
        have hswap :
            (∑ z ∈ Z, ∑ z' ∈ Z,
              ∑ p ∈ B_Y, sideOverlap Z (r₀ p) (r₁ p) z z' / (Ideal.absNorm p.asIdeal : ℝ)) =
            ∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ *
              ∑ z ∈ Z, ∑ z' ∈ Z, sideOverlap Z (r₀ p) (r₁ p) z z' := by
          trans ∑ z ∈ Z, ∑ p ∈ B_Y, ∑ z' ∈ Z,
              sideOverlap Z (r₀ p) (r₁ p) z z' / (Ideal.absNorm p.asIdeal : ℝ)
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z' _ => ?_
            ring
        rw [hswap, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => by rw [mul_div_assoc]
    _ ≤ ∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ *
          ((∑ z ∈ Z, chosenFreq Z (r₀ p) (r₁ p) z) / (Z.card : ℝ)) :=
        Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (avg_sideOverlap_le_avg_chosenFreq Z hZ (r₀ p) (r₁ p))
            (by positivity)
    _ = (∑ z ∈ Z, ∑ p ∈ B_Y, chosenFreq Z (r₀ p) (r₁ p) z * (Ideal.absNorm p.asIdeal : ℝ)⁻¹) /
          (Z.card : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul]
        ring
    _ ≤ (∑ z ∈ Z, ∑ p ∈ B_Y, (Y ^ (-(1 / 4 : ℝ)) + b p z) * (Ideal.absNorm p.asIdeal : ℝ)⁻¹) /
          (Z.card : ℝ) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_right (hchosen_le p hp z hz) (by positivity)) hZ_pos.le
    _ = (∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) * Y ^ (-(1 / 4 : ℝ)) +
          (∑ z ∈ Z, X_Y z) / (Z.card : ℝ) := by
        have hsplit :
            (∑ z ∈ Z, ∑ p ∈ B_Y, (Y ^ (-(1 / 4 : ℝ)) + b p z) * (Ideal.absNorm p.asIdeal : ℝ)⁻¹) =
            (Z.card : ℝ) * ((∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) * Y ^ (-(1 / 4 : ℝ))) +
              ∑ z ∈ Z, X_Y z := by
          have h1 : ∀ z ∈ Z,
              (∑ p ∈ B_Y, (Y ^ (-(1 / 4 : ℝ)) + b p z) * (Ideal.absNorm p.asIdeal : ℝ)⁻¹) =
              (∑ p ∈ B_Y, (Ideal.absNorm p.asIdeal : ℝ)⁻¹) * Y ^ (-(1 / 4 : ℝ)) + X_Y z := by
            intro z _
            simp only [X_Y, add_mul, Finset.sum_add_distrib]
            rw [← Finset.mul_sum, mul_comm (Y ^ (-(1 / 4 : ℝ)))]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hsplit, add_div, div_eq_mul_inv, mul_comm (Z.card : ℝ), mul_assoc,
            mul_inv_cancel₀ (ne_of_gt hZ_pos), mul_one]
    _ ≤ C_M * Y ^ (-(1 / 4 : ℝ)) + C₁ * Y ^ (-(1 / 4 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hBY_mertens (Real.rpow_nonneg hY_pos.le _)) havg_XY
    _ = (C_M + C₁) * Y ^ (-(1 / 4 : ℝ)) := by ring

/-! ### Main Theorem (Step 1) -/

/-- Step 1 main theorem (`eq:cover-overlap`): for fixed `(K, ω, δ, C_M, ε', J)`, there exist
`k ≥ 1` and `η₁ > 0` (with `η₁ * k < 1 / (2 d)`) such that for every `0 < η ≤ η₁`, for large
enough `X` and `n` (`X ≤ J √(log 2n)`), the side-choice overlap exponential moment is at most `1 + ε'`. -/
theorem step1_overlap_exp_bound
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K) (hnr : Nonreal K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (δ C_M ε' J : ℝ) (hδ : 0 < δ) (hCM : 1 ≤ C_M) (hε' : 0 < ε') (hJ : 1 ≤ J) :
    ∃ (k : ℕ) (η₁ : ℝ), 1 ≤ k ∧ 0 < η₁ ∧
      η₁ * (k : ℝ) < 1 / (2 * (Module.finrank ℚ K : ℝ)) ∧
      ∀ (η : ℝ), 0 < η → η ≤ η₁ →
      ∃ (X₁ : ℝ) (n₁ : ℕ), 2 ≤ X₁ ∧ 2 ≤ n₁ ∧
        ∀ (n : ℕ), n₁ ≤ n →
        ∀ (X : ℝ), X₁ ≤ X → X ≤ J * Real.sqrt (Real.log (2 * n)) →
        ∀ (Q₀ : ℕ), 1 ≤ Q₀ → (Q₀ : ℝ) < 2 * X →
        ∀ (Z : Finset ℂ), Z.Nonempty →
        ∀ (useSecond : Bool)
          (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K)))),
          (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
            X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) ∧
            (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η ∧
            (Q₀ : 𝓞 (realSubfield K)) ∉ p.asIdeal) →
          (∀ Y : ℝ, X ^ δ ≤ Y →
            ∑ p ∈ T.filter (fun p =>
              Y < (Ideal.absNorm p.asIdeal : ℝ) ∧ (Ideal.absNorm p.asIdeal : ℝ) ≤ Y ^ 2),
              ((Ideal.absNorm p.asIdeal : ℝ)⁻¹) ≤ C_M) →
          (∀ z ∈ Z, z ∈ K ∧ denomQ K ω z = Q₀ ∧ (Q₀ : ℝ) * heightH K ω n z < 2 * X) →
          Set.InjOn (if useSecond then coord₂ ω else coord₁ ω) (↑Z : Set ℂ) →
          Real.sqrt (n : ℝ) / X ^ 4 ≤ (Z.card : ℝ) →
          (∑ z ∈ Z, ∑ z' ∈ Z,
            Real.exp (2 * ∑ p ∈ T,
              sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
                (Ideal.absNorm p.asIdeal : ℝ))) / ((Z.card : ℝ) ^ 2) ≤ 1 + ε' := by
  set m := Module.finrank ℚ (realSubfield K)
  set d := Module.finrank ℚ K
  have hm_pos : 0 < m := Module.finrank_pos
  have hd : d = 2 * m := finrank_K_eq_two_mul K hconj ω hωK hωim
  have hd_pos : 0 < d := by omega
  have hCM_pos : 0 < C_M := by linarith
  rcases basisOF_coord_bound K with ⟨C_coord, hCc, hcoord_bd⟩
  rcases exists_pos_nat_mul_eq K (omegaDiffSqOF K hconj ω hωK hωint)
    (omegaDiffSqOF_ne_zero K hconj ω hωK hωint hωim) with ⟨c_ω, d_ω, hc_ω_pos, hcd_ω⟩
  let k : ℕ := max 1 ⌈4 * ((m : ℝ) + 4) / δ⌉₊
  have hk1 : 1 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hk_bound : (m : ℝ) + 4 ≤ δ * (k : ℝ) / 4 := by
    have hle_nat : ⌈4 * ((m : ℝ) + 4) / δ⌉₊ ≤ k := le_max_right 1 _
    have hceil : 4 * ((m : ℝ) + 4) / δ ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hle_nat)
    have hmul : 4 * ((m : ℝ) + 4) ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).mp hceil
    linarith
  let η₁ : ℝ := 1 / (4 * (d : ℝ) * (k : ℝ))
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₁_lt : η₁ * (k : ℝ) < 1 / (2 * (d : ℝ)) := by
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have heq : η₁ * (k : ℝ) = 1 / (4 * (d : ℝ)) := by
      simp only [η₁]
      calc 1 / (4 * (d : ℝ) * (k : ℝ)) * (k : ℝ)
          = (1 / (4 * (d : ℝ))) * ((k : ℝ) / (k : ℝ)) := by ring
        _ = 1 / (4 * (d : ℝ)) := by rw [div_self hk_ne, mul_one]
    rw [heq]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  refine ⟨k, η₁, hk1, hη₁_pos, hη₁_lt, ?_⟩
  intro η hη hη_le
  have hηk : η * (k : ℝ) ≤ 1 / (d : ℝ) := by
    have h1 : η * (k : ℝ) ≤ η₁ * (k : ℝ) := mul_le_mul_of_nonneg_right hη_le (Nat.cast_nonneg k)
    have h2 : 1 / (2 * (d : ℝ)) ≤ 1 / (d : ℝ) :=
      one_div_le_one_div_of_le hd_posR (by linarith)
    linarith
  let C_box : ℝ := (4 * C_coord + 4) ^ m
  let C₁ : ℝ := max (C_box * (k : ℝ) ^ k * Real.exp C_M) 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  let A : ℝ := min (1 / 2) (ε' / (4 * (C_M + C₁)))
  have hA_pos : 0 < A := lt_min (by norm_num) (by positivity)
  let N_ω : ℕ := c_ω ^ m
  let X₁ : ℝ := max 2 (max (((N_ω : ℝ) + 1) ^ (1 / δ)) ((Real.exp (2 * C_M) / A) ^ (4 / δ)))
  refine ⟨X₁, 2, le_max_left _ _, le_rfl, ?_⟩
  intro n hn X hX1 _hX_up Q₀ hQ₀ _hQ₀_lt Z hZ useSecond T hT hMertens hZ_prop hZ_inj hZ_card
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX1
  have hX_pos : 0 < X := by linarith
  -- No prime in T divides omegaDiffSqOF
  have hD_not_mem : ∀ p ∈ T, omegaDiffSqOF K hconj ω hωK hωint ∉ p.asIdeal := by
    intro p hp hmem
    have hc_mem : (c_ω : 𝓞 (realSubfield K)) ∈ p.asIdeal := by
      rw [← hcd_ω]
      exact p.asIdeal.mul_mem_right d_ω hmem
    have hleN : Ideal.absNorm p.asIdeal ≤ N_ω :=
      absNorm_le_pow_of_nat_mem K p c_ω hc_ω_pos hc_mem
    have hX_lb : ((N_ω : ℝ) + 1) ^ (1 / δ) ≤ X :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX1
    have hXδ_gt : (N_ω : ℝ) < X ^ δ := by
      have h1 : (N_ω : ℝ) + 1 ≤ X ^ δ := by
        calc (N_ω : ℝ) + 1
            = ((N_ω : ℝ) + 1) ^ ((1 / δ) * δ) := by
              rw [one_div_mul_cancel (ne_of_gt hδ), Real.rpow_one]
          _ = (((N_ω : ℝ) + 1) ^ (1 / δ)) ^ δ := Real.rpow_mul (by positivity) _ _
          _ ≤ X ^ δ := Real.rpow_le_rpow (by positivity) hX_lb hδ.le
      linarith
    have hp_gt : X ^ δ < (Ideal.absNorm p.asIdeal : ℝ) := (hT p hp).2.1
    have hleNR : (Ideal.absNorm p.asIdeal : ℝ) ≤ (N_ω : ℝ) := by exact_mod_cast hleN
    linarith
  -- Geometric decay ratio r = exp(2 C_M) * X^(-δ/4) ≤ A
  let r : ℝ := Real.exp (2 * C_M) * X ^ (-(δ / 4))
  have hr0 : 0 ≤ r := by positivity
  have hr_le_A : r ≤ A := by
    have hX_lb : (Real.exp (2 * C_M) / A) ^ (4 / δ) ≤ X :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX1
    have hM_le : Real.exp (2 * C_M) / A ≤ X ^ (δ / 4) := by
      calc Real.exp (2 * C_M) / A
          = (Real.exp (2 * C_M) / A) ^ ((4 / δ) * (δ / 4)) := by
            have h1 : (4 / δ) * (δ / 4) = 1 := by
              calc (4 / δ) * (δ / 4) = δ / δ := by ring
                _ = 1 := div_self (ne_of_gt hδ)
            rw [h1, Real.rpow_one]
        _ = ((Real.exp (2 * C_M) / A) ^ (4 / δ)) ^ (δ / 4) := Real.rpow_mul (by positivity) _ _
        _ ≤ X ^ (δ / 4) := Real.rpow_le_rpow (by positivity) hX_lb (by positivity)
    have hinv : X ^ (δ / 4) * X ^ (-(δ / 4)) = 1 := by
      rw [← Real.rpow_add hX_pos, add_neg_cancel, Real.rpow_zero]
    calc r = (A * A⁻¹) * Real.exp (2 * C_M) * X ^ (-(δ / 4)) := by
          rw [mul_inv_cancel₀ (ne_of_gt hA_pos), one_mul]
      _ = A * (Real.exp (2 * C_M) / A) * X ^ (-(δ / 4)) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ A * X ^ (δ / 4) * X ^ (-(δ / 4)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hA_pos.le)
            (Real.rpow_nonneg hX_pos.le _)
      _ = A * (X ^ (δ / 4) * X ^ (-(δ / 4))) := by ring
      _ = A := by rw [hinv, mul_one]
  -- Partition T into dyadic-exponent blocks Y_j = X^(δ * 2^j)
  let Y : ℕ → ℝ := fun j => X ^ (δ * (2 : ℝ) ^ j)
  have hY0 : Y 0 = X ^ δ := by simp [Y]
  have hY_succ : ∀ j : ℕ, Y (j + 1) = (Y j) ^ 2 := by
    intro j
    simp only [Y]
    rw [pow_succ, ← mul_assoc, Real.rpow_mul hX_pos.le, Real.rpow_two]
  have hY_mono : Monotone Y := by
    intro a b hab
    simp only [Y]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_one_le_real (by norm_num) hab) hδ.le
  have hY_ge_Xδ : ∀ j : ℕ, X ^ δ ≤ Y j := fun j => hY0 ▸ hY_mono (Nat.zero_le j)
  have hY_eq_pow : ∀ j : ℕ, Y j = (X ^ δ) ^ (2 ^ j) := by
    intro j
    simp only [Y]
    rw [← Real.rpow_natCast (X ^ δ), ← Real.rpow_mul hX_pos.le]
    congr 1
    push_cast
    rfl
  -- Choose N with (n : ℝ)^η ≤ Y N
  have hα_gt1 : 1 < X ^ δ := Real.one_lt_rpow (by linarith) hδ
  let N : ℕ := ⌈(n : ℝ) ^ η / (X ^ δ - 1)⌉₊
  have hYN : (n : ℝ) ^ η ≤ Y N := by
    rw [hY_eq_pow]
    have hbern := bernoulli_pow_ge (X ^ δ) hα_gt1.le (2 ^ N)
    have hNle : (N : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ N) (nat_le_two_pow N)
    have hceil : (n : ℝ) ^ η / (X ^ δ - 1) ≤ (N : ℝ) := Nat.le_ceil _
    have hmul : (n : ℝ) ^ η ≤ (N : ℝ) * (X ^ δ - 1) :=
      (div_le_iff₀ (by linarith)).mp hceil
    have h2 : (N : ℝ) * (X ^ δ - 1) ≤ ((2 ^ N : ℕ) : ℝ) * (X ^ δ - 1) :=
      mul_le_mul_of_nonneg_right hNle (by linarith)
    linarith
  let B_blk : Fin N → Finset (HeightOneSpectrum (𝓞 (realSubfield K))) := fun j =>
    T.filter (fun p => Y j < (Ideal.absNorm p.asIdeal : ℝ) ∧
      (Ideal.absNorm p.asIdeal : ℝ) ≤ (Y j) ^ 2)
  have hB_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) B_blk := by
    intro j₁ _ j₂ _ hne
    change Disjoint (B_blk j₁) (B_blk j₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (Y j₁) ^ 2 ≤ Y j₂ := by
        rw [← hY_succ]
        exact hY_mono (Nat.succ_le_of_lt hlt)
      linarith
    · have hle : (Y j₂) ^ 2 ≤ Y j₁ := by
        rw [← hY_succ]
        exact hY_mono (Nat.succ_le_of_lt hgt)
      linarith
  have hT_eq : T = Finset.univ.biUnion B_blk := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B_blk, Finset.mem_filter]
    constructor
    · intro hp
      have hp_lo : Y 0 < (Ideal.absNorm p.asIdeal : ℝ) := hY0.symm ▸ (hT p hp).2.1
      have hp_hi : (Ideal.absNorm p.asIdeal : ℝ) ≤ Y N := le_trans (hT p hp).2.2.1 hYN
      have hex : ∃ m : ℕ, (Ideal.absNorm p.asIdeal : ℝ) ≤ Y m := ⟨N, hp_hi⟩
      let m₀ := Nat.find hex
      have hm₀_spec : (Ideal.absNorm p.asIdeal : ℝ) ≤ Y m₀ := Nat.find_spec hex
      have hm₀_le : m₀ ≤ N := Nat.find_min' hex hp_hi
      have hm₀_ne0 : m₀ ≠ 0 := by
        intro h0
        rw [h0] at hm₀_spec
        linarith
      have hjm_lt : m₀ - 1 < N := by omega
      have hnot : ¬ (Ideal.absNorm p.asIdeal : ℝ) ≤ Y (m₀ - 1) :=
        Nat.find_min hex (by omega : m₀ - 1 < m₀)
      push_neg at hnot
      refine ⟨⟨m₀ - 1, hjm_lt⟩, hp, hnot, ?_⟩
      rw [← hY_succ]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ m₀)] using hm₀_spec
    · rintro ⟨_, hp, _⟩
      exact hp
  -- Apply telescoping exponential bound on P = Z ×ˢ Z
  let S_blk : Fin N → ℂ × ℂ → ℝ := fun j zz' =>
    ∑ p ∈ B_blk j,
      sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) zz'.1 zz'.2 /
        (Ideal.absNorm p.asIdeal : ℝ)
  have hS0 : ∀ j, ∀ zz' ∈ Z ×ˢ Z, 0 ≤ S_blk j zz' := by
    intro j zz' _
    refine Finset.sum_nonneg fun p _ => div_nonneg ?_ (Nat.cast_nonneg _)
    unfold sideOverlap
    split_ifs <;> norm_num
  have hSC : ∀ j, ∀ zz' ∈ Z ×ˢ Z, S_blk j zz' ≤ C_M := by
    intro j zz' _
    calc S_blk j zz'
        ≤ ∑ p ∈ B_blk j, (Ideal.absNorm p.asIdeal : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [div_eq_mul_inv]
          have hso : sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) zz'.1 zz'.2 ≤ 1 := by
            unfold sideOverlap; split_ifs <;> norm_num
          simpa using mul_le_mul_of_nonneg_right hso (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤ C_M := hMertens (Y j) (hY_ge_Xδ j)
  have hsum_S : ∀ zz' : ℂ × ℂ,
      (∑ j : Fin N, S_blk j zz') =
        ∑ p ∈ T, sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) zz'.1 zz'.2 /
          (Ideal.absNorm p.asIdeal : ℝ) := by
    intro zz'
    conv_rhs => rw [hT_eq, Finset.sum_biUnion hB_disj]
  have htele := exp_sum_blocks_le_telescope (Z ×ˢ Z) (hZ.product hZ) N S_blk C_M (by linarith) hS0 hSC
  have hlhs_eq :
      (∑ z ∈ Z, ∑ z' ∈ Z,
        Real.exp (2 * ∑ p ∈ T,
          sideOverlap Z (resSide0 K hconj Q₀ p) (resSide1 K hconj Q₀ p) z z' /
            (Ideal.absNorm p.asIdeal : ℝ))) / ((Z.card : ℝ) ^ 2) =
      (∑ zz' ∈ Z ×ˢ Z, Real.exp (2 * ∑ j : Fin N, S_blk j zz')) / (((Z ×ˢ Z).card : ℝ)) := by
    rw [Finset.sum_product, Finset.card_product, Nat.cast_mul, ← sq]
    congr 1
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
    rw [hsum_S (z, z')]
  rw [hlhs_eq]
  -- Bound each block expectation using block_overlap_mean_le
  have hblk_mean : ∀ j : Fin N,
      (∑ zz' ∈ Z ×ˢ Z, S_blk j zz') / ((Z ×ˢ Z).card : ℝ) ≤
        (C_M + C₁) * (Y j) ^ (-(1 / 4 : ℝ)) := by
    intro j
    rw [Finset.sum_product, Finset.card_product, Nat.cast_mul, ← sq]
    refine block_overlap_mean_le K hconj ω hωK hωint hωim δ C_M C_coord hδ hCM hCc
      k hk1 hk_bound η hη hηk n hn X hX2 Q₀ hQ₀ Z hZ useSecond hZ_prop hZ_inj hZ_card
      hcoord_bd (Y j) (hY_ge_Xδ j) (B_blk j) ?_ (hMertens (Y j) (hY_ge_Xδ j))
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨hp'.2.1, (hT p hp'.1).2.2.1, (hT p hp'.1).2.2.2, hD_not_mem p hp'.1⟩
  have hterm_r : ∀ j : Fin N,
      Real.exp (2 * C_M * ((j : ℕ) + 1 : ℝ)) * (Y j) ^ (-(1 / 4 : ℝ)) ≤ r ^ ((j : ℕ) + 1) := by
    intro j
    have hexp : Real.exp (2 * C_M * ((j : ℕ) + 1 : ℝ)) = Real.exp (2 * C_M) ^ ((j : ℕ) + 1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hYj_rpow : (Y j) ^ (-(1 / 4 : ℝ)) = (X ^ (-(δ / 4))) ^ (2 ^ (j : ℕ)) := by
      simp only [Y]
      calc (X ^ (δ * (2 : ℝ) ^ (j : ℕ))) ^ (-(1 / 4 : ℝ))
          = X ^ ((δ * (2 : ℝ) ^ (j : ℕ)) * (-(1 / 4 : ℝ))) := (Real.rpow_mul hX_pos.le _ _).symm
        _ = X ^ (-(δ / 4) * ((2 ^ (j : ℕ) : ℕ) : ℝ)) := by congr 1; push_cast; ring
        _ = (X ^ (-(δ / 4))) ^ ((2 ^ (j : ℕ) : ℕ) : ℝ) := Real.rpow_mul hX_pos.le _ _
        _ = (X ^ (-(δ / 4))) ^ (2 ^ (j : ℕ)) := Real.rpow_natCast _ _
    have hX_le1 : X ^ (-(δ / 4)) ≤ 1 := by
      rw [← Real.rpow_zero X]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hpow_le : (X ^ (-(δ / 4))) ^ (2 ^ (j : ℕ)) ≤ (X ^ (-(δ / 4))) ^ ((j : ℕ) + 1) :=
      pow_le_pow_of_le_one_real (Real.rpow_nonneg hX_pos.le _) hX_le1 (nat_le_two_pow j)
    rw [hexp, hYj_rpow, show r ^ ((j : ℕ) + 1) =
        Real.exp (2 * C_M) ^ ((j : ℕ) + 1) * (X ^ (-(δ / 4))) ^ ((j : ℕ) + 1) from mul_pow _ _ _]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hsum_le_eps :
      ∑ j : Fin N,
        2 * Real.exp (2 * C_M * ((j : ℕ) + 1 : ℝ)) *
          ((∑ zz' ∈ Z ×ˢ Z, S_blk j zz') / ((Z ×ˢ Z).card : ℝ)) ≤ ε' := by
    calc ∑ j : Fin N,
            2 * Real.exp (2 * C_M * ((j : ℕ) + 1 : ℝ)) *
              ((∑ zz' ∈ Z ×ˢ Z, S_blk j zz') / ((Z ×ˢ Z).card : ℝ))
        ≤ ∑ j : Fin N,
            2 * Real.exp (2 * C_M * ((j : ℕ) + 1 : ℝ)) * ((C_M + C₁) * (Y j) ^ (-(1 / 4 : ℝ))) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hblk_mean j) (by positivity)
      _ = 2 * (C_M + C₁) * ∑ j : Fin N,
            Real.exp (2 * C_M * ((j : ℕ) + 1 : ℝ)) * (Y j) ^ (-(1 / 4 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * (C_M + C₁) * ∑ j : Fin N, r ^ ((j : ℕ) + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_r j) (by positivity)
      _ ≤ 2 * (C_M + C₁) * (2 * r) :=
          mul_le_mul_of_nonneg_left
            (sum_fin_geom_le_two r hr0 (le_trans hr_le_A (min_le_left _ _)) N) (by positivity)
      _ = 4 * (C_M + C₁) * r := by ring
      _ ≤ 4 * (C_M + C₁) * (ε' / (4 * (C_M + C₁))) :=
          mul_le_mul_of_nonneg_left (le_trans hr_le_A (min_le_right _ _)) (by positivity)
      _ = ε' * ((4 * (C_M + C₁)) * (4 * (C_M + C₁))⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = ε' := by rw [mul_inv_cancel₀ (ne_of_gt (by positivity)), mul_one]
  linarith

end

end PlanarDistinctDistances
