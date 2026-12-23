-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Block Inclusion-Exclusion Sieve on Integer Boxes (Theorem 5.6, Step 2)

Proves the elementary combinatorial block Bonferroni sieve used in Step 2 of Theorem 5.6:
counting points in a finite integer box `∏_{i : Fin d} Finset.Ico (a i) (a i + L i)` that
avoid a specified family of residue classes modulo pairwise coprime moduli `q_p`, with optional
extra congruence modulo an integer `m` coprime to every `q_p`.
-/

@[expose] public section

namespace PlanarDistinctDistances

noncomputable section

/-- A finite `d`-dimensional integer box `∏_{i} [a i, a i + L i)`. -/
def intBox {d : ℕ} (a : Fin d → ℤ) (L : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (a i) (a i + (L i : ℤ))

/-- Volume (cardinality) of `intBox a L`. -/
theorem card_intBox {d : ℕ} (a : Fin d → ℤ) (L : Fin d → ℕ) :
    (intBox a L).card = ∏ i : Fin d, L i := by
  rw [intBox, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.card_Ico, add_sub_cancel_left]
  simp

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
  | ofNat n =>
    dsimp only [modNat]
    exact Nat.mod_lt n hq
  | negSucc n =>
    dsimp only [modNat]
    by_cases h : (n + 1) % q = 0
    · rw [if_pos h]
      exact hq
    · rw [if_neg h]
      have hlt : (n + 1) % q < q := Nat.mod_lt (n + 1) hq
      omega

private lemma divInt_add_modNat (z : ℤ) (q : ℕ) (hq : 0 < q) :
    (q : ℤ) * divInt z q + (modNat z q : ℤ) = z := by
  cases z with
  | ofNat n =>
    dsimp only [divInt, modNat]
    have hdm : q * (n / q) + n % q = n := Nat.div_add_mod n q
    have hdmz : ((q * (n / q) + n % q : ℕ) : ℤ) = (n : ℤ) := congrArg Nat.cast hdm
    push_cast at hdmz
    have hnat : Int.ofNat n = (n : ℤ) := rfl
    rw [hnat]
    exact hdmz
  | negSucc n =>
    dsimp only [divInt, modNat]
    have hdm : q * ((n + 1) / q) + (n + 1) % q = n + 1 := Nat.div_add_mod (n + 1) q
    have hlt : (n + 1) % q < q := Nat.mod_lt (n + 1) hq
    have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    by_cases h : (n + 1) % q = 0
    · have hm : q * ((n + 1) / q) = n + 1 := by omega
      have hns' : Int.negSucc n = -((q * ((n + 1) / q) : ℕ) : ℤ) := by rw [hm]; exact hns
      rw [if_pos h, if_pos h, hns']
      push_cast
      ring
    · have hle : (n + 1) % q ≤ q := le_of_lt hlt
      have hsub : ((q - (n + 1) % q : ℕ) : ℤ) = (q : ℤ) - (((n + 1) % q : ℕ) : ℤ) :=
        Nat.cast_sub hle
      have hns' : Int.negSucc n = -((q * ((n + 1) / q) + (n + 1) % q : ℕ) : ℤ) := by
        rw [hdm]; exact hns
      rw [if_neg h, if_neg h, hsub, hns']
      push_cast
      ring

private lemma int_mod_unique (q : ℕ) (hq : 0 < q) (v₁ v₂ r₁ r₂ : ℤ)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < (q : ℤ)) (hr₂ : 0 ≤ r₂ ∧ r₂ < (q : ℤ))
    (heq : (q : ℤ) * v₁ + r₁ = (q : ℤ) * v₂ + r₂) :
    r₁ = r₂ := by
  have hqp : (0 : ℤ) < (q : ℤ) := by omega
  have hdiff : (q : ℤ) * (v₁ - v₂) = r₂ - r₁ := by
    rw [mul_sub]
    linarith
  have hk : v₁ - v₂ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle1 : v₁ - v₂ ≤ -1 := by omega
      have : (q : ℤ) * (v₁ - v₂) ≤ -(q : ℤ) := by nlinarith
      linarith
    · have hge1 : 1 ≤ v₁ - v₂ := by omega
      have : (q : ℤ) ≤ (q : ℤ) * (v₁ - v₂) := by nlinarith
      linarith
  rw [hk, mul_zero] at hdiff
  linarith

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  revert hf0 hfg
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp
  | @insert a s ha ih =>
    intro hf0 hfg
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga0 : 0 ≤ g a := le_trans hfa0 hfag
    have hps0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hps : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i
      _ ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hfag hps0
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left hps hga0

private lemma card_filter_intBox_cube {d : ℕ} (b : Fin d → ℤ) (q : ℕ) (hq : 0 < q)
    (P : (Fin d → ℤ) → Prop) [DecidablePred P]
    (hper : ∀ x : Fin d → ℤ, ∀ v : Fin d → ℤ, P (fun i => x i + (q : ℤ) * v i) ↔ P x) :
    ((intBox b (fun _ => q)).filter P).card =
      ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card := by
  refine Finset.card_bij (fun x _ => fun i => (modNat (x i) q : ℤ)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [intBox, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Ico, zero_add]
      exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (modNat_lt (x i) q hq)⟩
    · have hxeq : (fun i => (modNat (x i) q : ℤ) + (q : ℤ) * divInt (x i) q) = x := by
        funext i
        linarith [divInt_add_modNat (x i) q hq]
      rw [← hper (fun i => (modNat (x i) q : ℤ)) (fun i => divInt (x i) q), hxeq]
      exact hx.2
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_filter, intBox, Fintype.mem_piFinset] at hx₁ hx₂
    funext i
    have h1 := hx₁.1 i
    have h2 := hx₂.1 i
    rw [Finset.mem_Ico] at h1 h2
    have hmod : (modNat (x₁ i) q : ℤ) = (modNat (x₂ i) q : ℤ) := congrFun heq i
    have hd1 := divInt_add_modNat (x₁ i) q hq
    have hd2 := divInt_add_modNat (x₂ i) q hq
    have hsub : x₁ i - b i = x₂ i - b i := by
      refine int_mod_unique q hq (-divInt (x₁ i) q) (-divInt (x₂ i) q)
        (x₁ i - b i) (x₂ i - b i) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
      rw [mul_neg, mul_neg]
      linarith
    linarith
  · intro y hy
    rw [Finset.mem_filter, intBox, Fintype.mem_piFinset] at hy
    refine ⟨fun i => b i + (modNat (y i - b i) q : ℤ), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [intBox, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Ico]
        have hnn : (0 : ℤ) ≤ (modNat (y i - b i) q : ℤ) := Nat.cast_nonneg _
        have hlt : (modNat (y i - b i) q : ℤ) < (q : ℤ) :=
          Nat.cast_lt.mpr (modNat_lt (y i - b i) q hq)
        constructor <;> linarith
      · have hxeq : (fun i => b i + (modNat (y i - b i) q : ℤ)) =
            (fun i => y i + (q : ℤ) * (-divInt (y i - b i) q)) := by
          funext i
          have h := divInt_add_modNat (y i - b i) q hq
          rw [mul_neg]
          linarith
        rw [hxeq, hper]
        exact hy.2
    · funext i
      dsimp only
      have hyi := hy.1 i
      rw [Finset.mem_Ico, zero_add] at hyi
      have h1 := divInt_add_modNat (b i + (modNat (y i - b i) q : ℤ)) q hq
      have h2 := divInt_add_modNat (y i - b i) q hq
      refine int_mod_unique q hq
        (divInt (b i + (modNat (y i - b i) q : ℤ)) q + divInt (y i - b i) q) 0
        (modNat (b i + (modNat (y i - b i) q : ℤ)) q : ℤ) (y i)
        ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (modNat_lt _ q hq)⟩ hyi ?_
      rw [mul_add, mul_zero, zero_add]
      linarith

private lemma card_filter_intBox_mul {d : ℕ} (a : Fin d → ℤ) (k : Fin d → ℕ) (q : ℕ) (hq : 0 < q)
    (P : (Fin d → ℤ) → Prop) [DecidablePred P]
    (hper : ∀ x : Fin d → ℤ, ∀ v : Fin d → ℤ, P (fun i => x i + (q : ℤ) * v i) ↔ P x)
    (δ : ℝ)
    (hdens : ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card = δ * (q : ℝ) ^ d) :
    (((intBox a (fun i => k i * q)).filter P).card : ℝ) =
      δ * ∏ i : Fin d, ((k i * q : ℕ) : ℝ) := by
  have hqp : (0 : ℤ) < (q : ℤ) := by omega
  let C : Finset (Fin d → ℕ) := Fintype.piFinset fun i => Finset.range (k i)
  let sub : (Fin d → ℕ) → Finset (Fin d → ℤ) :=
    fun c => intBox (fun i => a i + (q : ℤ) * (c i : ℤ)) (fun _ => q)
  have hpart : intBox a (fun i => k i * q) = C.biUnion sub := by
    ext x
    simp only [intBox, C, sub, Finset.mem_biUnion, Fintype.mem_piFinset, Finset.mem_Ico,
      Finset.mem_range]
    constructor
    · intro hx
      refine ⟨fun i => (x i - a i).toNat / q, ?_, ?_⟩
      · intro i
        dsimp only
        have hxi := hx i
        set m : ℕ := (x i - a i).toNat
        have hm : (m : ℤ) = x i - a i := Int.toNat_of_nonneg (by linarith)
        have h1 : (m / q) * q ≤ m := Nat.div_mul_le_self m q
        have h1z : ((m / q : ℕ) : ℤ) * (q : ℤ) ≤ (m : ℤ) := by
          rw [← Nat.cast_mul]
          exact Nat.cast_le.mpr h1
        have hkq : ((k i * q : ℕ) : ℤ) = (k i : ℤ) * (q : ℤ) := Nat.cast_mul _ _
        have hltz : ((m / q : ℕ) : ℤ) < (k i : ℤ) := by
          by_contra hge
          have hge' : (k i : ℤ) ≤ ((m / q : ℕ) : ℤ) := by omega
          have hmul : (k i : ℤ) * (q : ℤ) ≤ ((m / q : ℕ) : ℤ) * (q : ℤ) :=
            mul_le_mul_of_nonneg_right hge' (le_of_lt hqp)
          linarith
        exact Nat.cast_lt.mp hltz
      · intro i
        dsimp only
        have hxi := hx i
        set m : ℕ := (x i - a i).toNat
        have hm : (m : ℤ) = x i - a i := Int.toNat_of_nonneg (by linarith)
        have hdm : q * (m / q) + m % q = m := Nat.div_add_mod m q
        have hdmz : (q : ℤ) * ((m / q : ℕ) : ℤ) + ((m % q : ℕ) : ℤ) = (m : ℤ) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, hdm]
        have hmod_nn : (0 : ℤ) ≤ ((m % q : ℕ) : ℤ) := Nat.cast_nonneg _
        have hmod_lt : ((m % q : ℕ) : ℤ) < (q : ℤ) := Nat.cast_lt.mpr (Nat.mod_lt m hq)
        constructor <;> linarith
    · rintro ⟨c, hc, hx⟩ i
      have hci := hc i
      have hxi := hx i
      have hci1 : (c i : ℤ) + 1 ≤ (k i : ℤ) := by omega
      have hmul_nn : (0 : ℤ) ≤ (q : ℤ) * (c i : ℤ) := by nlinarith
      have hmul_le : (q : ℤ) * (c i : ℤ) + (q : ℤ) ≤ ((k i * q : ℕ) : ℤ) := by
        push_cast
        nlinarith
      constructor <;> linarith
  have hfilt_eq : (intBox a (fun i => k i * q)).filter P =
      C.biUnion (fun c => (sub c).filter P) := by
    rw [hpart]
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨c, hc, hx⟩, hP⟩
      exact ⟨c, hc, hx, hP⟩
    · rintro ⟨c, hc, hx, hP⟩
      exact ⟨⟨c, hc, hx⟩, hP⟩
  have hdisj : (C : Set (Fin d → ℕ)).PairwiseDisjoint (fun c => (sub c).filter P) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    funext i
    have h1 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₁).1) i
    have h2 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₂).1) i
    rw [Finset.mem_Ico] at h1 h2
    by_contra hnei
    rcases lt_or_gt_of_ne hnei with hlt | hgt
    · have : (c₁ i : ℤ) + 1 ≤ (c₂ i : ℤ) := by omega
      nlinarith
    · have : (c₂ i : ℤ) + 1 ≤ (c₁ i : ℤ) := by omega
      nlinarith
  have hcard_eq : ((intBox a (fun i => k i * q)).filter P).card =
      (∏ i : Fin d, k i) * ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card := by
    rw [hfilt_eq, Finset.card_biUnion hdisj]
    calc ∑ c ∈ C, ((sub c).filter P).card
      _ = ∑ _c ∈ C, ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          exact card_filter_intBox_cube _ q hq P hper
      _ = C.card * ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (∏ i : Fin d, k i) * ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card := by
          congr 1
          rw [Fintype.card_piFinset]
          refine Finset.prod_congr rfl fun i _ => Finset.card_range (k i)
  rw [hcard_eq, Nat.cast_mul, Nat.cast_prod, hdens]
  have hqd : (q : ℝ) ^ d = ∏ _i : Fin d, (q : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∏ i : Fin d, (k i : ℝ)) * (δ * (q : ℝ) ^ d)
    _ = δ * ((∏ i : Fin d, (k i : ℝ)) * (∏ _i : Fin d, (q : ℝ))) := by rw [hqd]; ring
    _ = δ * ∏ i : Fin d, ((k i : ℝ) * (q : ℝ)) := by rw [← Finset.prod_mul_distrib]
    _ = δ * ∏ i : Fin d, ((k i * q : ℕ) : ℝ) := by
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        push_cast
        rfl

/-- Exact residue count in a box of side `q` for any periodic predicate of period `q`
along each coordinate: if `L i = q * k i + r i` (`r i < q`), the number of points in
`intBox a L` satisfying `bad` differs from `(∏ L i) * (density)` by at most the boundary
cubes of width `q`. -/
theorem card_filter_periodic_error {d : ℕ} (a : Fin d → ℤ) (L : Fin d → ℕ) (q : ℕ) (hq : 0 < q)
    (P : (Fin d → ℤ) → Prop) [DecidablePred P]
    (hper : ∀ x : Fin d → ℤ, ∀ v : Fin d → ℤ, P (fun i => x i + (q : ℤ) * v i) ↔ P x)
    (δ : ℝ)
    (hdens : ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card = δ * (q : ℝ) ^ d)
    (hL : ∀ i : Fin d, q ≤ L i) :
    |(((intBox a L).filter P).card : ℝ) - δ * (∏ i : Fin d, (L i : ℝ))| ≤
      (((∏ i : Fin d, (L i + q : ℝ)) - (∏ i : Fin d, (L i - q : ℝ)))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hq_pos d
  have hδ0 : 0 ≤ δ := by
    have hnn : (0 : ℝ) ≤ (((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card : ℝ) :=
      Nat.cast_nonneg _
    rw [hdens] at hnn
    nlinarith
  have hδ1 : δ ≤ 1 := by
    have hle_nat : ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card ≤ q ^ d := by
      calc ((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card
        _ ≤ (intBox (fun _ => (0 : ℤ)) (fun _ => q)).card := Finset.card_filter_le _ _
        _ = ∏ _i : Fin d, q := card_intBox _ _
        _ = q ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hle : (((intBox (fun _ => (0 : ℤ)) (fun _ => q)).filter P).card : ℝ) ≤ (q : ℝ) ^ d := by
      exact_mod_cast hle_nat
    rw [hdens] at hle
    nlinarith
  have hintBox_mono : ∀ L₁ L₂ : Fin d → ℕ, (∀ i, L₁ i ≤ L₂ i) → intBox a L₁ ⊆ intBox a L₂ := by
    intro L₁ L₂ hle x hx
    rw [intBox, Fintype.mem_piFinset] at hx ⊢
    intro i
    have hxi := hx i
    rw [Finset.mem_Ico] at hxi ⊢
    have hi := hle i
    omega
  let k : Fin d → ℕ := fun i => L i / q
  have hk_le : ∀ i : Fin d, k i * q ≤ L i := fun i => Nat.div_mul_le_self (L i) q
  have hL_le : ∀ i : Fin d, L i ≤ (k i + 1) * q := by
    intro i
    have hdm := Nat.div_add_mod (L i) q
    have hmlt := Nat.mod_lt (L i) hq
    have hmul : (L i / q + 1) * q = q * (L i / q) + q := by ring
    dsimp only [k]
    omega
  have hP_lo_le_k : ∏ i : Fin d, (L i - q : ℝ) ≤ ∏ i : Fin d, ((k i * q : ℕ) : ℝ) := by
    refine prod_le_prod_nonneg Finset.univ _ _ ?_ ?_
    · intro i _
      have hi : (q : ℝ) ≤ (L i : ℝ) := Nat.cast_le.mpr (hL i)
      linarith
    · intro i _
      have hi : (L i : ℝ) ≤ (((k i + 1) * q : ℕ) : ℝ) := Nat.cast_le.mpr (hL_le i)
      push_cast at hi ⊢
      rw [add_mul, one_mul] at hi
      linarith
  have hP_k1_le_hi : ∏ i : Fin d, (((k i + 1) * q : ℕ) : ℝ) ≤ ∏ i : Fin d, (L i + q : ℝ) := by
    refine prod_le_prod_nonneg Finset.univ _ _ ?_ ?_
    · intro i _
      exact Nat.cast_nonneg _
    · intro i _
      have hi : ((k i * q : ℕ) : ℝ) ≤ (L i : ℝ) := Nat.cast_le.mpr (hk_le i)
      push_cast at hi ⊢
      rw [add_mul, one_mul]
      linarith
  have hP_lo_le_mid : ∏ i : Fin d, (L i - q : ℝ) ≤ ∏ i : Fin d, (L i : ℝ) := by
    refine prod_le_prod_nonneg Finset.univ _ _ ?_ ?_
    · intro i _
      have hi : (q : ℝ) ≤ (L i : ℝ) := Nat.cast_le.mpr (hL i)
      linarith
    · intro i _
      linarith
  have hP_mid_le_hi : ∏ i : Fin d, (L i : ℝ) ≤ ∏ i : Fin d, (L i + q : ℝ) := by
    refine prod_le_prod_nonneg Finset.univ _ _ ?_ ?_
    · intro i _
      exact Nat.cast_nonneg _
    · intro i _
      linarith
  have hC_lo : δ * ∏ i : Fin d, ((k i * q : ℕ) : ℝ) ≤ (((intBox a L).filter P).card : ℝ) := by
    rw [← card_filter_intBox_mul a k q hq P hper δ hdens]
    exact Nat.cast_le.mpr
      (Finset.card_le_card (Finset.filter_subset_filter P (hintBox_mono _ _ hk_le)))
  have hC_hi : (((intBox a L).filter P).card : ℝ) ≤ δ * ∏ i : Fin d, (((k i + 1) * q : ℕ) : ℝ) := by
    rw [← card_filter_intBox_mul a (fun i => k i + 1) q hq P hper δ hdens]
    exact Nat.cast_le.mpr
      (Finset.card_le_card (Finset.filter_subset_filter P (hintBox_mono _ _ hL_le)))
  have h1 : δ * ∏ i : Fin d, (L i - q : ℝ) ≤ (((intBox a L).filter P).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hP_lo_le_k hδ0) hC_lo
  have h2 : (((intBox a L).filter P).card : ℝ) ≤ δ * ∏ i : Fin d, (L i + q : ℝ) :=
    le_trans hC_hi (mul_le_mul_of_nonneg_left hP_k1_le_hi hδ0)
  rw [abs_le]
  constructor <;> nlinarith

private lemma alternating_sum_choose (k N : ℕ) :
    ∑ r ∈ Finset.range (N + 1), (-1 : ℝ) ^ r * ((k + 1).choose r : ℝ) =
      (-1 : ℝ) ^ N * (k.choose N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    ring

/-- Bonferroni upper and lower inequalities for a finite family of bad events `B_i` on a point `x`:
letting `A(S, x) = ∏_{i ∈ S} 1_{B_i(x)}`, for any even integer `2 * m`:
`∑_{S : |S| ≤ 2m} (-1)^|S| A(S,x) - ∑_{S : |S| = 2m+1} A(S,x) ≤ ∏_{i} (1 - 1_{B_i(x)}) ≤ ∑_{S : |S| ≤ 2m} (-1)^|S| A(S,x)`. -/
theorem bonferroni_even_bounds {ι : Type*} (I : Finset ι) (bad : ι → Prop) [DecidablePred bad]
    (m : ℕ) :
    let ind : ℝ := if ∀ i ∈ I, ¬ bad i then 1 else 0
    let U : ℝ := ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
      (-1 : ℝ) ^ S.card * (if ∀ i ∈ S, bad i then 1 else 0)
    let E : ℝ := ∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1),
      (if ∀ i ∈ S, bad i then (1 : ℝ) else 0)
    0 ≤ U ∧ U - E ≤ ind ∧ ind ≤ U := by
  intro ind U E
  let T : Finset ι := I.filter bad
  have hU_eq : U = ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * m), (-1 : ℝ) ^ S.card := by
    calc U
      _ = ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * m),
            (-1 : ℝ) ^ S.card * (if ∀ i ∈ S, bad i then 1 else 0) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro S hS
            rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact ⟨hS.1.trans (Finset.filter_subset _ _), hS.2⟩
          · intro S hS hnot
            rw [Finset.mem_filter, Finset.mem_powerset] at hS hnot
            have hnb : ¬ ∀ i ∈ S, bad i := by
              intro hb
              apply hnot
              exact ⟨fun i hi => Finset.mem_filter.mpr ⟨hS.1 hi, hb i hi⟩, hS.2⟩
            rw [if_neg hnb, mul_zero]
      _ = ∑ S ∈ T.powerset.filter (fun S => S.card ≤ 2 * m), (-1 : ℝ) ^ S.card := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          have hb : ∀ i ∈ S, bad i := fun i hi => (Finset.mem_filter.mp (hS.1 hi)).2
          rw [if_pos hb, mul_one]
  have hU_sum : U = ∑ r ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ r * (T.card.choose r : ℝ) := by
    rw [hU_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * m + 1)) (g := Finset.card)
      (fun S hS => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hS).2; omega))]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hfilt : (T.powerset.filter (fun S => S.card ≤ 2 * m)).filter (fun S => S.card = r) =
        T.powersetCard r := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
        Finset.mem_range] at hr ⊢
      constructor
      · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
      · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega⟩, hcard⟩
    rw [hfilt]
    calc ∑ S ∈ T.powersetCard r, (-1 : ℝ) ^ S.card
      _ = ∑ _S ∈ T.powersetCard r, (-1 : ℝ) ^ r := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_powersetCard.mp hS).2]
      _ = (T.powersetCard r).card • (-1 : ℝ) ^ r := Finset.sum_const _
      _ = (-1 : ℝ) ^ r * (T.card.choose r : ℝ) := by
          rw [Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  have hE_eq : E = (T.card.choose (2 * m + 1) : ℝ) := by
    calc E
      _ = ∑ S ∈ T.powerset.filter (fun S => S.card = 2 * m + 1),
            (if ∀ i ∈ S, bad i then (1 : ℝ) else 0) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro S hS
            rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
            exact ⟨hS.1.trans (Finset.filter_subset _ _), hS.2⟩
          · intro S hS hnot
            rw [Finset.mem_filter, Finset.mem_powerset] at hS hnot
            have hnb : ¬ ∀ i ∈ S, bad i := by
              intro hb
              apply hnot
              exact ⟨fun i hi => Finset.mem_filter.mpr ⟨hS.1 hi, hb i hi⟩, hS.2⟩
            exact if_neg hnb
      _ = ∑ S ∈ T.powersetCard (2 * m + 1), (1 : ℝ) := by
          have hset : T.powerset.filter (fun S => S.card = 2 * m + 1) =
              T.powersetCard (2 * m + 1) := by
            ext S
            simp [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          rw [hset]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hb : ∀ i ∈ S, bad i :=
            fun i hi => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS).1 hi)).2
          exact if_pos hb
      _ = (T.card.choose (2 * m + 1) : ℝ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  cases hk : T.card with
  | zero =>
    have hTempty : T = ∅ := Finset.card_eq_zero.mp hk
    have hall : ∀ i ∈ I, ¬ bad i := by
      intro i hi hbad
      have hmem : i ∈ (∅ : Finset ι) := hTempty ▸ Finset.mem_filter.mpr ⟨hi, hbad⟩
      simp at hmem
    have hind : ind = 1 := if_pos hall
    have hU1 : U = 1 := by
      rw [hU_sum, hk, Finset.sum_range_succ']
      simp [Nat.choose_zero_succ]
    have hE0 : E = 0 := by
      rw [hE_eq, hk]
      simp [Nat.choose_zero_succ]
    rw [hind, hU1, hE0]
    norm_num
  | succ k =>
    have hne : ¬ ∀ i ∈ I, ¬ bad i := by
      intro hall
      have hpos : 0 < T.card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hmem := Finset.mem_filter.mp hi
      exact hall i hmem.1 hmem.2
    have hind : ind = 0 := if_neg hne
    have hUval : U = (k.choose (2 * m) : ℝ) := by
      rw [hU_sum, hk, alternating_sum_choose]
      have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rw [pow_mul, hsq, one_pow, one_mul]
    have hEval : E = (k.choose (2 * m) : ℝ) + (k.choose (2 * m + 1) : ℝ) := by
      rw [hE_eq, hk, Nat.choose_succ_succ]
      push_cast
      rfl
    have hc1 : (0 : ℝ) ≤ (k.choose (2 * m) : ℝ) := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ (k.choose (2 * m + 1) : ℝ) := Nat.cast_nonneg _
    rw [hind, hUval, hEval]
    exact ⟨hc1, by linarith, hc1⟩

/-- Block Bonferroni product sandwich: for a finite index set `J` of blocks with pointwise
nonnegative upper approximations `U j` and error terms `E j ≥ 0` satisfying
`U j - E j ≤ f j ≤ U j` and `0 ≤ f j ≤ 1`:
`∏_{j ∈ J} U j - ∑_{j ∈ J} E j * ∏_{ℓ ∈ J.erase j} U ℓ ≤ ∏_{j ∈ J} f j ≤ ∏_{j ∈ J} U j`. -/
theorem block_bonferroni_prod_bounds {J : Type*} [DecidableEq J] (B : Finset J)
    (f U E : J → ℝ)
    (hf0 : ∀ j ∈ B, 0 ≤ f j)
    (hU0 : ∀ j ∈ B, 0 ≤ U j)
    (hE0 : ∀ j ∈ B, 0 ≤ E j)
    (hlo : ∀ j ∈ B, U j - E j ≤ f j)
    (hhi : ∀ j ∈ B, f j ≤ U j) :
    (∏ j ∈ B, U j) - ∑ j ∈ B, E j * (∏ l ∈ B.erase j, U l) ≤ ∏ j ∈ B, f j ∧
    ∏ j ∈ B, f j ≤ ∏ j ∈ B, U j := by
  refine ⟨?_, prod_le_prod_nonneg B f U hf0 hhi⟩
  revert hf0 hU0 hE0 hlo hhi
  induction B using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _
    simp
  | @insert a s ha ih =>
    intro hf0 hU0 hE0 hlo hhi
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_sub : ∀ j ∈ s, j ∈ insert a s := fun j hj => Finset.mem_insert_of_mem hj
    have ih_s :=
      ih (fun j hj => hf0 j (hs_sub j hj))
         (fun j hj => hU0 j (hs_sub j hj))
         (fun j hj => hE0 j (hs_sub j hj))
         (fun j hj => hlo j (hs_sub j hj))
         (fun j hj => hhi j (hs_sub j hj))
    have hPf_le_PU : ∏ j ∈ s, f j ≤ ∏ j ∈ s, U j :=
      prod_le_prod_nonneg s f U (fun j hj => hf0 j (hs_sub j hj)) (fun j hj => hhi j (hs_sub j hj))
    have hPU_nn : 0 ≤ ∏ j ∈ s, U j := Finset.prod_nonneg fun j hj => hU0 j (hs_sub j hj)
    have hUa_nn : 0 ≤ U a := hU0 a ha_mem
    have hfa_le : f a ≤ U a := hhi a ha_mem
    have hlo_a : U a - E a ≤ f a := hlo a ha_mem
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hsum_eq : ∑ j ∈ s, E j * (∏ l ∈ (insert a s).erase j, U l) =
        U a * ∑ j ∈ s, E j * (∏ l ∈ s.erase j, U l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have her : (insert a s).erase j = insert a (s.erase j) := by
        ext l
        simp only [Finset.mem_erase, Finset.mem_insert]
        have hne : a ≠ j := fun h => ha (h ▸ hj)
        constructor
        · rintro ⟨hlj, rfl | hls⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hlj, hls⟩
        · rintro (rfl | ⟨hlj, hls⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨hlj, Or.inr hls⟩
      have haer : a ∉ s.erase j := fun h => ha (Finset.mem_erase.mp h).2
      rw [her, Finset.prod_insert haer]
      ring
    rw [hsum_eq]
    have hident : U a * (∏ j ∈ s, U j) - f a * (∏ j ∈ s, f j) =
        (U a - f a) * (∏ j ∈ s, U j) + f a * ((∏ j ∈ s, U j) - (∏ j ∈ s, f j)) := by ring
    have hterm1 : (U a - f a) * (∏ j ∈ s, U j) ≤ E a * (∏ j ∈ s, U j) :=
      mul_le_mul_of_nonneg_right (by linarith) hPU_nn
    have hterm2 : f a * ((∏ j ∈ s, U j) - (∏ j ∈ s, f j)) ≤
        U a * (∑ j ∈ s, E j * (∏ l ∈ s.erase j, U l)) := by
      calc f a * ((∏ j ∈ s, U j) - (∏ j ∈ s, f j))
        _ ≤ U a * ((∏ j ∈ s, U j) - (∏ j ∈ s, f j)) :=
            mul_le_mul_of_nonneg_right hfa_le (by linarith)
        _ ≤ U a * (∑ j ∈ s, E j * (∏ l ∈ s.erase j, U l)) :=
            mul_le_mul_of_nonneg_left (by linarith) hUa_nn
    linarith [hident, hterm1, hterm2]

private lemma succ_mul_sum_powersetCard {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : ι → ℝ)
    (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (r + 1), (∏ i ∈ S, u i) =
      ∑ a ∈ I, u a * ∑ T ∈ (I.powersetCard r).filter (fun T => a ∉ T), (∏ i ∈ T, u i) := by
  calc ((r + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (r + 1), (∏ i ∈ S, u i)
    _ = ∑ S ∈ I.powersetCard (r + 1), ((r + 1 : ℕ) : ℝ) * (∏ i ∈ S, u i) := Finset.mul_sum _ _ _
    _ = ∑ S ∈ I.powersetCard (r + 1), ∑ a ∈ S, u a * (∏ i ∈ S.erase a, u i) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcard : S.card = r + 1 := (Finset.mem_powersetCard.mp hS).2
        calc ((r + 1 : ℕ) : ℝ) * (∏ i ∈ S, u i)
          _ = (S.card : ℝ) * (∏ i ∈ S, u i) := by rw [hcard]
          _ = ∑ _a ∈ S, (∏ i ∈ S, u i) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ a ∈ S, u a * (∏ i ∈ S.erase a, u i) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              exact (Finset.mul_prod_erase S u ha).symm
    _ = ∑ p ∈ (I.powersetCard (r + 1)).sigma (fun S => S),
          u p.2 * (∏ i ∈ p.1.erase p.2, u i) :=
        (Finset.sum_sigma (I.powersetCard (r + 1)) (fun S => S)
          (fun p => u p.2 * (∏ i ∈ p.1.erase p.2, u i))).symm
    _ = ∑ p ∈ I.sigma (fun a => (I.powersetCard r).filter (fun T => a ∉ T)),
          u p.1 * (∏ i ∈ p.2, u i) := by
        refine Finset.sum_bij'
          (fun p _ => ⟨p.2, p.1.erase p.2⟩)
          (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨S, a⟩ hp
          dsimp only
          rw [Finset.mem_sigma, Finset.mem_powersetCard] at hp
          dsimp only at hp
          rcases hp with ⟨⟨hSI, hScard⟩, haS⟩
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard]
          dsimp only
          refine ⟨hSI haS, ⟨(Finset.erase_subset a S).trans hSI, ?_⟩, by simp⟩
          have h1 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
          omega
        · rintro ⟨a, T⟩ hp
          dsimp only
          rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hp
          dsimp only at hp
          rcases hp with ⟨haI, ⟨hTI, hTcard⟩, haT⟩
          rw [Finset.mem_sigma, Finset.mem_powersetCard]
          dsimp only
          refine ⟨⟨Finset.insert_subset haI hTI, ?_⟩, Finset.mem_insert_self a T⟩
          have h1 : (insert a T).card = T.card + 1 := by
            rw [Finset.card_eq_sum_ones, Finset.sum_insert haT, ← Finset.card_eq_sum_ones,
              add_comm]
          omega
        · rintro ⟨S, a⟩ hp
          rw [Finset.mem_sigma] at hp
          dsimp only
          rw [Finset.insert_erase hp.2]
        · rintro ⟨a, T⟩ hp
          rw [Finset.mem_sigma, Finset.mem_filter] at hp
          dsimp only
          rw [Finset.erase_insert hp.2.2]
        · intro p _; rfl
    _ = ∑ a ∈ I, ∑ T ∈ (I.powersetCard r).filter (fun T => a ∉ T), u a * (∏ i ∈ T, u i) :=
        Finset.sum_sigma I (fun a => (I.powersetCard r).filter (fun T => a ∉ T))
          (fun p => u p.1 * (∏ i ∈ p.2, u i))
    _ = ∑ a ∈ I, u a * ∑ T ∈ (I.powersetCard r).filter (fun T => a ∉ T), (∏ i ∈ T, u i) := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

private lemma factorial_mul_sum_powersetCard_le {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (u : ι → ℝ) (hu0 : ∀ i ∈ I, 0 ≤ u i) (r : ℕ) :
    (Nat.factorial r : ℝ) * ∑ S ∈ I.powersetCard r, (∏ i ∈ S, u i) ≤ (∑ i ∈ I, u i) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs0 : 0 ≤ ∑ i ∈ I, u i := Finset.sum_nonneg hu0
    have hfac0 : (0 : ℝ) ≤ (Nat.factorial r : ℝ) := Nat.cast_nonneg _
    have hstep : ((r + 1 : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (r + 1), (∏ i ∈ S, u i) ≤
        (∑ i ∈ I, u i) * ∑ T ∈ I.powersetCard r, (∏ i ∈ T, u i) := by
      rw [succ_mul_sum_powersetCard, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hu0 a ha)
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro T hT _
      exact Finset.prod_nonneg fun i hi => hu0 i ((Finset.mem_powersetCard.mp hT).1 hi)
    calc ((Nat.factorial (r + 1) : ℕ) : ℝ) * ∑ S ∈ I.powersetCard (r + 1), (∏ i ∈ S, u i)
      _ = (Nat.factorial r : ℝ) * (((r + 1 : ℕ) : ℝ) *
            ∑ S ∈ I.powersetCard (r + 1), (∏ i ∈ S, u i)) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (Nat.factorial r : ℝ) * ((∑ i ∈ I, u i) *
            ∑ T ∈ I.powersetCard r, (∏ i ∈ T, u i)) :=
          mul_le_mul_of_nonneg_left hstep hfac0
      _ = (∑ i ∈ I, u i) * ((Nat.factorial r : ℝ) *
            ∑ T ∈ I.powersetCard r, (∏ i ∈ T, u i)) := by ring
      _ ≤ (∑ i ∈ I, u i) * (∑ i ∈ I, u i) ^ r :=
          mul_le_mul_of_nonneg_left ih hs0
      _ = (∑ i ∈ I, u i) ^ (r + 1) := by ring

private lemma sum_powerset_prod_mul_sdiff {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (u : ι → ℝ) :
    ∑ B ∈ J.powerset, (∏ i ∈ B, u i) * (∏ i ∈ J \ B, (1 - u i)) = 1 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · calc (∑ B ∈ J.powerset, (∏ i ∈ B, u i) * (∏ i ∈ insert a J \ B, (1 - u i))) +
             (∑ B ∈ J.powerset,
               (∏ i ∈ insert a B, u i) * (∏ i ∈ insert a J \ insert a B, (1 - u i)))
          _ = (1 - u a) * (∑ B ∈ J.powerset, (∏ i ∈ B, u i) * (∏ i ∈ J \ B, (1 - u i))) +
              u a * (∑ B ∈ J.powerset, (∏ i ∈ B, u i) * (∏ i ∈ J \ B, (1 - u i))) := by
              congr 1
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun B hB => ?_
                have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
                have hsdiff : insert a J \ B = insert a (J \ B) := by
                  ext x
                  simp only [Finset.mem_sdiff, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hxJ, hxB⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hxJ, hxB⟩
                  · rintro (rfl | ⟨hxJ, hxB⟩)
                    · exact ⟨Or.inl rfl, haB⟩
                    · exact ⟨Or.inr hxJ, hxB⟩
                have haJB : a ∉ J \ B := fun h => ha (Finset.mem_sdiff.mp h).1
                rw [hsdiff, Finset.prod_insert haJB]
                ring
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun B hB => ?_
                have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
                have hsdiff : insert a J \ insert a B = J \ B := by
                  ext x
                  simp only [Finset.mem_sdiff, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hxJ, hx⟩
                    · exact absurd (Or.inl rfl) hx
                    · exact ⟨hxJ, fun hxB => hx (Or.inr hxB)⟩
                  · rintro ⟨hxJ, hxB⟩
                    refine ⟨Or.inr hxJ, ?_⟩
                    rintro (rfl | h)
                    · exact ha hxJ
                    · exact hxB h
                rw [Finset.prod_insert haB, hsdiff]
                ring
          _ = (1 - u a) * 1 + u a * 1 := by rw [ih]
          _ = 1 := by ring
      · intro B₁ hB₁ B₂ hB₂ heq
        have h1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
        have h2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
        have := congrArg (fun X => X.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro B hB hBimg
      rcases Finset.mem_image.mp hBimg with ⟨B', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hB (Finset.mem_insert_self a B'))

private lemma sum_weight_subset {ι : Type*} [DecidableEq ι] (I S : Finset ι) (u : ι → ℝ)
    (hSI : S ⊆ I) :
    ∑ A ∈ I.powerset, ((∏ i ∈ A, u i) * (∏ i ∈ I \ A, (1 - u i))) *
        (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0) =
      ∏ i ∈ S, u i := by
  calc ∑ A ∈ I.powerset, ((∏ i ∈ A, u i) * (∏ i ∈ I \ A, (1 - u i))) *
          (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0)
    _ = ∑ A ∈ I.powerset.filter (fun A => S ⊆ A),
          ((∏ i ∈ A, u i) * (∏ i ∈ I \ A, (1 - u i))) *
            (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro A hA hnot
        rw [Finset.mem_filter] at hnot
        have hnb : ¬ ∀ i ∈ S, i ∈ A := fun h => hnot ⟨hA, fun i hi => h i hi⟩
        rw [if_neg hnb, mul_zero]
    _ = ∑ A ∈ I.powerset.filter (fun A => S ⊆ A),
          (∏ i ∈ A, u i) * (∏ i ∈ I \ A, (1 - u i)) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
        have hb : ∀ i ∈ S, i ∈ A := fun i hi => hSA hi
        rw [if_pos hb, mul_one]
    _ = ∑ B ∈ (I \ S).powerset,
          (∏ i ∈ S, u i) * ((∏ i ∈ B, u i) * (∏ i ∈ (I \ S) \ B, (1 - u i))) := by
        refine Finset.sum_bij' (fun A _ => A \ S) (fun B _ => S ∪ B) ?_ ?_ ?_ ?_ ?_
        · intro A hA
          rw [Finset.mem_filter, Finset.mem_powerset] at hA
          rw [Finset.mem_powerset]
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hA.1 hx.1, hx.2⟩
        · intro B hB
          rw [Finset.mem_powerset] at hB
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hSI (hB.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · intro A hA
          have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          by_cases hx : x ∈ S
          · exact ⟨fun _ => hSA hx, fun _ => Or.inl hx⟩
          · exact ⟨fun h => h.elim (fun hs => absurd hs hx) And.left,
              fun ha => Or.inr ⟨ha, hx⟩⟩
        · intro B hB
          rw [Finset.mem_powerset] at hB
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hs | hb, hns⟩
            · exact absurd hs hns
            · exact hb
          · intro hb
            exact ⟨Or.inr hb, (Finset.mem_sdiff.mp (hB hb)).2⟩
        · intro A hA
          have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
          have hAeq : S ∪ (A \ S) = A := by
            ext x
            simp only [Finset.mem_union, Finset.mem_sdiff]
            by_cases hx : x ∈ S
            · exact ⟨fun _ => hSA hx, fun _ => Or.inl hx⟩
            · exact ⟨fun h => h.elim (fun hs => absurd hs hx) And.left,
                fun ha => Or.inr ⟨ha, hx⟩⟩
          have hdisj : Disjoint S (A \ S) :=
            Finset.disjoint_left.mpr fun x hxS hxAS => (Finset.mem_sdiff.mp hxAS).2 hxS
          have hprodA : ∏ i ∈ A, u i = (∏ i ∈ S, u i) * (∏ i ∈ A \ S, u i) := by
            calc ∏ i ∈ A, u i
              _ = ∏ i ∈ S ∪ (A \ S), u i := by rw [hAeq]
              _ = (∏ i ∈ S, u i) * (∏ i ∈ A \ S, u i) := Finset.prod_union hdisj
          have hsdiff : I \ A = (I \ S) \ (A \ S) := by
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨hxI, hxA⟩
              exact ⟨⟨hxI, fun hxS => hxA (hSA hxS)⟩, fun h => hxA h.1⟩
            · rintro ⟨⟨hxI, hxS⟩, hnot⟩
              exact ⟨hxI, fun hxA => hnot ⟨hxA, hxS⟩⟩
          rw [hprodA, hsdiff]
          ring
    _ = (∏ i ∈ S, u i) * ∑ B ∈ (I \ S).powerset,
          (∏ i ∈ B, u i) * (∏ i ∈ (I \ S) \ B, (1 - u i)) := (Finset.mul_sum _ _ _).symm
    _ = (∏ i ∈ S, u i) * 1 := by rw [sum_powerset_prod_mul_sdiff]
    _ = ∏ i ∈ S, u i := mul_one _

/-- Alternating tail bound for the elementary sieve main term:
for `u : ι → ℝ` with `0 ≤ u i ≤ 1`, `s = ∑_{i ∈ I} u i`, and even cutoff `k = 2 * m`:
1. `∑_{S ⊆ I, |S| = r} ∏_{i ∈ S} u i ≤ s^r / r!` for every `r : ℕ`,
2. `|∑_{S ⊆ I, |S| ≤ 2m} (-1)^|S| ∏_{i ∈ S} u i - ∏_{i ∈ I} (1 - u i)| ≤ s ^ (2 * m + 1) / (2 * m + 1)!`. -/
theorem elementary_sieve_truncation_error {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ I, 0 ≤ u i) (hu1 : ∀ i ∈ I, u i ≤ 1) (m : ℕ) :
    let s : ℝ := ∑ i ∈ I, u i
    (∀ r : ℕ, ∑ S ∈ I.powerset.filter (fun S => S.card = r), (∏ i ∈ S, u i) ≤
      s ^ r / (Nat.factorial r : ℝ)) ∧
    |(∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
        (-1 : ℝ) ^ S.card * (∏ i ∈ S, u i)) -
      ∏ i ∈ I, (1 - u i)| ≤
      s ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) := by
  intro s
  letI : DecidableEq ι := Classical.decEq ι
  have hpc : ∀ r, I.powerset.filter (fun S => S.card = r) = I.powersetCard r := by
    intro r
    ext S
    simp [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  have hpart1 : ∀ r : ℕ, ∑ S ∈ I.powerset.filter (fun S => S.card = r), (∏ i ∈ S, u i) ≤
      s ^ r / (Nat.factorial r : ℝ) := by
    intro r
    rw [hpc r]
    have hfpos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [le_div_iff₀ hfpos, mul_comm]
    exact factorial_mul_sum_powersetCard_le I u hu0 r
  refine ⟨hpart1, ?_⟩
  let w : Finset ι → ℝ := fun A => (∏ i ∈ A, u i) * (∏ i ∈ I \ A, (1 - u i))
  have hw0 : ∀ A ∈ I.powerset, 0 ≤ w A := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    exact mul_nonneg
      (Finset.prod_nonneg fun i hi => hu0 i (hA hi))
      (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hu1 i (Finset.mem_sdiff.mp hi).1))
  have hbonf : ∀ A ∈ I.powerset,
      (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
          (-1 : ℝ) ^ S.card * (if ∀ i ∈ S, i ∈ A then 1 else 0)) -
        (∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1),
          (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0)) ≤
        (if ∀ i ∈ I, ¬ i ∈ A then (1 : ℝ) else 0) ∧
      (if ∀ i ∈ I, ¬ i ∈ A then (1 : ℝ) else 0) ≤
        ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
          (-1 : ℝ) ^ S.card * (if ∀ i ∈ S, i ∈ A then 1 else 0) := by
    intro A _
    have h := bonferroni_even_bounds I (fun i => i ∈ A) m
    exact ⟨h.2.1, h.2.2⟩
  have hsum_U :
      ∑ A ∈ I.powerset, w A *
        (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
          (-1 : ℝ) ^ S.card * (if ∀ i ∈ S, i ∈ A then 1 else 0)) =
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
        (-1 : ℝ) ^ S.card * (∏ i ∈ S, u i) := by
    calc ∑ A ∈ I.powerset, w A *
            (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
              (-1 : ℝ) ^ S.card * (if ∀ i ∈ S, i ∈ A then 1 else 0))
      _ = ∑ A ∈ I.powerset, ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
            w A * ((-1 : ℝ) ^ S.card * (if ∀ i ∈ S, i ∈ A then 1 else 0)) := by
          refine Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m), ∑ A ∈ I.powerset,
            w A * ((-1 : ℝ) ^ S.card * (if ∀ i ∈ S, i ∈ A then 1 else 0)) :=
          Finset.sum_comm
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
            (-1 : ℝ) ^ S.card *
              (∑ A ∈ I.powerset, w A * (if ∀ i ∈ S, i ∈ A then 1 else 0)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => by ring
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
            (-1 : ℝ) ^ S.card * (∏ i ∈ S, u i) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [sum_weight_subset I S u (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)]
  have hsum_E :
      ∑ A ∈ I.powerset, w A *
        (∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1),
          (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0)) =
      ∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1), (∏ i ∈ S, u i) := by
    calc ∑ A ∈ I.powerset, w A *
            (∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1),
              (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0))
      _ = ∑ A ∈ I.powerset, ∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1),
            w A * (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1), ∑ A ∈ I.powerset,
            w A * (if ∀ i ∈ S, i ∈ A then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1), (∏ i ∈ S, u i) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          exact sum_weight_subset I S u (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  have hsum_ind :
      ∑ A ∈ I.powerset, w A * (if ∀ i ∈ I, ¬ i ∈ A then (1 : ℝ) else 0) =
        ∏ i ∈ I, (1 - u i) := by
    rw [Finset.sum_eq_single ∅]
    · simp [w]
    · intro A hA hAne
      have hnot : ¬ ∀ i ∈ I, ¬ i ∈ A := by
        intro hall
        apply hAne
        ext x
        rw [Finset.mem_powerset] at hA
        constructor
        · intro hx; exact absurd hx (hall x (hA hx))
        · intro hx; simp at hx
      rw [if_neg hnot, mul_zero]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset I)) h
  have hlo_tot :
      (∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
        (-1 : ℝ) ^ S.card * (∏ i ∈ S, u i)) -
      (∑ S ∈ I.powerset.filter (fun S => S.card = 2 * m + 1), (∏ i ∈ S, u i)) ≤
      ∏ i ∈ I, (1 - u i) := by
    rw [← hsum_U, ← hsum_E, ← hsum_ind, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun A hA => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hbonf A hA).1 (hw0 A hA)
  have hhi_tot :
      ∏ i ∈ I, (1 - u i) ≤
      ∑ S ∈ I.powerset.filter (fun S => S.card ≤ 2 * m),
        (-1 : ℝ) ^ S.card * (∏ i ∈ S, u i) := by
    rw [← hsum_U, ← hsum_ind]
    refine Finset.sum_le_sum fun A hA => ?_
    exact mul_le_mul_of_nonneg_left (hbonf A hA).2 (hw0 A hA)
  have hE_le := hpart1 (2 * m + 1)
  rw [abs_le]
  constructor <;> linarith

end

end PlanarDistinctDistances
