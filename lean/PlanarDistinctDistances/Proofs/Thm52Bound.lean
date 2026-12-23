-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import PlanarDistinctDistances.Defs.Lattice
public import PlanarDistinctDistances.Paper.Statements
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Theorem 5.2 (Every point: `Q(z) H(z) ≤ J √(log 2n)`) — §5.1–5.3

Clean, self-contained definitions for Section 5.1 (`realSubfield`, `coord₁`, `coord₂`,
`denomIdealOf`, `denomQ`, `heightH`, `coreIntSet`) and statement of Theorem 5.2's bound
`Q(z) H(z) ≤ J √(log 2n)` on top of `PlanarDistinctDistances.{thm_5_2_field, lem_5_3, lem_5_4}`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors
open NumberField

namespace PlanarDistinctDistances

noncomputable section

/-- The totally real / real fixed subfield `F = K ∩ ℝ` of a conjugation-stable `K ⊂ ℂ`. -/
def realSubfield (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ where
  carrier := {z | z ∈ K ∧ z.im = 0}
  mul_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨K.mul_mem ha hb, by simp [ha', hb']⟩
  one_mem' := ⟨K.one_mem, by simp⟩
  add_mem' := by rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩; exact ⟨K.add_mem ha hb, by simp [ha', hb']⟩
  zero_mem' := ⟨K.zero_mem, by simp⟩
  algebraMap_mem' := fun q => ⟨K.algebraMap_mem q, by simp⟩
  inv_mem' := by rintro a ⟨ha, ha'⟩; exact ⟨K.inv_mem ha, by simp [ha']⟩

instance instFiniteDimensionalRealSubfield (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    FiniteDimensional ℚ (realSubfield K) :=
  FiniteDimensional.of_injective
    (IntermediateField.inclusion (fun _ h => h.1 : realSubfield K ≤ K)).toLinearMap
    (IntermediateField.inclusion_injective (fun _ h => h.1 : realSubfield K ≤ K))

instance instNumberFieldRealSubfield (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    NumberField (realSubfield K) := ⟨⟩

/-- Second coordinate `z₂` in `z = z₁ + z₂ ω` (`ω ∉ ℝ`). -/
def coord₂ (ω z : ℂ) : ℝ := z.im / ω.im

/-- First coordinate `z₁` in `z = z₁ + z₂ ω` (`ω ∉ ℝ`). -/
def coord₁ (ω z : ℂ) : ℝ := z.re - coord₂ ω z * ω.re

open Classical in
/-- Coordinate pair `φ(z) = (z₁, z₂) ∈ F²` (for `z ∈ K`, with default `0` otherwise). -/
def phiCoords (K : IntermediateField ℚ ℂ) (ω z : ℂ) : realSubfield K × realSubfield K :=
  if h : (coord₁ ω z : ℂ) ∈ realSubfield K ∧ (coord₂ ω z : ℂ) ∈ realSubfield K then
    (⟨_, h.1⟩, ⟨_, h.2⟩) else 0

/-- Integrality of coordinates `φ(z) ∈ 𝒪_F²`. -/
def HasIntCoords (K : IntermediateField ℚ ℂ) (ω z : ℂ) : Prop :=
  IsIntegral ℤ ((phiCoords K ω z).1 : ℂ) ∧ IsIntegral ℤ ((phiCoords K ω z).2 : ℂ)

/-- Denominator ideal `𝔡(z) = {a ∈ 𝒪_F : a φ(z) ∈ 𝒪_F²}` (Definition 5.1). -/
def denomIdealOf (K : IntermediateField ℚ ℂ) (ω z : ℂ) : Ideal (𝓞 (realSubfield K)) where
  carrier := {a | IsIntegral ℤ (((a : realSubfield K) : ℂ) * (phiCoords K ω z).1) ∧
                  IsIntegral ℤ (((a : realSubfield K) : ℂ) * (phiCoords K ω z).2)}
  add_mem' := by
    rintro a b ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩
    exact ⟨by simpa [add_mul] using ha₁.add hb₁, by simpa [add_mul] using ha₂.add hb₂⟩
  zero_mem' := ⟨by simpa using isIntegral_zero, by simpa using isIntegral_zero⟩
  smul_mem' := by
    rintro c a ⟨ha₁, ha₂⟩
    have hc : IsIntegral ℤ (((c : realSubfield K) : ℂ)) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := ℂ)).2 c.2
    exact ⟨by simpa [mul_assoc] using hc.mul ha₁, by simpa [mul_assoc] using hc.mul ha₂⟩

/-- Denominator `Q(z) = N_{F/ℚ} 𝔡(z)` (Definition 5.1). -/
def denomQ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (ω z : ℂ) : ℕ :=
  Ideal.absNorm (denomIdealOf K ω z)

/-- Height `H(z) = ∏_ρ max(1, ‖ρ z‖ / n^{1/d})^{e_ρ}` (Definition 5.1). -/
def heightH (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (ω : ℂ) (n : ℕ) (z : ℂ) : ℝ :=
  ∏ w : InfinitePlace (realSubfield K),
    max 1 (placeNorm w (phiCoords K ω z) / (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w.mult

/-- Core set `U ⊆ P ∩ 𝒪_K` with `|σ x| ≤ M n^{1/d}` and `φ(x) ∈ 𝒪_F²` (§5.1). -/
def coreIntSet (K : IntermediateField ℚ ℂ) (ω : ℂ) (M : ℝ) (P : Finset ℂ) : Set ℂ :=
  {z | z ∈ P ∧ BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) z ∧
       HasIntCoords K ω z}

/-! ### Number-field API bridges -/

private theorem infPlace_apply {F : Type*} [Field F] (w : InfinitePlace F) (x : F) :
    w x = ‖w.embedding x‖ := by
  simp [InfinitePlace.norm_embedding_eq]

private theorem infPlace_nonneg {F : Type*} [Field F] (w : InfinitePlace F) (x : F) :
    0 ≤ w x := by
  rw [infPlace_apply]; exact norm_nonneg _

private theorem infPlace_mul {F : Type*} [Field F] (w : InfinitePlace F) (x y : F) :
    w (x * y) = w x * w y := by
  rw [infPlace_apply, infPlace_apply, infPlace_apply, map_mul, norm_mul]

private theorem infPlace_neg {F : Type*} [Field F] (w : InfinitePlace F) (x : F) :
    w (-x) = w x := by
  rw [infPlace_apply, infPlace_apply, map_neg, norm_neg]

private theorem infPlace_add_le {F : Type*} [Field F] (w : InfinitePlace F) (x y : F) :
    w (x + y) ≤ w x + w y := by
  rw [infPlace_apply, infPlace_apply, infPlace_apply, map_add]; exact norm_add_le _ _

private theorem infPlace_sub_le {F : Type*} [Field F] (w : InfinitePlace F) (x y : F) :
    w (x - y) ≤ w x + w y := by
  rw [infPlace_apply, infPlace_apply, infPlace_apply, map_sub]; exact norm_sub_le _ _

private theorem nf_infPlace_apply (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (w : InfinitePlace (realSubfield K)) (x : realSubfield K) :
    w x = ‖w.embedding x‖ :=
  infPlace_apply w x

private theorem nf_infPlace_sum_mult (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∑ w : InfinitePlace (realSubfield K), w.mult = Module.finrank ℚ (realSubfield K) :=
  InfinitePlace.sum_mult_eq

private theorem nf_infPlace_mult_cases (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (w : InfinitePlace (realSubfield K)) :
    (w.mult = 1 ∧ ∀ x : realSubfield K, (w.embedding x).im = 0) ∨ w.mult = 2 := by
  by_cases h : InfinitePlace.IsReal w
  · left
    refine ⟨by simp [InfinitePlace.mult, h], ?_⟩
    intro x
    have h1 : ComplexEmbedding.IsReal w.embedding := InfinitePlace.isReal_iff.1 h
    have h2 : ComplexEmbedding.conjugate w.embedding = w.embedding :=
      ComplexEmbedding.isReal_iff.1 h1
    have h3 : conj (w.embedding x) = w.embedding x := DFunLike.congr_fun h2 x
    exact Complex.conj_eq_iff_im.1 h3
  · right
    simp [InfinitePlace.mult, h]

private theorem nf_prod_eq_abs_norm (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (x : realSubfield K) :
    ∏ w : InfinitePlace (realSubfield K), w x ^ w.mult = |(Algebra.norm ℚ x : ℝ)| := by
  simpa [InfinitePlace.mult, Rat.cast_abs, Real.norm_eq_abs] using InfinitePlace.prod_eq_abs_norm x

private theorem nf_ideal_absNorm_le_abs_norm (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (I : Ideal (𝓞 (realSubfield K))) (x : 𝓞 (realSubfield K)) (hx : x ∈ I) (hx0 : x ≠ 0) :
    (Ideal.absNorm I : ℝ) ≤ |(Algebra.norm ℚ (x : realSubfield K) : ℝ)| := by
  let F := realSubfield K
  have hle : Ideal.span ({x} : Set (𝓞 F)) ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hx
  have hdvd : Ideal.absNorm I ∣ Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  have hspan_ne : Ideal.span ({x} : Set (𝓞 F)) ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hpos : 0 < Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hspan_ne)
  have hnat : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) :=
    Nat.le_of_dvd hpos hdvd
  have hq : |Algebra.norm ℚ (algebraMap (𝓞 F) F x)| =
      (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) : ℚ) := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F),
        ← FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.coeIdeal_absNorm]
  have hcast : (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) : ℝ) =
      |(Algebra.norm ℚ (x : F) : ℝ)| := by
    have h1 := congr_arg (fun r : ℚ => (r : ℝ)) hq.symm
    rw [Rat.cast_natCast, Rat.cast_abs] at h1
    exact h1
  calc (Ideal.absNorm I : ℝ)
      ≤ (Ideal.absNorm (Ideal.span ({x} : Set (𝓞 F))) : ℝ) := Nat.cast_le.2 hnat
    _ = |(Algebra.norm ℚ (x : F) : ℝ)| := hcast

private theorem nf_one_le_abs_norm (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (x : 𝓞 (realSubfield K)) (hx0 : x ≠ 0) :
    (1 : ℝ) ≤ |(Algebra.norm ℚ (x : realSubfield K) : ℝ)| := by
  have h := nf_ideal_absNorm_le_abs_norm K 1 x (by rw [Ideal.one_eq_top]; trivial) hx0
  simpa using h

private theorem nf_mem_one_of_isIntegral (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (x : realSubfield K) (hx : IsIntegral ℤ x) :
    x ∈ (1 : FractionalIdeal (𝓞 (realSubfield K))⁰ (realSubfield K)) :=
  (FractionalIdeal.mem_one_iff (𝓞 (realSubfield K))⁰).mpr ⟨⟨x, hx⟩, rfl⟩

private theorem nf_exists_small_coord_rep (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ v : realSubfield K × realSubfield K, v ≠ 0 →
      ∃ (a : realSubfield K) (v' : 𝓞 (realSubfield K) × 𝓞 (realSubfield K))
        (q : ℕ) (r₁ r₂ : 𝓞 (realSubfield K)),
        a ≠ 0 ∧ (v'.1 : realSubfield K) = a * v.1 ∧ (v'.2 : realSubfield K) = a * v.2 ∧
        1 ≤ q ∧ q ≤ N₀ ∧ r₁ * v'.1 + r₂ * v'.2 = (q : 𝓞 (realSubfield K)) := by
  let F := realSubfield K
  have hsurj : Function.Surjective (ClassGroup.mk0 : (Ideal (𝓞 F))⁰ → ClassGroup (𝓞 F)) :=
    ClassGroup.mk0_surjective
  choose repI hrepI using hsurj
  let N₀ : ℕ := 1 + ∑ C : ClassGroup (𝓞 F), Ideal.absNorm (repI C : Ideal (𝓞 F))
  refine ⟨N₀, Nat.le_add_right 1 _, ?_⟩
  intro v hv
  obtain ⟨⟨r₁, s₁⟩, h₁⟩ := IsLocalization.surj (𝓞 F)⁰ v.1
  obtain ⟨⟨r₂, s₂⟩, h₂⟩ := IsLocalization.surj (𝓞 F)⁰ v.2
  have hs₁_ne : (s₁ : 𝓞 F) ≠ 0 := nonZeroDivisors.coe_ne_zero s₁
  have hs₂_ne : (s₂ : 𝓞 F) ≠ 0 := nonZeroDivisors.coe_ne_zero s₂
  let s : 𝓞 F := (s₁ : 𝓞 F) * (s₂ : 𝓞 F)
  have hs_ne : s ≠ 0 := mul_ne_zero hs₁_ne hs₂_ne
  have hsF_ne : (s : F) ≠ 0 := fun h => hs_ne (Subtype.ext h)
  let w₁ : 𝓞 F := (s₂ : 𝓞 F) * r₁
  let w₂ : 𝓞 F := (s₁ : 𝓞 F) * r₂
  have hw₁_eq : (w₁ : F) = (s : F) * v.1 := by
    have h₁' : v.1 * ((s₁ : 𝓞 F) : F) = (r₁ : F) := h₁
    change ((s₂ : 𝓞 F) : F) * (r₁ : F) = ((s₁ : 𝓞 F) : F) * ((s₂ : 𝓞 F) : F) * v.1
    rw [← h₁']; ring
  have hw₂_eq : (w₂ : F) = (s : F) * v.2 := by
    have h₂' : v.2 * ((s₂ : 𝓞 F) : F) = (r₂ : F) := h₂
    change ((s₁ : 𝓞 F) : F) * (r₂ : F) = ((s₁ : 𝓞 F) : F) * ((s₂ : 𝓞 F) : F) * v.2
    rw [← h₂']; ring
  let J₀ : Ideal (𝓞 F) := Ideal.span ({w₁, w₂} : Set (𝓞 F))
  have hw₁_mem : w₁ ∈ J₀ := Ideal.subset_span (by simp)
  have hw₂_mem : w₂ ∈ J₀ := Ideal.subset_span (by simp)
  have hJ₀_ne : J₀ ≠ 0 := by
    intro h0
    rw [Ideal.zero_eq_bot] at h0
    have h1_zero : w₁ = 0 := by
      have := hw₁_mem; rw [h0] at this; exact Ideal.mem_bot.mp this
    have h2_zero : w₂ = 0 := by
      have := hw₂_mem; rw [h0] at this; exact Ideal.mem_bot.mp this
    apply hv
    apply Prod.ext
    · have : (s : F) * v.1 = 0 := by rw [← hw₁_eq, h1_zero]; rfl
      exact (mul_eq_zero.mp this).resolve_left hsF_ne
    · have : (s : F) * v.2 = 0 := by rw [← hw₂_eq, h2_zero]; rfl
      exact (mul_eq_zero.mp this).resolve_left hsF_ne
  let J : (Ideal (𝓞 F))⁰ := ⟨J₀, mem_nonZeroDivisors_iff_ne_zero.mpr hJ₀_ne⟩
  let I : (Ideal (𝓞 F))⁰ := repI (ClassGroup.mk0 J)⁻¹
  have hclass : ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ := hrepI (ClassGroup.mk0 J)⁻¹
  obtain ⟨c, hc0, hmul⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hclass
  have hmul_eq : (I : Ideal (𝓞 F)) * J₀ = Ideal.span ({c} : Set (𝓞 F)) := by
    first | exact hmul | exact hmul.symm
  let q : ℕ := Ideal.absNorm (I : Ideal (𝓞 F))
  have hI_ne : (I : Ideal (𝓞 F)) ≠ ⊥ := by
    have h0 : (I : Ideal (𝓞 F)) ≠ 0 := nonZeroDivisors.coe_ne_zero I
    rwa [Ideal.zero_eq_bot] at h0
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI_ne)
  have hq_le : q ≤ N₀ := by
    have h1 : q ≤ ∑ C : ClassGroup (𝓞 F), Ideal.absNorm (repI C : Ideal (𝓞 F)) :=
      Finset.single_le_sum (f := fun C => Ideal.absNorm (repI C : Ideal (𝓞 F)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (ClassGroup.mk0 J)⁻¹)
    dsimp [N₀]
    omega
  have hq_mem : (q : 𝓞 F) ∈ (I : Ideal (𝓞 F)) := Ideal.absNorm_mem (I : Ideal (𝓞 F))
  have hqw₁ : (q : 𝓞 F) * w₁ ∈ Ideal.span ({c} : Set (𝓞 F)) := by
    rw [← hmul_eq]
    exact Ideal.mul_mem_mul hq_mem hw₁_mem
  have hqw₂ : (q : 𝓞 F) * w₂ ∈ Ideal.span ({c} : Set (𝓞 F)) := by
    rw [← hmul_eq]
    exact Ideal.mul_mem_mul hq_mem hw₂_mem
  obtain ⟨v'₁, hv'₁⟩ := Ideal.mem_span_singleton.mp hqw₁
  obtain ⟨v'₂, hv'₂⟩ := Ideal.mem_span_singleton.mp hqw₂
  let L : Ideal (𝓞 F) :=
    { carrier := {y | ∃ x₁ ∈ (I : Ideal (𝓞 F)), ∃ x₂ ∈ (I : Ideal (𝓞 F)), x₁ * w₁ + x₂ * w₂ = y}
      zero_mem' := ⟨0, (I : Ideal (𝓞 F)).zero_mem, 0, (I : Ideal (𝓞 F)).zero_mem, by ring⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        exact ⟨x₁ + y₁, (I : Ideal (𝓞 F)).add_mem hx₁ hy₁,
               x₂ + y₂, (I : Ideal (𝓞 F)).add_mem hx₂ hy₂, by ring⟩
      smul_mem' := by
        rintro r _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        exact ⟨r * x₁, (I : Ideal (𝓞 F)).mul_mem_left r hx₁,
               r * x₂, (I : Ideal (𝓞 F)).mul_mem_left r hx₂, by simp only [smul_eq_mul]; ring⟩ }
  let L' : Ideal (𝓞 F) :=
    { carrier := {b | ∀ a ∈ (I : Ideal (𝓞 F)), a * b ∈ L}
      zero_mem' := fun a _ => by simpa using L.zero_mem
      add_mem' := fun hb₁ hb₂ a ha => by
        rw [mul_add]; exact L.add_mem (hb₁ a ha) (hb₂ a ha)
      smul_mem' := fun r b hb a ha => by
        simp only [smul_eq_mul]
        have heq : a * (r * b) = r * (a * b) := by ring
        rw [heq]
        exact L.mul_mem_left r (hb a ha) }
  have hJ₀_le : J₀ ≤ L' := by
    apply Ideal.span_le.mpr
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · intro a ha; exact ⟨a, ha, 0, (I : Ideal (𝓞 F)).zero_mem, by ring⟩
    · intro a ha; exact ⟨0, (I : Ideal (𝓞 F)).zero_mem, a, ha, by ring⟩
  have hIJ_le : (I : Ideal (𝓞 F)) * J₀ ≤ L :=
    Submodule.mul_le.mpr fun a ha b hb => hJ₀_le hb a ha
  have hc_mem : c ∈ L := hIJ_le (by rw [hmul_eq]; exact Ideal.subset_span (Set.mem_singleton c))
  obtain ⟨x₁, _, x₂, _, hc_eq⟩ := hc_mem
  have hcF_ne : (c : F) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hqF_ne : (q : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let a : F := (q : F) * (s : F) / (c : F)
  have ha_ne : a ≠ 0 := div_ne_zero (mul_ne_zero hqF_ne hsF_ne) hcF_ne
  refine ⟨a, (v'₁, v'₂), q, x₁, x₂, ha_ne, ?_, ?_, hq_pos, hq_le, ?_⟩
  · have h1 : (q : F) * (w₁ : F) = (c : F) * (v'₁ : F) := by
      have h' := congr_arg (algebraMap (𝓞 F) F) hv'₁
      simp only [map_mul, map_natCast] at h'
      exact h'
    rw [hw₁_eq] at h1
    dsimp [a]
    field_simp [hcF_ne]
    linear_combination -h1
  · have h2 : (q : F) * (w₂ : F) = (c : F) * (v'₂ : F) := by
      have h' := congr_arg (algebraMap (𝓞 F) F) hv'₂
      simp only [map_mul, map_natCast] at h'
      exact h'
    rw [hw₂_eq] at h2
    dsimp [a]
    field_simp [hcF_ne]
    linear_combination -h2
  · have hmul_c : c * (x₁ * v'₁ + x₂ * v'₂) = c * (q : 𝓞 F) := by
      calc c * (x₁ * v'₁ + x₂ * v'₂)
          = x₁ * (c * v'₁) + x₂ * (c * v'₂) := by ring
        _ = x₁ * ((q : 𝓞 F) * w₁) + x₂ * ((q : 𝓞 F) * w₂) := by rw [← hv'₁, ← hv'₂]
        _ = (q : 𝓞 F) * (x₁ * w₁ + x₂ * w₂) := by ring
        _ = (q : 𝓞 F) * c := by rw [hc_eq]
        _ = c * (q : 𝓞 F) := by ring
    exact mul_left_cancel₀ hc0 hmul_c

/-! ### Elementary real, complex, and finset helpers -/

private theorem finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hft hgt) (Finset.prod_nonneg hft) (le_trans hfa hga)

private theorem complex_norm_le_abs_re_add_abs_im (z : ℂ) :
    ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [sq_abs z.re, sq_abs z.im, norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

private theorem complex_abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [sq_abs z.re, norm_nonneg z, abs_nonneg z.re, sq_nonneg z.im]

private theorem complex_abs_im_le_norm (z : ℂ) : |z.im| ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  nlinarith [sq_abs z.im, norm_nonneg z, abs_nonneg z.im, sq_nonneg z.re]

private theorem complex_norm_natCast (q : ℕ) : ‖(q : ℂ)‖ = (q : ℝ) := by
  have hsq : ‖(q : ℂ)‖ ^ 2 = (q : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  nlinarith [norm_nonneg (q : ℂ), Nat.cast_nonneg (α := ℝ) q]

private theorem complex_exists_sq_eq (w : ℂ) : ∃ s : ℂ, s * s = w := by
  let r : ℝ := ‖w‖
  have hr : 0 ≤ r := norm_nonneg w
  have hsq : r ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : |w.re| ≤ r := complex_abs_re_le_norm w
  have h1 : 0 ≤ (r + w.re) / 2 := by linarith [(abs_le.1 hre).1]
  have h2 : 0 ≤ (r - w.re) / 2 := by linarith [(abs_le.1 hre).2]
  let u : ℝ := Real.sqrt ((r + w.re) / 2)
  let sgn : ℝ := if 0 ≤ w.im then 1 else -1
  let v : ℝ := sgn * Real.sqrt ((r - w.re) / 2)
  refine ⟨⟨u, v⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re]
    have hu : u * u = (r + w.re) / 2 := Real.mul_self_sqrt h1
    have hsgn : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hv : v * v = (r - w.re) / 2 := by
      dsimp [v]
      calc sgn * Real.sqrt ((r - w.re) / 2) * (sgn * Real.sqrt ((r - w.re) / 2))
          = (sgn * sgn) * (Real.sqrt ((r - w.re) / 2) * Real.sqrt ((r - w.re) / 2)) := by ring
        _ = 1 * ((r - w.re) / 2) := by rw [hsgn, Real.mul_self_sqrt h2]
        _ = (r - w.re) / 2 := one_mul _
    linarith
  · simp only [Complex.mul_im]
    have huv : Real.sqrt ((r + w.re) / 2) * Real.sqrt ((r - w.re) / 2) = |w.im| / 2 := by
      rw [← Real.sqrt_mul h1]
      have hprod : (r + w.re) / 2 * ((r - w.re) / 2) = (|w.im| / 2) ^ 2 := by
        rw [div_pow, sq_abs]
        nlinarith
      rw [hprod, Real.sqrt_sq (by positivity)]
    have hsgn_im : sgn * |w.im| = w.im := by
      dsimp [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · have h' : w.im < 0 := lt_of_not_ge h
        rw [abs_of_neg h']; ring
    dsimp [u, v]
    calc Real.sqrt ((r + w.re) / 2) * (sgn * Real.sqrt ((r - w.re) / 2)) +
          sgn * Real.sqrt ((r - w.re) / 2) * Real.sqrt ((r + w.re) / 2)
        = 2 * sgn * (Real.sqrt ((r + w.re) / 2) * Real.sqrt ((r - w.re) / 2)) := by ring
      _ = 2 * sgn * (|w.im| / 2) := by rw [huv]
      _ = sgn * |w.im| := by ring
      _ = w.im := hsgn_im

private theorem pow_lt_pow_of_lt {a b : ℝ} {m : ℕ} (ha : 0 < a) (hab : a < b) (hm : 0 < m) :
    a ^ m < b ^ m := by
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ j =>
      have hk : 0 < j + 1 := Nat.succ_pos j
      have h1 : a ^ (j + 1) < b ^ (j + 1) := ih hk
      have hb : 0 < b := lt_trans ha hab
      have ha_pow : 0 < a ^ (j + 1) := pow_pos ha _
      rw [pow_succ a (j + 1), pow_succ b (j + 1)]
      nlinarith

private theorem pow_le_pow_of_le {a b : ℝ} {m : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ m ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a k, pow_succ b k]
    have hb : 0 ≤ b := le_trans ha hab
    have hpow : 0 ≤ a ^ k := pow_nonneg ha _
    nlinarith

private theorem cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      have : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum s f 2).symm
    rw [this]; ring
  linarith

private theorem finset_card_eq_sum_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) :
    s.card = ∑ b ∈ s.image f, (s.filter (fun a => f a = b)).card := by
  have hbi : s = (s.image f).biUnion (fun b => s.filter (fun a => f a = b)) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro ha; exact ⟨f a, ⟨a, ha, rfl⟩, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩; exact ha
  have hdisj : Set.PairwiseDisjoint (↑(s.image f) : Set β)
      (fun b => s.filter (fun a => f a = b)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  conv_lhs => rw [hbi]
  exact Finset.card_biUnion hdisj

private theorem geom_half_sum_le (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ (k + 1) =
        (1 / 2) * ∑ k ∈ Finset.range n, ((1 : ℝ) / 2) ^ k := by
      rw [Finset.mul_sum]
      congr 1; ext k; ring
    rw [h1]
    linarith

private theorem dyadic_shell_exists {x X : ℝ} (hx1 : 1 ≤ x) (hxX : x ≤ X) :
    ∃ k ∈ Finset.range (⌊Real.log X / Real.log 2⌋₊ + 1),
      (2 : ℝ) ^ k ≤ x ∧ x < (2 : ℝ) ^ (k + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_le : Real.log x ≤ Real.log X := Real.log_le_log (by linarith) hxX
  let k : ℕ := ⌊Real.log x / Real.log 2⌋₊
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [Finset.mem_range]
    have hk : k ≤ ⌊Real.log X / Real.log 2⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right hlog_le (le_of_lt hlog2))
    omega
  · have hk_le : (k : ℝ) ≤ Real.log x / Real.log 2 :=
      Nat.floor_le (div_nonneg hlogx (le_of_lt hlog2))
    have h1 : (k : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).1 hk_le
    calc (2 : ℝ) ^ k = (Real.exp (Real.log 2)) ^ k := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp ((k : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 h1
      _ = x := Real.exp_log (by linarith)
  · have hlt : Real.log x / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : Real.log x < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      exact (div_lt_iff₀ hlog2).1 hlt
    calc x = Real.exp (Real.log x) := (Real.exp_log (by linarith)).symm
      _ < Real.exp (((k + 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_lt_exp.2 h1
      _ = (Real.exp (Real.log 2)) ^ (k + 1) := Real.exp_nat_mul _ _
      _ = (2 : ℝ) ^ (k + 1) := by rw [Real.exp_log (by norm_num)]

private theorem isIntegral_natCast_ring {R : Type*} [CommRing R] (q : ℕ) :
    IsIntegral ℤ (q : R) := by
  induction q with
  | zero => simpa using (isIntegral_zero : IsIntegral ℤ (0 : R))
  | succ n ih => simpa [Nat.cast_succ] using ih.add isIntegral_one

private theorem isIntegral_conj {z : ℂ} (hz : IsIntegral ℤ z) : IsIntegral ℤ (conj z) := by
  rcases hz with ⟨p, hp, hpe⟩
  refine ⟨p, hp, ?_⟩
  have h2 := congr_arg (starRingEnd ℂ) hpe
  rw [Polynomial.hom_eval₂, map_zero] at h2
  have hc : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  rw [hc] at h2
  exact h2

private theorem isIntegral_F_iff_C (K : IntermediateField ℚ ℂ) (x : realSubfield K) :
    IsIntegral ℤ x ↔ IsIntegral ℤ (x : ℂ) :=
  (isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := ℂ)).symm

/-! ### Coordinates `phiCoords`, degree `d = 2m`, bilinear form `B2`, and `G2` -/

private theorem mem_realSubfield_coords (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {z : ℂ} (hz : z ∈ K) :
    (coord₁ ω z : ℂ) ∈ realSubfield K ∧ (coord₂ ω z : ℂ) ∈ realSubfield K := by
  have hωsub : ω - conj ω ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp [Complex.conj_im] at him
    exact hωim him
  have h2_eq : (coord₂ ω z : ℂ) = (z - conj z) / (ω - conj ω) := by
    rw [eq_div_iff hωsub]
    apply Complex.ext
    · simp [Complex.conj_re, Complex.conj_im]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        Complex.sub_re, Complex.conj_im, Complex.conj_re, zero_mul, add_zero, sub_neg_eq_add,
        coord₂]
      field_simp [hωim] <;> ring
  have h2K : (coord₂ ω z : ℂ) ∈ K := by
    rw [h2_eq]
    exact K.div_mem (K.sub_mem hz (hconj z hz)) (K.sub_mem hωK (hconj ω hωK))
  have h1_eq : (coord₁ ω z : ℂ) = z - (coord₂ ω z : ℂ) * ω := by
    apply Complex.ext
    · simp [coord₁]
    · simp only [Complex.ofReal_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, coord₂]
      field_simp [hωim] <;> ring
  have h1K : (coord₁ ω z : ℂ) ∈ K := by
    rw [h1_eq]
    exact K.sub_mem hz (K.mul_mem h2K hωK)
  exact ⟨⟨h1K, Complex.ofReal_im _⟩, ⟨h2K, Complex.ofReal_im _⟩⟩

private theorem phiCoords_decomp (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {z : ℂ} (hz : z ∈ K) :
    ((phiCoords K ω z).1 : ℂ) + ((phiCoords K ω z).2 : ℂ) * ω = z := by
  have hmem := mem_realSubfield_coords K hconj ω hωK hωim hz
  simp only [phiCoords, dif_pos hmem]
  apply Complex.ext
  · simp [coord₁]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, coord₂]
    field_simp [hωim] <;> ring

private theorem realSubfield_coe_eq_re (K : IntermediateField ℚ ℂ) (a : realSubfield K) :
    (a : ℂ) = ((a : ℂ).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [a.2.2]

private theorem phiCoords_eq_of_decomp (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) (a b : realSubfield K) :
    phiCoords K ω ((a : ℂ) + (b : ℂ) * ω) = (a, b) := by
  have hz : (a : ℂ) + (b : ℂ) * ω ∈ K := K.add_mem a.2.1 (K.mul_mem b.2.1 hωK)
  have hmem := mem_realSubfield_coords K hconj ω hωK hωim hz
  simp only [phiCoords, dif_pos hmem]
  have hb_re : coord₂ ω ((a : ℂ) + (b : ℂ) * ω) = (b : ℂ).re := by
    simp only [coord₂, Complex.add_im, Complex.mul_im, a.2.2, b.2.2, zero_mul, add_zero, zero_add]
    field_simp [hωim] <;> ring
  have ha_re : coord₁ ω ((a : ℂ) + (b : ℂ) * ω) = (a : ℂ).re := by
    simp only [coord₁, hb_re, Complex.add_re, Complex.mul_re, b.2.2, zero_mul, sub_zero]
    ring
  apply Prod.ext <;> apply Subtype.ext
  · change (coord₁ ω ((a : ℂ) + (b : ℂ) * ω) : ℂ) = (a : ℂ)
    rw [ha_re, ← realSubfield_coe_eq_re]
  · change (coord₂ ω ((a : ℂ) + (b : ℂ) * ω) : ℂ) = (b : ℂ)
    rw [hb_re, ← realSubfield_coe_eq_re]

private theorem phiCoords_add (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    phiCoords K ω (x + y) = phiCoords K ω x + phiCoords K ω y := by
  have hx' := phiCoords_decomp K hconj ω hωK hωim hx
  have hy' := phiCoords_decomp K hconj ω hωK hωim hy
  have hsum : (((phiCoords K ω x).1 + (phiCoords K ω y).1 : realSubfield K) : ℂ) +
      (((phiCoords K ω x).2 + (phiCoords K ω y).2 : realSubfield K) : ℂ) * ω = x + y := by
    push_cast
    linear_combination hx' + hy'
  rw [← hsum]
  exact phiCoords_eq_of_decomp K hconj ω hωK hωim _ _

private theorem phiCoords_sub (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    phiCoords K ω (x - y) = phiCoords K ω x - phiCoords K ω y := by
  have hx' := phiCoords_decomp K hconj ω hωK hωim hx
  have hy' := phiCoords_decomp K hconj ω hωK hωim hy
  have hdiff : (((phiCoords K ω x).1 - (phiCoords K ω y).1 : realSubfield K) : ℂ) +
      (((phiCoords K ω x).2 - (phiCoords K ω y).2 : realSubfield K) : ℂ) * ω = x - y := by
    push_cast
    linear_combination hx' - hy'
  rw [← hdiff]
  exact phiCoords_eq_of_decomp K hconj ω hωK hωim _ _

private theorem phiCoords_inj (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (h : phiCoords K ω x = phiCoords K ω y) : x = y := by
  rw [← phiCoords_decomp K hconj ω hωK hωim hx, ← phiCoords_decomp K hconj ω hωK hωim hy, h]

private theorem finrank_eq_two_mul (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    Module.finrank ℚ K = 2 * Module.finrank ℚ (realSubfield K) := by
  let e : (realSubfield K × realSubfield K) ≃ₗ[ℚ] K :=
    { toFun := fun p => ⟨(p.1 : ℂ) + (p.2 : ℂ) * ω, K.add_mem p.1.2.1 (K.mul_mem p.2.2.1 hωK)⟩
      invFun := fun z => phiCoords K ω (z : ℂ)
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add]
        push_cast
        ring
      map_smul' := fun c p => by
        apply Subtype.ext
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
        simp [Algebra.smul_def]
        ring
      left_inv := fun p => phiCoords_eq_of_decomp K hconj ω hωK hωim p.1 p.2
      right_inv := fun z => Subtype.ext (phiCoords_decomp K hconj ω hωK hωim z.2) }
  rw [← e.finrank_eq, Module.finrank_prod, two_mul]

private def omegaTrace (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) : realSubfield K :=
  ⟨ω + conj ω, K.add_mem hωK (hconj ω hωK), by simp [Complex.conj_im]⟩

private def omegaNorm (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) : realSubfield K :=
  ⟨ω * conj ω, K.mul_mem hωK (hconj ω hωK), by simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring⟩

private def omegaDisc (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) : realSubfield K :=
  4 * omegaNorm K hconj ω hωK - omegaTrace K hconj ω hωK ^ 2

private theorem omegaTrace_isIntegral (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) :
    IsIntegral ℤ (omegaTrace K hconj ω hωK) :=
  (isIntegral_F_iff_C K _).2 (hωint.add (isIntegral_conj hωint))

private theorem omegaNorm_isIntegral (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) :
    IsIntegral ℤ (omegaNorm K hconj ω hωK) :=
  (isIntegral_F_iff_C K _).2 (hωint.mul (isIntegral_conj hωint))

private theorem omegaDisc_isIntegral (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) :
    IsIntegral ℤ (omegaDisc K hconj ω hωK) := by
  unfold omegaDisc
  exact ((isIntegral_natCast_ring 4).mul (omegaNorm_isIntegral K hconj ω hωK hωint)).sub
    ((omegaTrace_isIntegral K hconj ω hωK hωint).pow 2)

private theorem omegaDisc_ne_zero (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    omegaDisc K hconj ω hωK ≠ 0 := by
  intro h
  have hC : ((omegaDisc K hconj ω hωK : realSubfield K) : ℂ) = 0 := congr_arg Subtype.val h
  have h4 : ((4 : realSubfield K) : ℂ) = (4 : ℂ) := map_ofNat (realSubfield K).val 4
  have heq : ((omegaDisc K hconj ω hωK : realSubfield K) : ℂ) = -(ω - conj ω) ^ 2 := by
    simp only [omegaDisc, omegaNorm, omegaTrace]
    push_cast
    rw [h4]
    ring
  rw [heq] at hC
  have hsub : ω - conj ω = 0 := by
    have hsq : (ω - conj ω) ^ 2 = 0 := by linear_combination -hC
    exact sq_eq_zero_iff.1 hsq
  have him := congr_arg Complex.im hsub
  simp [Complex.conj_im] at him
  exact hωim him

private theorem phiCoords_mul (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    let t₀ := omegaTrace K hconj ω hωK
    let ν := omegaNorm K hconj ω hωK
    let px := phiCoords K ω x
    let py := phiCoords K ω y
    phiCoords K ω (x * y) =
      (px.1 * py.1 - ν * px.2 * py.2, px.1 * py.2 + px.2 * py.1 + t₀ * px.2 * py.2) := by
  intro t₀ ν px py
  have hx' := phiCoords_decomp K hconj ω hωK hωim hx
  have hy' := phiCoords_decomp K hconj ω hωK hωim hy
  have hωsq : ω * ω = (t₀ : ℂ) * ω - (ν : ℂ) := by
    simp only [t₀, ν, omegaTrace, omegaNorm]
    ring
  have hprod : ((px.1 * py.1 - ν * px.2 * py.2 : realSubfield K) : ℂ) +
      ((px.1 * py.2 + px.2 * py.1 + t₀ * px.2 * py.2 : realSubfield K) : ℂ) * ω = x * y := by
    rw [← hx', ← hy']
    push_cast
    linear_combination -(px.2 : ℂ) * (py.2 : ℂ) * hωsq
  rw [← hprod]
  exact phiCoords_eq_of_decomp K hconj ω hωK hωim _ _

private def extHom (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (ρ : realSubfield K →+* ℂ) (α : ℂ)
    (hα : α * α = ρ (omegaTrace K hconj ω hωK) * α - ρ (omegaNorm K hconj ω hωK)) :
    K →+* ℂ where
  toFun z := ρ (phiCoords K ω (z : ℂ)).1 + ρ (phiCoords K ω (z : ℂ)).2 * α
  map_one' := by
    have h1 : phiCoords K ω (1 : ℂ) = (1, 0) := by
      have : ((1 : realSubfield K) : ℂ) + ((0 : realSubfield K) : ℂ) * ω = (1 : ℂ) := by
        simp
      rw [← this]
      exact phiCoords_eq_of_decomp K hconj ω hωK hωim 1 0
    simp [h1]
  map_zero' := by
    have h0 : phiCoords K ω (0 : ℂ) = (0, 0) := by
      have : ((0 : realSubfield K) : ℂ) + ((0 : realSubfield K) : ℂ) * ω = (0 : ℂ) := by
        simp
      rw [← this]
      exact phiCoords_eq_of_decomp K hconj ω hωK hωim 0 0
    simp [h0]
  map_add' x y := by
    change ρ (phiCoords K ω ((x : ℂ) + (y : ℂ))).1 + ρ (phiCoords K ω ((x : ℂ) + (y : ℂ))).2 * α = _
    rw [phiCoords_add K hconj ω hωK hωim x.2 y.2]
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_mul' x y := by
    change ρ (phiCoords K ω ((x : ℂ) * (y : ℂ))).1 + ρ (phiCoords K ω ((x : ℂ) * (y : ℂ))).2 * α = _
    rw [phiCoords_mul K hconj ω hωK hωim x.2 y.2]
    simp only [map_sub, map_add, map_mul]
    linear_combination -ρ (phiCoords K ω (x : ℂ)).2 * ρ (phiCoords K ω (y : ℂ)).2 * hα

private theorem exists_phiCoords_box_const (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    ∃ C_φ : ℝ, 1 ≤ C_φ ∧ ∀ (R : ℝ), 0 ≤ R → ∀ x : ℂ, BoxPt K R x →
      ∀ w : InfinitePlace (realSubfield K), placeNorm w (phiCoords K ω x) ≤ C_φ * R := by
  let t₀ := omegaTrace K hconj ω hωK
  let ν := omegaNorm K hconj ω hωK
  let D_G := omegaDisc K hconj ω hωK
  have hDG : D_G ≠ 0 := omegaDisc_ne_zero K hconj ω hωK hωim
  have hs_ex : ∀ w : InfinitePlace (realSubfield K),
      ∃ s : ℂ, s * s = -(w.embedding D_G) ∧ s ≠ 0 := by
    intro w
    rcases complex_exists_sq_eq (-(w.embedding D_G)) with ⟨s, hs⟩
    refine ⟨s, hs, ?_⟩
    intro hs0
    rw [hs0, zero_mul] at hs
    have h0 : w.embedding D_G = 0 := by linear_combination hs
    exact (map_ne_zero w.embedding).2 hDG h0
  choose s hs_sq hs_ne using hs_ex
  let α₁ : InfinitePlace (realSubfield K) → ℂ := fun w => (w.embedding t₀ + s w) / 2
  let α₂ : InfinitePlace (realSubfield K) → ℂ := fun w => (w.embedding t₀ - s w) / 2
  let C_w : InfinitePlace (realSubfield K) → ℝ :=
    fun w => max (2 / ‖s w‖) (1 + 2 * ‖α₁ w‖ / ‖s w‖)
  refine ⟨1 + ∑ w : InfinitePlace (realSubfield K), C_w w, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ w : InfinitePlace (realSubfield K), C_w w :=
      Finset.sum_nonneg fun w _ => le_trans (by positivity) (le_max_left _ _)
    linarith
  · intro R hR x ⟨hxK, _, hbox⟩ w
    have hD : w.embedding D_G = 4 * w.embedding ν - w.embedding t₀ ^ 2 := by
      simp [D_G, omegaDisc, map_ofNat, t₀, ν]
    have hα₁ : α₁ w * α₁ w = w.embedding t₀ * α₁ w - w.embedding ν := by
      have hss : s w * s w = w.embedding t₀ ^ 2 - 4 * w.embedding ν := by
        rw [hs_sq w, hD]; ring
      dsimp [α₁]
      linear_combination hss / 4
    have hα₂ : α₂ w * α₂ w = w.embedding t₀ * α₂ w - w.embedding ν := by
      have hss : s w * s w = w.embedding t₀ ^ 2 - 4 * w.embedding ν := by
        rw [hs_sq w, hD]; ring
      dsimp [α₂]
      linear_combination hss / 4
    let σ₁ := extHom K hconj ω hωK hωim w.embedding (α₁ w) hα₁
    let σ₂ := extHom K hconj ω hωK hωim w.embedding (α₂ w) hα₂
    have h1 : ‖σ₁ ⟨x, hxK⟩‖ ≤ R := hbox σ₁
    have h2 : ‖σ₂ ⟨x, hxK⟩‖ ≤ R := hbox σ₂
    have hdiff : σ₁ ⟨x, hxK⟩ - σ₂ ⟨x, hxK⟩ = w.embedding (phiCoords K ω x).2 * s w := by
      change (w.embedding (phiCoords K ω x).1 + w.embedding (phiCoords K ω x).2 * α₁ w) -
          (w.embedding (phiCoords K ω x).1 + w.embedding (phiCoords K ω x).2 * α₂ w) = _
      dsimp [α₁, α₂]; ring
    have hs_pos : 0 < ‖s w‖ := norm_pos_iff.2 (hs_ne w)
    have hcoord2 : w (phiCoords K ω x).2 ≤ (2 / ‖s w‖) * R := by
      rw [nf_infPlace_apply]
      have hmul : ‖w.embedding (phiCoords K ω x).2‖ * ‖s w‖ ≤ 2 * R := by
        rw [← norm_mul, ← hdiff]
        calc ‖σ₁ ⟨x, hxK⟩ - σ₂ ⟨x, hxK⟩‖
            ≤ ‖σ₁ ⟨x, hxK⟩‖ + ‖σ₂ ⟨x, hxK⟩‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add h1 h2
          _ = 2 * R := by ring
      rw [div_mul_eq_mul_div, le_div_iff₀ hs_pos]
      exact hmul
    have hcoord1 : w (phiCoords K ω x).1 ≤ (1 + 2 * ‖α₁ w‖ / ‖s w‖) * R := by
      rw [nf_infPlace_apply]
      have heq1 : w.embedding (phiCoords K ω x).1 =
          σ₁ ⟨x, hxK⟩ - w.embedding (phiCoords K ω x).2 * α₁ w := by
        change _ = (w.embedding (phiCoords K ω x).1 + w.embedding (phiCoords K ω x).2 * α₁ w) - _
        ring
      rw [heq1]
      have h2' : ‖w.embedding (phiCoords K ω x).2‖ ≤ (2 / ‖s w‖) * R := by
        rwa [← nf_infPlace_apply]
      calc ‖σ₁ ⟨x, hxK⟩ - w.embedding (phiCoords K ω x).2 * α₁ w‖
          ≤ ‖σ₁ ⟨x, hxK⟩‖ + ‖w.embedding (phiCoords K ω x).2 * α₁ w‖ := norm_sub_le _ _
        _ = ‖σ₁ ⟨x, hxK⟩‖ + ‖w.embedding (phiCoords K ω x).2‖ * ‖α₁ w‖ := by rw [norm_mul]
        _ ≤ R + ((2 / ‖s w‖) * R) * ‖α₁ w‖ :=
            add_le_add h1 (mul_le_mul_of_nonneg_right h2' (norm_nonneg _))
        _ = (1 + 2 * ‖α₁ w‖ / ‖s w‖) * R := by ring
    have hCw_le : C_w w ≤ 1 + ∑ w' : InfinitePlace (realSubfield K), C_w w' := by
      have hmem : C_w w ≤ ∑ w' : InfinitePlace (realSubfield K), C_w w' :=
        Finset.single_le_sum (f := C_w)
          (fun w' _ => le_trans (by positivity) (le_max_left (2 / ‖s w'‖) _))
          (Finset.mem_univ w)
      linarith
    unfold placeNorm
    apply max_le
    · calc w (phiCoords K ω x).1 ≤ (1 + 2 * ‖α₁ w‖ / ‖s w‖) * R := hcoord1
        _ ≤ C_w w * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hR
        _ ≤ (1 + ∑ w' : InfinitePlace (realSubfield K), C_w w') * R :=
            mul_le_mul_of_nonneg_right hCw_le hR
    · calc w (phiCoords K ω x).2 ≤ (2 / ‖s w‖) * R := hcoord2
        _ ≤ C_w w * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR
        _ ≤ (1 + ∑ w' : InfinitePlace (realSubfield K), C_w w') * R :=
            mul_le_mul_of_nonneg_right hCw_le hR

/-! ### Bilinear form `B2`, Gram matrix `G2`, and determinant `det2` -/

private def B2 {F : Type*} [CommRing F] (t₀ ν : F) (u v : F × F) : F :=
  2 * u.1 * v.1 + t₀ * (u.1 * v.2 + u.2 * v.1) + 2 * ν * u.2 * v.2

private def G2 {F : Type*} [CommRing F] (t₀ ν : F) (v : F × F) : F × F :=
  (2 * v.1 + t₀ * v.2, t₀ * v.1 + 2 * ν * v.2)

private def G2_adj {F : Type*} [CommRing F] (t₀ ν : F) (v : F × F) : F × F :=
  (2 * ν * v.1 - t₀ * v.2, -t₀ * v.1 + 2 * v.2)

private def det2 {F : Type*} [CommRing F] (u v : F × F) : F :=
  u.1 * v.2 - u.2 * v.1

private theorem B2_eq_dot_G2_left {F : Type*} [CommRing F] (t₀ ν : F) (u v : F × F) :
    B2 t₀ ν u v = (G2 t₀ ν u).1 * v.1 + (G2 t₀ ν u).2 * v.2 := by
  simp only [B2, G2]; ring

private theorem B2_eq_dot_G2_right {F : Type*} [CommRing F] (t₀ ν : F) (u v : F × F) :
    B2 t₀ ν u v = u.1 * (G2 t₀ ν v).1 + u.2 * (G2 t₀ ν v).2 := by
  simp only [B2, G2]; ring

private theorem G2_adj_G2 {F : Type*} [CommRing F] (t₀ ν : F) (v : F × F) :
    G2_adj t₀ ν (G2 t₀ ν v) = ((4 * ν - t₀ ^ 2) * v.1, (4 * ν - t₀ ^ 2) * v.2) := by
  apply Prod.ext <;> simp only [G2, G2_adj] <;> ring

private theorem B2_smul_left {F : Type*} [CommRing F] (t₀ ν c : F) (u v : F × F) :
    B2 t₀ ν (c * u.1, c * u.2) v = c * B2 t₀ ν u v := by
  simp only [B2]; ring

private theorem B2_smul_right {F : Type*} [CommRing F] (t₀ ν c : F) (u v : F × F) :
    B2 t₀ ν u (c * v.1, c * v.2) = c * B2 t₀ ν u v := by
  simp only [B2]; ring

private theorem B2_add_left {F : Type*} [CommRing F] (t₀ ν : F) (u₁ u₂ v : F × F) :
    B2 t₀ ν (u₁ + u₂) v = B2 t₀ ν u₁ v + B2 t₀ ν u₂ v := by
  simp only [B2, Prod.fst_add, Prod.snd_add]; ring

private theorem B2_sub_left {F : Type*} [CommRing F] (t₀ ν : F) (u₁ u₂ v : F × F) :
    B2 t₀ ν (u₁ - u₂) v = B2 t₀ ν u₁ v - B2 t₀ ν u₂ v := by
  simp only [B2, Prod.fst_sub, Prod.snd_sub]; ring

private theorem B2_complex_eq (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    ((B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK)
      (phiCoords K ω x) (phiCoords K ω y) : realSubfield K) : ℂ) =
      x * conj y + conj x * y := by
  have hx' := phiCoords_decomp K hconj ω hωK hωim hx
  have hy' := phiCoords_decomp K hconj ω hωK hωim hy
  have hcx1 : conj ((phiCoords K ω x).1 : ℂ) = ((phiCoords K ω x).1 : ℂ) :=
    Complex.conj_eq_iff_im.2 (phiCoords K ω x).1.2.2
  have hcx2 : conj ((phiCoords K ω x).2 : ℂ) = ((phiCoords K ω x).2 : ℂ) :=
    Complex.conj_eq_iff_im.2 (phiCoords K ω x).2.2.2
  have hcy1 : conj ((phiCoords K ω y).1 : ℂ) = ((phiCoords K ω y).1 : ℂ) :=
    Complex.conj_eq_iff_im.2 (phiCoords K ω y).1.2.2
  have hcy2 : conj ((phiCoords K ω y).2 : ℂ) = ((phiCoords K ω y).2 : ℂ) :=
    Complex.conj_eq_iff_im.2 (phiCoords K ω y).2.2.2
  have hcx : conj x = ((phiCoords K ω x).1 : ℂ) + ((phiCoords K ω x).2 : ℂ) * conj ω := by
    conv_lhs => rw [← hx']
    rw [map_add, map_mul, hcx1, hcx2]
  have hcy : conj y = ((phiCoords K ω y).1 : ℂ) + ((phiCoords K ω y).2 : ℂ) * conj ω := by
    conv_lhs => rw [← hy']
    rw [map_add, map_mul, hcy1, hcy2]
  have h2 : ((2 : realSubfield K) : ℂ) = (2 : ℂ) := map_ofNat (realSubfield K).val 2
  have hrhs : (((phiCoords K ω x).1 : ℂ) + ((phiCoords K ω x).2 : ℂ) * ω) *
        (((phiCoords K ω y).1 : ℂ) + ((phiCoords K ω y).2 : ℂ) * conj ω) +
      (((phiCoords K ω x).1 : ℂ) + ((phiCoords K ω x).2 : ℂ) * conj ω) *
        (((phiCoords K ω y).1 : ℂ) + ((phiCoords K ω y).2 : ℂ) * ω) =
      x * conj y + conj x * y := by
    rw [hx', hy', hcx, hcy]
  rw [← hrhs]
  simp only [B2, omegaTrace, omegaNorm]
  push_cast
  rw [h2]
  ring

private theorem equidistant_to_B2 (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {x y z : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) (hdist : dist z x = dist z y) :
    2 * B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK)
      (phiCoords K ω z) (phiCoords K ω (y - x)) =
    B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK)
      (phiCoords K ω (x + y)) (phiCoords K ω (y - x)) := by
  have hnorm : ‖z - x‖ = ‖z - y‖ := by simpa [dist_eq_norm] using hdist
  have hsq : Complex.normSq (z - x) = Complex.normSq (z - y) := by
    have h1 := congr_arg (fun t : ℝ => t ^ 2) hnorm
    simpa [Complex.sq_norm] using h1
  have hmc : (z - x) * conj (z - x) = (z - y) * conj (z - y) := by
    rw [Complex.mul_conj, Complex.mul_conj, hsq]
  have h2 : ((2 : realSubfield K) : ℂ) = (2 : ℂ) := map_ofNat (realSubfield K).val 2
  apply Subtype.val_injective
  push_cast
  rw [h2, B2_complex_eq K hconj ω hωK hωim hz (K.sub_mem hy hx),
      B2_complex_eq K hconj ω hωK hωim (K.add_mem hx hy) (K.sub_mem hy hx)]
  simp only [map_sub, map_add] at hmc ⊢
  linear_combination 2 * hmc

private theorem placeNorm_nonneg {F : Type*} [Field F] (w : InfinitePlace F) (v : F × F) :
    0 ≤ placeNorm w v :=
  le_trans (infPlace_nonneg w v.1) (le_max_left _ _)

private theorem placeNorm_add_le {F : Type*} [Field F] (w : InfinitePlace F) (u v : F × F) :
    placeNorm w (u + v) ≤ placeNorm w u + placeNorm w v := by
  unfold placeNorm
  apply max_le
  · calc w (u.1 + v.1) ≤ w u.1 + w v.1 := infPlace_add_le w _ _
      _ ≤ max (w u.1) (w u.2) + max (w v.1) (w v.2) := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc w (u.2 + v.2) ≤ w u.2 + w v.2 := infPlace_add_le w _ _
      _ ≤ max (w u.1) (w u.2) + max (w v.1) (w v.2) := add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem placeNorm_sub_le {F : Type*} [Field F] (w : InfinitePlace F) (u v : F × F) :
    placeNorm w (u - v) ≤ placeNorm w u + placeNorm w v := by
  unfold placeNorm
  apply max_le
  · calc w (u.1 - v.1) ≤ w u.1 + w v.1 := infPlace_sub_le w _ _
      _ ≤ max (w u.1) (w u.2) + max (w v.1) (w v.2) := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc w (u.2 - v.2) ≤ w u.2 + w v.2 := infPlace_sub_le w _ _
      _ ≤ max (w u.1) (w u.2) + max (w v.1) (w v.2) := add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem infPlace_two (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (w : InfinitePlace (realSubfield K)) : w (2 : realSubfield K) = 2 := by
  rw [nf_infPlace_apply]
  have h2 : w.embedding (2 : realSubfield K) = (2 : ℂ) := map_ofNat w.embedding 2
  rw [h2]
  norm_num

private theorem infPlace_B2_le (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (w : InfinitePlace (realSubfield K)) (t₀ ν : realSubfield K)
    (u v : realSubfield K × realSubfield K) :
    w (B2 t₀ ν u v) ≤ (2 + 2 * w t₀ + 2 * w ν) * placeNorm w u * placeNorm w v := by
  unfold B2
  have hu1 : w u.1 ≤ placeNorm w u := le_max_left _ _
  have hu2 : w u.2 ≤ placeNorm w u := le_max_right _ _
  have hv1 : w v.1 ≤ placeNorm w v := le_max_left _ _
  have hv2 : w v.2 ≤ placeNorm w v := le_max_right _ _
  have hpu : 0 ≤ placeNorm w u := placeNorm_nonneg w u
  have hpv : 0 ≤ placeNorm w v := placeNorm_nonneg w v
  have hw2 : w (2 : realSubfield K) = 2 := infPlace_two K w
  have h1 : w (2 * u.1 * v.1) ≤ 2 * placeNorm w u * placeNorm w v := by
    rw [infPlace_mul, infPlace_mul, hw2]
    have := mul_le_mul hu1 hv1 (infPlace_nonneg w _) hpu
    nlinarith
  have h2 : w (t₀ * (u.1 * v.2 + u.2 * v.1)) ≤ 2 * w t₀ * placeNorm w u * placeNorm w v := by
    rw [infPlace_mul]
    have ha : w (u.1 * v.2 + u.2 * v.1) ≤ 2 * placeNorm w u * placeNorm w v := by
      calc w (u.1 * v.2 + u.2 * v.1)
          ≤ w (u.1 * v.2) + w (u.2 * v.1) := infPlace_add_le w _ _
        _ = w u.1 * w v.2 + w u.2 * w v.1 := by rw [infPlace_mul, infPlace_mul]
        _ ≤ placeNorm w u * placeNorm w v + placeNorm w u * placeNorm w v :=
            add_le_add (mul_le_mul hu1 hv2 (infPlace_nonneg w _) hpu)
              (mul_le_mul hu2 hv1 (infPlace_nonneg w _) hpu)
        _ = 2 * placeNorm w u * placeNorm w v := by ring
    have := mul_le_mul_of_nonneg_left ha (infPlace_nonneg w t₀)
    linarith
  have h3 : w (2 * ν * u.2 * v.2) ≤ 2 * w ν * placeNorm w u * placeNorm w v := by
    rw [infPlace_mul, infPlace_mul, infPlace_mul, hw2]
    have := mul_le_mul hu2 hv2 (infPlace_nonneg w _) hpu
    have hν := infPlace_nonneg w ν
    nlinarith
  calc w (2 * u.1 * v.1 + t₀ * (u.1 * v.2 + u.2 * v.1) + 2 * ν * u.2 * v.2)
      ≤ w (2 * u.1 * v.1 + t₀ * (u.1 * v.2 + u.2 * v.1)) + w (2 * ν * u.2 * v.2) :=
        infPlace_add_le w _ _
    _ ≤ w (2 * u.1 * v.1) + w (t₀ * (u.1 * v.2 + u.2 * v.1)) + w (2 * ν * u.2 * v.2) :=
        add_le_add (infPlace_add_le w _ _) le_rfl
    _ ≤ 2 * placeNorm w u * placeNorm w v + 2 * w t₀ * placeNorm w u * placeNorm w v +
          2 * w ν * placeNorm w u * placeNorm w v := by linarith
    _ = (2 + 2 * w t₀ + 2 * w ν) * placeNorm w u * placeNorm w v := by ring

private theorem placeNorm_G2_adj_le (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (w : InfinitePlace (realSubfield K)) (t₀ ν : realSubfield K)
    (v : realSubfield K × realSubfield K) :
    placeNorm w (G2_adj t₀ ν v) ≤ (2 + w t₀ + 2 * w ν) * placeNorm w v := by
  have hv1 : w v.1 ≤ placeNorm w v := le_max_left _ _
  have hv2 : w v.2 ≤ placeNorm w v := le_max_right _ _
  have hpv : 0 ≤ placeNorm w v := placeNorm_nonneg w v
  have hw2 : w (2 : realSubfield K) = 2 := infPlace_two K w
  have ht : 0 ≤ w t₀ := infPlace_nonneg w t₀
  have hν : 0 ≤ w ν := infPlace_nonneg w ν
  unfold placeNorm G2_adj
  apply max_le
  · calc w (2 * ν * v.1 - t₀ * v.2)
        ≤ w (2 * ν * v.1) + w (t₀ * v.2) := infPlace_sub_le w _ _
      _ = 2 * w ν * w v.1 + w t₀ * w v.2 := by rw [infPlace_mul, infPlace_mul, infPlace_mul, hw2]
      _ ≤ 2 * w ν * placeNorm w v + w t₀ * placeNorm w v := by nlinarith
      _ ≤ (2 + w t₀ + 2 * w ν) * placeNorm w v := by nlinarith
  · calc w (-t₀ * v.1 + 2 * v.2)
        ≤ w (-t₀ * v.1) + w (2 * v.2) := infPlace_add_le w _ _
      _ = w t₀ * w v.1 + 2 * w v.2 := by rw [infPlace_mul, infPlace_neg, infPlace_mul, hw2]
      _ ≤ w t₀ * placeNorm w v + 2 * placeNorm w v := by nlinarith
      _ ≤ (2 + w t₀ + 2 * w ν) * placeNorm w v := by nlinarith

private theorem exists_G2_lower_const (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    ∃ C_G : ℝ, 1 ≤ C_G ∧ ∀ (w : InfinitePlace (realSubfield K))
      (v : realSubfield K × realSubfield K),
      placeNorm w v ≤ C_G * placeNorm w (G2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK) v) := by
  let t₀ := omegaTrace K hconj ω hωK
  let ν := omegaNorm K hconj ω hωK
  let D_G := omegaDisc K hconj ω hωK
  have hDG : D_G ≠ 0 := omegaDisc_ne_zero K hconj ω hωK hωim
  have hDG_pos : ∀ w : InfinitePlace (realSubfield K), 0 < w D_G := by
    intro w
    rw [nf_infPlace_apply]
    exact norm_pos_iff.2 ((map_ne_zero w.embedding).2 hDG)
  refine ⟨1 + ∑ w : InfinitePlace (realSubfield K), (2 + w t₀ + 2 * w ν) / w D_G, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ w : InfinitePlace (realSubfield K), (2 + w t₀ + 2 * w ν) / w D_G :=
      Finset.sum_nonneg fun w _ => div_nonneg (by linarith [infPlace_nonneg w t₀, infPlace_nonneg w ν])
        (le_of_lt (hDG_pos w))
    linarith
  · intro w v
    have hmul : w D_G * placeNorm w v ≤ (2 + w t₀ + 2 * w ν) * placeNorm w (G2 t₀ ν v) := by
      have h1 : placeNorm w (G2_adj t₀ ν (G2 t₀ ν v)) = w D_G * placeNorm w v := by
        rw [G2_adj_G2]
        exact h10_placeNorm_smul w D_G v
      rw [← h1]
      exact placeNorm_G2_adj_le K w t₀ ν (G2 t₀ ν v)
    have hle : placeNorm w v ≤ ((2 + w t₀ + 2 * w ν) / w D_G) * placeNorm w (G2 t₀ ν v) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (hDG_pos w), mul_comm]
      exact hmul
    have hconst : (2 + w t₀ + 2 * w ν) / w D_G ≤
        1 + ∑ w' : InfinitePlace (realSubfield K), (2 + w' t₀ + 2 * w' ν) / w' D_G := by
      have hmem := Finset.single_le_sum (f := fun w' => (2 + w' t₀ + 2 * w' ν) / w' D_G)
        (fun w' _ => div_nonneg (by linarith [infPlace_nonneg w' t₀, infPlace_nonneg w' ν])
          (le_of_lt (hDG_pos w')))
        (Finset.mem_univ w)
      linarith
    exact le_trans hle (mul_le_mul_of_nonneg_right hconst (placeNorm_nonneg w _))

/-! ### Directions in `ℙ¹(F)` and balanced integral representatives -/

open Classical in
private def dirOf {F : Type*} [Field F] (v : F × F) : Option F :=
  if v.1 = 0 then none else some (v.2 / v.1)

open Classical in
private def lamOf {F : Type*} [Field F] (v u : F × F) : F :=
  if v.1 = 0 then u.2 / v.2 else u.1 / v.1

private theorem dirOf_smul {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (v : F × F) :
    dirOf (a * v.1, a * v.2) = dirOf v := by
  unfold dirOf
  by_cases hv : v.1 = 0
  · simp [hv]
  · have hav : a * v.1 ≠ 0 := mul_ne_zero ha hv
    simp [hv, hav, mul_div_mul_left _ _ ha]

private theorem eq_smul_of_dirOf_eq {F : Type*} [Field F] {v u : F × F} (hv : v ≠ 0)
    (h : dirOf u = dirOf v) :
    u = (lamOf v u * v.1, lamOf v u * v.2) := by
  unfold dirOf at h
  unfold lamOf
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 ≠ 0 := by
      intro h2; exact hv (Prod.ext hv1 h2)
    simp only [hv1, ↓reduceIte] at h ⊢
    by_cases hu1 : u.1 = 0
    · apply Prod.ext
      · simp [hu1]
      · simp [div_mul_cancel₀ _ hv2]
    · simp [hu1] at h
  · simp only [hv1, ↓reduceIte] at h ⊢
    by_cases hu1 : u.1 = 0
    · simp [hu1] at h
    · simp only [hu1, ↓reduceIte, Option.some.injEq] at h
      apply Prod.ext
      · exact (div_mul_cancel₀ _ hv1).symm
      · calc u.2 = u.1 * (u.2 / u.1) := (mul_div_cancel₀ _ hu1).symm
          _ = u.1 * (v.2 / v.1) := by rw [h]
          _ = u.1 / v.1 * v.2 := by ring

private theorem ortho_eq_lamOf {F : Type*} [Field F] {gv p : F × F}
    (hgv : gv ≠ 0) (horth : p.1 * gv.1 + p.2 * gv.2 = 0) :
    p = (lamOf (-gv.2, gv.1) p * (-gv.2), lamOf (-gv.2, gv.1) p * gv.1) := by
  let u : F × F := (-gv.2, gv.1)
  have hu_ne : u ≠ 0 := by
    intro h
    exact hgv (Prod.ext (congr_arg Prod.snd h) (neg_eq_zero.1 (congr_arg Prod.fst h)))
  change p = (lamOf u p * u.1, lamOf u p * u.2)
  unfold lamOf
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := fun h2 => hu_ne (Prod.ext hu1 h2)
    have hgv2 : gv.2 = 0 := neg_eq_zero.1 hu1
    have hgv1 : gv.1 ≠ 0 := hu2
    have hp1 : p.1 = 0 := by
      have : p.1 * gv.1 = 0 := by
        rw [hgv2, mul_zero, add_zero] at horth
        exact horth
      exact (mul_eq_zero.1 this).resolve_right hgv1
    simp only [hu1, ↓reduceIte]
    apply Prod.ext
    · dsimp only; rw [hp1, mul_zero]
    · dsimp only; exact (div_mul_cancel₀ _ hu2).symm
  · simp only [hu1, ↓reduceIte]
    apply Prod.ext
    · dsimp only; exact (div_mul_cancel₀ _ hu1).symm
    · dsimp only
      change p.2 = p.1 / (-gv.2) * gv.1
      have hneg : -gv.2 ≠ 0 := hu1
      rw [div_mul_eq_mul_div, eq_div_iff hneg]
      linear_combination -horth

private theorem det2_ne_zero_of_dirOf_ne {F : Type*} [Field F] {u v : F × F}
    (hu : u ≠ 0) (hv : v ≠ 0) (h : dirOf u ≠ dirOf v) :
    det2 u v ≠ 0 := by
  intro hdet
  apply h
  unfold det2 at hdet
  unfold dirOf
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext hu1 h2)
    have hv1 : v.1 = 0 := by
      have : u.2 * v.1 = 0 := by rw [hu1, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
      exact (mul_eq_zero.1 this).resolve_left hu2
    simp [hu1, hv1]
  · by_cases hv1 : v.1 = 0
    · have hv2 : v.2 = 0 := by
        have : u.1 * v.2 = 0 := by rw [hv1, mul_zero, sub_zero] at hdet; exact hdet
        exact (mul_eq_zero.1 this).resolve_left hu1
      exact absurd (Prod.ext hv1 hv2) hv
    · simp only [hu1, hv1, ↓reduceIte, Option.some.injEq]
      rw [div_eq_div_iff hu1 hv1]
      linear_combination -hdet

private theorem sizeR_ge_one_of_int (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (v : 𝓞 (realSubfield K) × 𝓞 (realSubfield K))
    (hv : ((v.1 : realSubfield K), (v.2 : realSubfield K)) ≠ 0) :
    1 ≤ sizeR (realSubfield K) ((v.1 : realSubfield K), (v.2 : realSubfield K)) := by
  let m := Module.finrank ℚ (realSubfield K)
  have hm : 0 < m := Module.finrank_pos
  have hprod : 1 ≤ ∏ w : InfinitePlace (realSubfield K),
      placeNorm w ((v.1 : realSubfield K), (v.2 : realSubfield K)) ^ w.mult := by
    by_cases h1 : v.1 ≠ 0
    · calc (1 : ℝ) ≤ |(Algebra.norm ℚ (v.1 : realSubfield K) : ℝ)| :=
            nf_one_le_abs_norm K v.1 h1
        _ = ∏ w : InfinitePlace (realSubfield K), w (v.1 : realSubfield K) ^ w.mult :=
            (nf_prod_eq_abs_norm K _).symm
        _ ≤ ∏ w : InfinitePlace (realSubfield K),
              placeNorm w ((v.1 : realSubfield K), (v.2 : realSubfield K)) ^ w.mult :=
            finset_prod_le_prod (fun w _ => pow_nonneg (infPlace_nonneg w _) _)
              (fun w _ => pow_le_pow_of_le (infPlace_nonneg w _) (le_max_left _ _))
    · push_neg at h1
      have h2 : v.2 ≠ 0 := by
        intro h2
        apply hv
        apply Prod.ext <;> simp [h1, h2]
      calc (1 : ℝ) ≤ |(Algebra.norm ℚ (v.2 : realSubfield K) : ℝ)| :=
            nf_one_le_abs_norm K v.2 h2
        _ = ∏ w : InfinitePlace (realSubfield K), w (v.2 : realSubfield K) ^ w.mult :=
            (nf_prod_eq_abs_norm K _).symm
        _ ≤ ∏ w : InfinitePlace (realSubfield K),
              placeNorm w ((v.1 : realSubfield K), (v.2 : realSubfield K)) ^ w.mult :=
            finset_prod_le_prod (fun w _ => pow_nonneg (infPlace_nonneg w _) _)
              (fun w _ => pow_le_pow_of_le (infPlace_nonneg w _) (le_max_right _ _))
  unfold sizeR
  exact Real.one_le_rpow hprod (by positivity)

private theorem exists_balanced_rep (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ (N₀ : ℕ) (κ₂ : ℝ), 1 ≤ N₀ ∧ 1 ≤ κ₂ ∧
      ∀ d : Option (realSubfield K),
        ∃ (v : 𝓞 (realSubfield K) × 𝓞 (realSubfield K)) (q : ℕ)
          (r₁ r₂ : 𝓞 (realSubfield K)),
          ((v.1 : realSubfield K), (v.2 : realSubfield K)) ≠ 0 ∧
          dirOf ((v.1 : realSubfield K), (v.2 : realSubfield K)) = d ∧
          1 ≤ q ∧ q ≤ N₀ ∧ r₁ * v.1 + r₂ * v.2 = (q : 𝓞 (realSubfield K)) ∧
          1 ≤ sizeR (realSubfield K) ((v.1 : realSubfield K), (v.2 : realSubfield K)) ∧
          ∀ w : InfinitePlace (realSubfield K),
            κ₂⁻¹ * sizeR (realSubfield K) ((v.1 : realSubfield K), (v.2 : realSubfield K)) ≤
              placeNorm w ((v.1 : realSubfield K), (v.2 : realSubfield K)) ∧
            placeNorm w ((v.1 : realSubfield K), (v.2 : realSubfield K)) ≤
              κ₂ * sizeR (realSubfield K) ((v.1 : realSubfield K), (v.2 : realSubfield K)) := by
  rcases nf_exists_small_coord_rep K with ⟨N₀, hN₀, hrep⟩
  rcases PlanarDistinctDistances.lem_5_4 (realSubfield K) with ⟨κ, hκ, hbal⟩
  let m := Module.finrank ℚ (realSubfield K)
  have hm : 0 < m := Module.finrank_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hκ_pos : 0 < κ := by linarith
  refine ⟨N₀, κ ^ 2, hN₀, by nlinarith, ?_⟩
  intro d
  let v₀ : realSubfield K × realSubfield K :=
    match d with
    | none => (0, 1)
    | some t => (1, t)
  have hv₀_ne : v₀ ≠ 0 := by
    cases d <;> simp [v₀]
  have hv₀_dir : dirOf v₀ = d := by
    cases d <;> simp [v₀, dirOf]
  rcases hrep v₀ hv₀_ne with ⟨a, v', q, r₁, r₂, ha, hv'1, hv'2, hq1, hqN, hr⟩
  let v'_F : realSubfield K × realSubfield K := ((v'.1 : realSubfield K), (v'.2 : realSubfield K))
  have hv'_ne : v'_F ≠ 0 := by
    intro h0
    apply hv₀_ne
    have h1 : a * v₀.1 = 0 := by rw [← hv'1]; exact congr_arg Prod.fst h0
    have h2 : a * v₀.2 = 0 := by rw [← hv'2]; exact congr_arg Prod.snd h0
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_left ha) ((mul_eq_zero.1 h2).resolve_left ha)
  have hv'_dir : dirOf v'_F = d := by
    have : v'_F = (a * v₀.1, a * v₀.2) := Prod.ext hv'1 hv'2
    rw [this, dirOf_smul ha, hv₀_dir]
  rcases hbal v'_F hv'_ne with ⟨η, hη⟩
  let v : 𝓞 (realSubfield K) × 𝓞 (realSubfield K) := ((η : 𝓞 (realSubfield K)) * v'.1,
    (η : 𝓞 (realSubfield K)) * v'.2)
  let v_F : realSubfield K × realSubfield K := ((v.1 : realSubfield K), (v.2 : realSubfield K))
  have hη_ne : ((η : 𝓞 (realSubfield K)) : realSubfield K) ≠ 0 := by
    intro h0
    have h1 : (η : 𝓞 (realSubfield K)) = 0 := Subtype.ext h0
    have h2 : (1 : 𝓞 (realSubfield K)) = 0 := by
      calc (1 : 𝓞 (realSubfield K)) = ((η⁻¹ : (𝓞 (realSubfield K))ˣ) : 𝓞 (realSubfield K)) *
            (η : 𝓞 (realSubfield K)) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = 0 := by rw [h1, mul_zero]
    exact one_ne_zero h2
  have hv_eq : v_F = (((η : 𝓞 (realSubfield K)) : realSubfield K) * v'_F.1,
      ((η : 𝓞 (realSubfield K)) : realSubfield K) * v'_F.2) := by
    apply Prod.ext <;> simp [v_F, v, v'_F]
  have hv_ne : v_F ≠ 0 := by
    intro h0
    apply hv'_ne
    rw [hv_eq] at h0
    have h1 : ((η : 𝓞 (realSubfield K)) : realSubfield K) * v'_F.1 = 0 := congr_arg Prod.fst h0
    have h2 : ((η : 𝓞 (realSubfield K)) : realSubfield K) * v'_F.2 = 0 := congr_arg Prod.snd h0
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hη_ne) ((mul_eq_zero.1 h2).resolve_left hη_ne)
  have hv_dir : dirOf v_F = d := by
    rw [hv_eq, dirOf_smul hη_ne, hv'_dir]
  have hR'_nonneg : 0 ≤ sizeR (realSubfield K) v'_F :=
    Real.rpow_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (placeNorm_nonneg w _) _) _
  have hR_le : sizeR (realSubfield K) v_F ≤ κ * sizeR (realSubfield K) v'_F := by
    have hprod_le : ∏ w : InfinitePlace (realSubfield K), placeNorm w v_F ^ w.mult ≤
        (κ * sizeR (realSubfield K) v'_F) ^ m := by
      calc ∏ w : InfinitePlace (realSubfield K), placeNorm w v_F ^ w.mult
          ≤ ∏ w : InfinitePlace (realSubfield K), (κ * sizeR (realSubfield K) v'_F) ^ w.mult :=
            finset_prod_le_prod (fun w _ => pow_nonneg (placeNorm_nonneg w _) _)
              (fun w _ => pow_le_pow_of_le (placeNorm_nonneg w _) (by rw [hv_eq]; exact (hη w).2))
        _ = (κ * sizeR (realSubfield K) v'_F) ^ ∑ w : InfinitePlace (realSubfield K), w.mult :=
            Finset.prod_pow_eq_pow_sum _ _ _
        _ = (κ * sizeR (realSubfield K) v'_F) ^ m := by rw [nf_infPlace_sum_mult]
    unfold sizeR
    calc (∏ w : InfinitePlace (realSubfield K), placeNorm w v_F ^ w.mult) ^ ((1 : ℝ) / (m : ℝ))
        ≤ ((κ * sizeR (realSubfield K) v'_F) ^ m) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun w _ => pow_nonneg (placeNorm_nonneg w _) _)
            hprod_le (by positivity)
      _ = ((κ * sizeR (realSubfield K) v'_F) ^ (m : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = (κ * sizeR (realSubfield K) v'_F) ^ ((m : ℝ) * ((1 : ℝ) / (m : ℝ))) := by
          rw [← Real.rpow_mul (mul_nonneg (le_of_lt hκ_pos) hR'_nonneg)]
      _ = κ * sizeR (realSubfield K) v'_F := by
          rw [mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one]
  have hR_ge : κ⁻¹ * sizeR (realSubfield K) v'_F ≤ sizeR (realSubfield K) v_F := by
    have hκR'_nn : 0 ≤ κ⁻¹ * sizeR (realSubfield K) v'_F :=
      mul_nonneg (inv_nonneg.2 (le_of_lt hκ_pos)) hR'_nonneg
    have hprod_ge : (κ⁻¹ * sizeR (realSubfield K) v'_F) ^ m ≤
        ∏ w : InfinitePlace (realSubfield K), placeNorm w v_F ^ w.mult := by
      calc (κ⁻¹ * sizeR (realSubfield K) v'_F) ^ m
          = (κ⁻¹ * sizeR (realSubfield K) v'_F) ^ ∑ w : InfinitePlace (realSubfield K), w.mult := by
            rw [nf_infPlace_sum_mult]
        _ = ∏ w : InfinitePlace (realSubfield K), (κ⁻¹ * sizeR (realSubfield K) v'_F) ^ w.mult :=
            (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ w : InfinitePlace (realSubfield K), placeNorm w v_F ^ w.mult :=
            finset_prod_le_prod (fun w _ => pow_nonneg hκR'_nn _)
              (fun w _ => pow_le_pow_of_le hκR'_nn (by rw [hv_eq]; exact (hη w).1))
    unfold sizeR
    calc κ⁻¹ * sizeR (realSubfield K) v'_F
        = (κ⁻¹ * sizeR (realSubfield K) v'_F) ^ ((m : ℝ) * ((1 : ℝ) / (m : ℝ))) := by
          rw [mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one]
      _ = ((κ⁻¹ * sizeR (realSubfield K) v'_F) ^ (m : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
          rw [Real.rpow_mul hκR'_nn]
      _ = ((κ⁻¹ * sizeR (realSubfield K) v'_F) ^ m) ^ ((1 : ℝ) / (m : ℝ)) := by
          rw [Real.rpow_natCast]
      _ ≤ (∏ w : InfinitePlace (realSubfield K), placeNorm w v_F ^ w.mult) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hκR'_nn _) hprod_ge (by positivity)
  refine ⟨v, q, ((η⁻¹ : (𝓞 (realSubfield K))ˣ) : 𝓞 (realSubfield K)) * r₁,
    ((η⁻¹ : (𝓞 (realSubfield K))ˣ) : 𝓞 (realSubfield K)) * r₂,
    hv_ne, hv_dir, hq1, hqN, ?_, sizeR_ge_one_of_int K v hv_ne, ?_⟩
  · have hinv : ((η⁻¹ : (𝓞 (realSubfield K))ˣ) : 𝓞 (realSubfield K)) *
        (η : 𝓞 (realSubfield K)) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc ((η⁻¹ : (𝓞 (realSubfield K))ˣ) : 𝓞 (realSubfield K)) * r₁ * v.1 +
          ((η⁻¹ : (𝓞 (realSubfield K))ˣ) : 𝓞 (realSubfield K)) * r₂ * v.2
        = (((η⁻¹ : (𝓞 (realSubfield K))ˣ) : 𝓞 (realSubfield K)) * (η : 𝓞 (realSubfield K))) *
            (r₁ * v'.1 + r₂ * v'.2) := by dsimp [v]; ring
      _ = (q : 𝓞 (realSubfield K)) := by rw [hinv, one_mul, hr]
  · intro w
    have hηw := hη w
    rw [← hv_eq] at hηw
    constructor
    · calc (κ ^ 2)⁻¹ * sizeR (realSubfield K) v_F
          = κ⁻¹ * (κ⁻¹ * sizeR (realSubfield K) v_F) := by rw [sq, mul_inv, mul_assoc]
        _ ≤ κ⁻¹ * sizeR (realSubfield K) v'_F := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [inv_mul_le_iff₀ hκ_pos]
            exact hR_le
        _ ≤ placeNorm w v_F := hηw.1
    · calc placeNorm w v_F ≤ κ * sizeR (realSubfield K) v'_F := hηw.2
        _ ≤ κ * (κ * sizeR (realSubfield K) v_F) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hκ_pos)
            rw [← inv_mul_le_iff₀ hκ_pos]
            exact hR_ge
        _ = κ ^ 2 * sizeR (realSubfield K) v_F := by ring

/-! ### Counting integral elements in a box via `lem_5_3` -/

private theorem count_ringOfIntegers_box (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : ℝ), 1 ≤ S →
      ∀ (T : Finset (realSubfield K)),
        (∀ x ∈ T, IsIntegral ℤ x ∧ ∀ w : InfinitePlace (realSubfield K), w x ≤ S) →
        (T.card : ℝ) ≤ c * S ^ Module.finrank ℚ (realSubfield K) := by
  rcases PlanarDistinctDistances.lem_5_3 (realSubfield K) with ⟨c₀, hc₀⟩
  let c : ℝ := max (c₀ * ((FractionalIdeal.absNorm
    (1 : FractionalIdeal (𝓞 (realSubfield K))⁰ (realSubfield K)) : ℚ) : ℝ)⁻¹) 1
  refine ⟨c, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro S hS T hT
  have h1 := hc₀ 1 le_rfl (fun _ => S) (fun _ => hS)
  have hsub : (↑T : Set (realSubfield K)) ⊆
      {x : realSubfield K | x ∈ (1 : FractionalIdeal (𝓞 (realSubfield K))⁰ (realSubfield K)) ∧
        ∀ w : InfinitePlace (realSubfield K), w x ≤ S} := by
    intro x hx
    rcases hT x hx with ⟨hint, hbd⟩
    exact ⟨nf_mem_one_of_isIntegral K x hint, hbd⟩
  have hle : T.card ≤
      ({x : realSubfield K | x ∈ (1 : FractionalIdeal (𝓞 (realSubfield K))⁰ (realSubfield K)) ∧
        ∀ w : InfinitePlace (realSubfield K), w x ≤ S} : Set (realSubfield K)).ncard := by
    have hnc := Set.ncard_le_ncard hsub h1.1
    simpa using hnc
  have hprod : ∏ w : InfinitePlace (realSubfield K), S ^ w.mult =
      S ^ Module.finrank ℚ (realSubfield K) := by
    rw [Finset.prod_pow_eq_pow_sum, nf_infPlace_sum_mult]
  calc (T.card : ℝ)
      ≤ (({x : realSubfield K | x ∈ (1 : FractionalIdeal (𝓞 (realSubfield K))⁰ (realSubfield K)) ∧
          ∀ w : InfinitePlace (realSubfield K), w x ≤ S} : Set (realSubfield K)).ncard : ℝ) :=
        Nat.cast_le.2 hle
    _ ≤ c₀ * ((FractionalIdeal.absNorm
          (1 : FractionalIdeal (𝓞 (realSubfield K))⁰ (realSubfield K)) : ℚ) : ℝ)⁻¹ *
          ∏ w : InfinitePlace (realSubfield K), S ^ w.mult := h1.2
    _ ≤ c * ∏ w : InfinitePlace (realSubfield K), S ^ w.mult :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (by linarith) _)
    _ = c * S ^ Module.finrank ℚ (realSubfield K) := by rw [hprod]

/-! ### Step 1: Lower bound on equidistant pairs -/

private theorem equidistant_pairs_lower (C c₁ : ℝ) (hC : 1 ≤ C) (hc₁ : 0 < c₁)
    (P U : Finset ℂ) (hUP : U ⊆ P) (hDB : DistBound C P)
    (hU : c₁ * P.card ≤ U.card)
    (hn2 : 2 ≤ P.card)
    (hn_exp : Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2) ≤ 2 * (P.card : ℝ))
    (z : ℂ) (hz : z ∈ P) :
    (c₁ ^ 2 / (4 * C)) * P.card * Real.sqrt (Real.log (2 * P.card)) ≤
      (((U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2 ∧ dist z xy.1 = dist z xy.2)).card : ℝ) := by
  classical
  let n : ℝ := P.card
  let L : ℝ := Real.log (2 * n)
  have hC_pos : 0 < C := by linarith
  have hn_pos : 0 < n := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.2 hn2
    linarith
  have h2n_pos : 0 < 2 * n := by linarith
  have hmin_pos : 0 < min c₁ (c₁ ^ 2) := lt_min hc₁ (sq_pos_of_pos hc₁)
  have hL_ge : (4 * C / min c₁ (c₁ ^ 2)) ^ 2 ≤ L := by
    calc (4 * C / min c₁ (c₁ ^ 2)) ^ 2
        = Real.log (Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (2 * n) := Real.log_le_log (Real.exp_pos _) hn_exp
  have hsqrtL_ge : 4 * C / min c₁ (c₁ ^ 2) ≤ Real.sqrt L := by
    calc 4 * C / min c₁ (c₁ ^ 2)
        = Real.sqrt ((4 * C / min c₁ (c₁ ^ 2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL_ge
  have hsqrtL_pos : 0 < Real.sqrt L := lt_of_lt_of_le (by positivity) hsqrtL_ge
  have hL_nonneg : 0 ≤ L := le_trans (sq_nonneg _) hL_ge
  let S := U.image (dist z)
  have hS_sub : S ⊆ insert 0 (distSet P) := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨x, hxU, rfl⟩
    by_cases hzx : z = x
    · simp [hzx]
    · exact Finset.mem_insert_of_mem (h8_dist_mem_distSet hz (hUP hxU) hzx)
  have hS_card : (S.card : ℝ) ≤ (D P : ℝ) + 1 := by
    have h1 : S.card ≤ (insert 0 (distSet P)).card := Finset.card_le_card hS_sub
    have h2 : (insert 0 (distSet P)).card ≤ (distSet P).card + 1 := Finset.card_insert_le _ _
    have h3 : S.card ≤ D P + 1 := le_trans h1 h2
    exact_mod_cast h3
  have hU' : c₁ * n ≤ (U.card : ℝ) := hU
  have hU_pos : 0 < (U.card : ℝ) := lt_of_lt_of_le (mul_pos hc₁ hn_pos) hU'
  have hU_nonempty : U.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 hU_pos)
  have hS_pos : 0 < (S.card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (hU_nonempty.image (dist z)))
  have hU_sum : (U.card : ℝ) = ∑ r ∈ S, ((U.filter (fun x => dist z x = r)).card : ℝ) := by
    exact_mod_cast finset_card_eq_sum_fibers U (dist z)
  let E := (U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2 ∧ dist z xy.1 = dist z xy.2)
  let EqSet := (U ×ˢ U).filter (fun xy => dist z xy.1 = dist z xy.2)
  have hEq_sum : (EqSet.card : ℝ) = ∑ r ∈ S, ((U.filter (fun x => dist z x = r)).card : ℝ) ^ 2 := by
    have hbi : EqSet = S.biUnion (fun r =>
        (U.filter (fun x => dist z x = r)) ×ˢ (U.filter (fun x => dist z x = r))) := by
      ext ⟨x, y⟩
      simp only [EqSet, S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        exact ⟨dist z x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩⟩
      · rintro ⟨r, _, ⟨hx, hxr⟩, ⟨hy, hyr⟩⟩
        exact ⟨⟨hx, hy⟩, hxr.trans hyr.symm⟩
    have hdisj : Set.PairwiseDisjoint (↑S : Set ℝ)
        (fun r => (U.filter (fun x => dist z x = r)) ×ˢ (U.filter (fun x => dist z x = r))) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
    have hnat : EqSet.card = ∑ r ∈ S, (U.filter (fun x => dist z x = r)).card ^ 2 := by
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_product, sq]
    exact_mod_cast hnat
  have hsplit : (E.card : ℝ) + (U.card : ℝ) = (EqSet.card : ℝ) := by
    let diag := U.image (fun x => (x, x))
    have hdisj : Disjoint E diag := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [E, diag, Finset.mem_filter, Finset.mem_image] at h1 h2
      rcases h2 with ⟨a, _, ha⟩
      have hxy : x = y := by
        have := Prod.mk.inj ha
        exact this.1.symm.trans this.2
      exact h1.2.1 hxy
    have hunion : E ∪ diag = EqSet := by
      ext ⟨x, y⟩
      simp only [E, diag, EqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image]
      constructor
      · rintro (⟨⟨hx, hy⟩, _, hxy⟩ | ⟨a, ha, hpair⟩)
        · exact ⟨⟨hx, hy⟩, hxy⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          exact ⟨⟨ha, ha⟩, rfl⟩
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        by_cases h : x = y
        · right; exact ⟨x, hx, by simp [h]⟩
        · left; exact ⟨⟨hx, hy⟩, h, hxy⟩
    have hdiag_card : diag.card = U.card :=
      Finset.card_image_of_injective U (fun a b h => (Prod.mk.inj h).1)
    have hnat : E.card + U.card = EqSet.card := by
      rw [← hdiag_card, ← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hnat
  have hcs : (U.card : ℝ) ^ 2 ≤ (S.card : ℝ) * ((E.card : ℝ) + (U.card : ℝ)) := by
    rw [hsplit, hEq_sum, hU_sum]
    exact cauchy_schwarz_finset S _
  have hsqrtL_le_Cn : Real.sqrt L ≤ C * n := by
    have hlog_le : L ≤ 2 * n := by
      have := Real.log_le_sub_one_of_pos h2n_pos
      linarith
    have h2n_le : 2 * n ≤ n ^ 2 := by
      have hn2' : (2 : ℝ) ≤ n := Nat.cast_le.2 hn2
      nlinarith
    have hn_le_Cn : n ≤ C * n := by nlinarith
    have hsq_le : Real.sqrt L ^ 2 ≤ (C * n) ^ 2 := by
      rw [Real.sq_sqrt hL_nonneg]
      have : n ^ 2 ≤ (C * n) ^ 2 := by nlinarith
      linarith
    have hCn_nn : 0 ≤ C * n := mul_nonneg (by linarith) (le_of_lt hn_pos)
    nlinarith [Real.sqrt_nonneg L]
  have hS_upper : (S.card : ℝ) ≤ 2 * C * n / Real.sqrt L := by
    have h1 : 1 ≤ C * n / Real.sqrt L := (one_le_div hsqrtL_pos).2 hsqrtL_le_Cn
    have hDB' : (D P : ℝ) ≤ C * n / Real.sqrt L := hDB
    have h2 : 2 * C * n / Real.sqrt L = C * n / Real.sqrt L + C * n / Real.sqrt L := by ring
    linarith
  have hEU_ge : (c₁ ^ 2 / (2 * C)) * n * Real.sqrt L ≤ (E.card : ℝ) + (U.card : ℝ) := by
    have hU2 : (c₁ * n) ^ 2 ≤ (U.card : ℝ) ^ 2 := by nlinarith [mul_pos hc₁ hn_pos]
    have h1 : (c₁ * n) ^ 2 ≤ (2 * C * n / Real.sqrt L) * ((E.card : ℝ) + (U.card : ℝ)) := by
      calc (c₁ * n) ^ 2 ≤ (U.card : ℝ) ^ 2 := hU2
        _ ≤ (S.card : ℝ) * ((E.card : ℝ) + (U.card : ℝ)) := hcs
        _ ≤ (2 * C * n / Real.sqrt L) * ((E.card : ℝ) + (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_right hS_upper (by positivity)
    have hdenom : 0 < 2 * C * n / Real.sqrt L := by positivity
    have h2 : (c₁ * n) ^ 2 / (2 * C * n / Real.sqrt L) ≤ (E.card : ℝ) + (U.card : ℝ) :=
      (div_le_iff₀ hdenom).2 (by linarith)
    have heq : (c₁ * n) ^ 2 / (2 * C * n / Real.sqrt L) = (c₁ ^ 2 / (2 * C)) * n * Real.sqrt L := by
      field_simp [ne_of_gt hn_pos, ne_of_gt hsqrtL_pos] <;> ring
    linarith
  have hU_le_n : (U.card : ℝ) ≤ n := Nat.cast_le.2 (Finset.card_le_card hUP)
  have hU_le_half : (U.card : ℝ) ≤ (c₁ ^ 2 / (4 * C)) * n * Real.sqrt L := by
    have h4 : 4 * C / c₁ ^ 2 ≤ Real.sqrt L :=
      le_trans (div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right _ _)) hsqrtL_ge
    have h1 : 1 ≤ (c₁ ^ 2 / (4 * C)) * Real.sqrt L := by
      have := (div_le_iff₀ (sq_pos_of_pos hc₁)).1 h4
      have h4C : 0 < 4 * C := by positivity
      rw [div_mul_eq_mul_div, one_le_div h4C]
      linarith [mul_comm (Real.sqrt L) (c₁ ^ 2)]
    calc (U.card : ℝ) ≤ n := hU_le_n
      _ = n * 1 := (mul_one n).symm
      _ ≤ n * ((c₁ ^ 2 / (4 * C)) * Real.sqrt L) := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      _ = (c₁ ^ 2 / (4 * C)) * n * Real.sqrt L := by ring
  change (c₁ ^ 2 / (4 * C)) * n * Real.sqrt L ≤ (E.card : ℝ)
  have hhalf : (c₁ ^ 2 / (2 * C)) * n * Real.sqrt L =
      (c₁ ^ 2 / (4 * C)) * n * Real.sqrt L + (c₁ ^ 2 / (4 * C)) * n * Real.sqrt L := by ring
  linarith

/-! ### Step 4(c): Abstract multi-place box packing -/

private def gridBin (r : ℝ) (N : ℕ) (hN : 0 < N) (x : ℝ) : Fin N :=
  ⟨min (N - 1) ⌊(x + r) / (2 * r) * (N : ℝ)⌋₊,
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN Nat.zero_lt_one)⟩

private theorem gridBin_dist_le {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 0 < N)
    {x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (heq : gridBin r N hN x = gridBin r N hN y) :
    |x - y| ≤ 2 * r / (N : ℝ) := by
  let u := (x + r) / (2 * r) * (N : ℝ)
  let v := (y + r) / (2 * r) * (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hu0 : 0 ≤ u := by
    have hxr0 : 0 ≤ x + r := by linarith [(abs_le.1 hx).1]
    dsimp [u]; positivity
  have huN : u ≤ (N : ℝ) := by
    have hxr : (x + r) / (2 * r) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [(abs_le.1 hx).2])
    dsimp [u]; nlinarith
  have hv0 : 0 ≤ v := by
    have hyr0 : 0 ≤ y + r := by linarith [(abs_le.1 hy).1]
    dsimp [v]; positivity
  have hvN : v ≤ (N : ℝ) := by
    have hyr : (y + r) / (2 * r) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [(abs_le.1 hy).2])
    dsimp [v]; nlinarith
  have hk_eq : min (N - 1) ⌊u⌋₊ = min (N - 1) ⌊v⌋₊ := congr_arg Fin.val heq
  have hcell : ∀ (t : ℝ), 0 ≤ t → t ≤ (N : ℝ) →
      ((min (N - 1) ⌊t⌋₊ : ℕ) : ℝ) ≤ t ∧ t ≤ ((min (N - 1) ⌊t⌋₊ : ℕ) : ℝ) + 1 := by
    intro t ht0 htN
    constructor
    · exact le_trans (Nat.cast_le.2 (min_le_right _ _)) (Nat.floor_le ht0)
    · by_cases hle : ⌊t⌋₊ ≤ N - 1
      · rw [min_eq_right hle]
        exact le_of_lt (Nat.lt_floor_add_one t)
      · have hgt : N - 1 ≤ ⌊t⌋₊ := le_of_not_ge hle
        rw [min_eq_left hgt, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
        linarith
  have hcu := hcell u hu0 huN
  have hcv := hcell v hv0 hvN
  rw [← hk_eq] at hcv
  have huv : |u - v| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hdiff : u - v = (x - y) * ((N : ℝ) / (2 * r)) := by dsimp [u, v]; ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos hN_pos (by linarith))] at huv
  rw [le_div_iff₀ hN_pos]
  have h2r : 0 < 2 * r := by linarith
  have h1 : |x - y| * (N : ℝ) / (2 * r) ≤ 1 := by rwa [← mul_div_assoc] at huv
  have h2 : |x - y| * (N : ℝ) ≤ 1 * (2 * r) := (div_le_iff₀ h2r).1 h1
  linarith

private theorem multiPlace_packing
    {ι : Type*} [Fintype ι]
    (e : ι → ℕ) (he : ∀ w, e w = 1 ∨ e w = 2)
    (m : ℕ) (hm : ∑ w, e w = m) (hm_pos : 0 < m)
    {α : Type*} [DecidableEq α] (S : Finset α)
    (y : α → ι → ℂ)
    (hreal : ∀ w, e w = 1 → ∀ a ∈ S, (y a w).im = 0)
    (r : ι → ℝ) (hr : ∀ w, 0 < r w)
    (hbound : ∀ a ∈ S, ∀ w, ‖y a w‖ ≤ r w)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ ∏ w, ‖y a w - y b w‖ ^ e w) :
    (S.card : ℝ) ≤ 2 ^ m * (1 + (4 : ℝ) ^ m * (∏ w, r w ^ e w) / δ) := by
  classical
  let P_r : ℝ := ∏ w : ι, r w ^ e w
  have hPr_pos : 0 < P_r := Finset.prod_pos fun w _ => pow_pos (hr w) _
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  let A : ℝ := 4 * (P_r / δ) ^ ((1 : ℝ) / (m : ℝ))
  have hA_pos : 0 < A := by positivity
  let N : ℕ := ⌊A⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  have hA_lt_N : A < (N : ℝ) := by
    have := Nat.lt_floor_add_one A
    simpa [N] using this
  have hN_le : (N : ℝ) ≤ A + 1 := by
    have := Nat.floor_le (le_of_lt hA_pos)
    dsimp [N]; push_cast; linarith
  have hAm : A ^ m = (4 : ℝ) ^ m * P_r / δ := by
    dsimp [A]
    rw [mul_pow]
    have hpow : ((P_r / δ) ^ ((1 : ℝ) / (m : ℝ))) ^ m = P_r / δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel (ne_of_gt hm_real), Real.rpow_one]
    rw [hpow]
    ring
  let f : α → (∀ w : ι, Fin (e w) → Fin N) :=
    fun a w i => if i.1 = 0 then gridBin (r w) N hN_pos (y a w).re
                 else gridBin (r w) N hN_pos (y a w).im
  have hinj : Set.InjOn f (↑S : Set α) := by
    intro a ha b hb hfab
    by_contra hab
    have hcomp : ∀ w : ι, ‖y a w - y b w‖ ≤ 4 * r w / (N : ℝ) := by
      intro w
      have hre_a : |(y a w).re| ≤ r w := le_trans (complex_abs_re_le_norm _) (hbound a ha w)
      have hre_b : |(y b w).re| ≤ r w := le_trans (complex_abs_re_le_norm _) (hbound b hb w)
      have him_a : |(y a w).im| ≤ r w := le_trans (complex_abs_im_le_norm _) (hbound a ha w)
      have him_b : |(y b w).im| ≤ r w := le_trans (complex_abs_im_le_norm _) (hbound b hb w)
      have he0 : 0 < e w := by rcases he w with h | h <;> omega
      have hre_eq : gridBin (r w) N hN_pos (y a w).re = gridBin (r w) N hN_pos (y b w).re := by
        have h0 := congr_fun (congr_fun hfab w) ⟨0, he0⟩
        simpa [f] using h0
      have hre_dist : |(y a w).re - (y b w).re| ≤ 2 * r w / (N : ℝ) :=
        gridBin_dist_le (hr w) hN_pos hre_a hre_b hre_eq
      have him_dist : |(y a w).im - (y b w).im| ≤ 2 * r w / (N : ℝ) := by
        rcases he w with h1 | h2
        · rw [hreal w h1 a ha, hreal w h1 b hb, sub_self, abs_zero]
          have := hr w; positivity
        · have he1 : 1 < e w := by omega
          have h1 := congr_fun (congr_fun hfab w) ⟨1, he1⟩
          have him_eq : gridBin (r w) N hN_pos (y a w).im = gridBin (r w) N hN_pos (y b w).im := by
            simpa [f] using h1
          exact gridBin_dist_le (hr w) hN_pos him_a him_b him_eq
      have hnorm := complex_norm_le_abs_re_add_abs_im (y a w - y b w)
      simp only [Complex.sub_re, Complex.sub_im] at hnorm
      have h4 : 4 * r w / (N : ℝ) = 2 * r w / (N : ℝ) + 2 * r w / (N : ℝ) := by ring
      linarith
    have hprod_le : ∏ w : ι, ‖y a w - y b w‖ ^ e w ≤ (4 / (N : ℝ)) ^ m * P_r := by
      calc ∏ w : ι, ‖y a w - y b w‖ ^ e w
          ≤ ∏ w : ι, (4 * r w / (N : ℝ)) ^ e w :=
            finset_prod_le_prod (fun w _ => pow_nonneg (norm_nonneg _) _)
              (fun w _ => pow_le_pow_of_le (norm_nonneg _) (hcomp w))
        _ = ∏ w : ι, ((4 / (N : ℝ)) ^ e w * r w ^ e w) := by
            refine Finset.prod_congr rfl fun w _ => ?_
            rw [← mul_pow]; congr 1; ring
        _ = (∏ w : ι, (4 / (N : ℝ)) ^ e w) * P_r := Finset.prod_mul_distrib
        _ = (4 / (N : ℝ)) ^ (∑ w : ι, e w) * P_r := by rw [Finset.prod_pow_eq_pow_sum]
        _ = (4 / (N : ℝ)) ^ m * P_r := by rw [hm]
    have hlt : (4 / (N : ℝ)) ^ m * P_r < δ := by
      have hpow : A ^ m < (N : ℝ) ^ m := pow_lt_pow_of_lt hA_pos hA_lt_N hm_pos
      rw [hAm] at hpow
      have hNm : 0 < (N : ℝ) ^ m := pow_pos hN_real m
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ hNm]
      have := (div_lt_iff₀ hδ).1 hpow
      linarith [mul_comm δ ((N : ℝ) ^ m)]
    have hge := hsep a ha b hb hab
    linarith
  have hcard_nat : S.card ≤ N ^ m := by
    have h1 : S.card ≤ (Finset.univ : Finset (∀ w : ι, Fin (e w) → Fin N)).card :=
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_pi] at h1
    have h2 : ∏ w : ι, Fintype.card (Fin (e w) → Fin N) = N ^ m := by
      calc ∏ w : ι, Fintype.card (Fin (e w) → Fin N)
          = ∏ w : ι, N ^ e w := by
            refine Finset.prod_congr rfl fun w _ => ?_
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        _ = N ^ ∑ w : ι, e w := Finset.prod_pow_eq_pow_sum _ _ _
        _ = N ^ m := by rw [hm]
    omega
  have hmax : (max A 1) ^ m ≤ 1 + A ^ m := by
    by_cases hA1 : A ≤ 1
    · rw [max_eq_right hA1, one_pow]
      linarith [pow_nonneg (le_of_lt hA_pos) m]
    · rw [max_eq_left (le_of_not_ge hA1)]
      linarith
  calc (S.card : ℝ) ≤ (N : ℝ) ^ m := by exact_mod_cast hcard_nat
    _ ≤ (A + 1) ^ m := pow_le_pow_of_le (le_of_lt hN_real) hN_le
    _ ≤ (2 * max A 1) ^ m :=
        pow_le_pow_of_le (by linarith) (by linarith [le_max_left A 1, le_max_right A 1])
    _ = 2 ^ m * (max A 1) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (1 + A ^ m) := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = 2 ^ m * (1 + (4 : ℝ) ^ m * P_r / δ) := by rw [hAm]

/-! ### Modular steps for Theorem 5.2 -/

private theorem step3_adm_B2
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (U : Finset ℂ) (hUK : ∀ x ∈ U, x ∈ K)
    (hU_int : ∀ x ∈ U, IsIntegral ℤ (phiCoords K ω x).1 ∧ IsIntegral ℤ (phiCoords K ω x).2)
    (C_U C_B2 C_1 B : ℝ) (hCB2_pos : 0 < C_B2) (hC1_eq : C_1 = C_B2 * C_U / 2)
    (hU_add_place : ∀ x ∈ U, ∀ y ∈ U, ∀ w : InfinitePlace (realSubfield K),
      placeNorm w (phiCoords K ω (x + y)) ≤ C_U * B)
    (hB2_bd : ∀ (w : InfinitePlace (realSubfield K))
      (u v : realSubfield K × realSubfield K),
      w (B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK) u v) ≤
        C_B2 * placeNorm w u * placeNorm w v)
    (z : ℂ) (hzK : z ∈ K)
    (v_int : 𝓞 (realSubfield K) × 𝓞 (realSubfield K))
    (hv_ne : ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≠ 0)
    (x y : ℂ) (hxU : x ∈ U) (hyU : y ∈ U) (hxy_ne : x ≠ y) (hdist : dist z x = dist z y)
    (hdir_eq : dirOf (phiCoords K ω (y - x)) =
      dirOf ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))) :
    IsIntegral ℤ (2 * B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK)
      (phiCoords K ω z) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))) ∧
    ∀ w : InfinitePlace (realSubfield K),
      w (B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK)
        (phiCoords K ω z) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))) ≤
        C_1 * B * placeNorm w ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) := by
  let F := realSubfield K
  let t₀ : F := omegaTrace K hconj ω hωK
  let ν : F := omegaNorm K hconj ω hωK
  let v : F × F := ((v_int.1 : F), (v_int.2 : F))
  have ht₀_int : IsIntegral ℤ t₀ := omegaTrace_isIntegral K hconj ω hωK hωint
  have hν_int : IsIntegral ℤ ν := omegaNorm_isIntegral K hconj ω hωK hωint
  let lam := lamOf v (phiCoords K ω (y - x))
  have hdecomp : phiCoords K ω (y - x) = (lam * v.1, lam * v.2) :=
    eq_smul_of_dirOf_eq hv_ne hdir_eq
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hphi0 : phiCoords K ω (y - x) = 0 := by
      rw [hdecomp, h0, zero_mul, zero_mul]; rfl
    have hyx0 : y - x = 0 := by
      apply phiCoords_inj K hconj ω hωK hωim (K.sub_mem (hUK y hyU) (hUK x hxU)) K.zero_mem
      have hzero : phiCoords K ω 0 = 0 := by
        have : ((0 : F) : ℂ) + ((0 : F) : ℂ) * ω = 0 := by simp
        rw [← this]; exact phiCoords_eq_of_decomp K hconj ω hωK hωim 0 0
      rw [hphi0, hzero]
    exact hxy_ne (sub_eq_zero.1 hyx0).symm
  have hB2eq : 2 * B2 t₀ ν (phiCoords K ω z) v = B2 t₀ ν (phiCoords K ω (x + y)) v := by
    have heq := equidistant_to_B2 K hconj ω hωK hωim (hUK x hxU) (hUK y hyU) hzK hdist
    rw [hdecomp, B2_smul_right, B2_smul_right] at heq
    have hmul : lam * (2 * B2 t₀ ν (phiCoords K ω z) v) =
        lam * B2 t₀ ν (phiCoords K ω (x + y)) v := by linear_combination heq
    exact mul_left_cancel₀ hlam_ne hmul
  constructor
  · change IsIntegral ℤ (2 * B2 t₀ ν (phiCoords K ω z) v)
    rw [hB2eq]
    have hxint := hU_int x hxU
    have hyint := hU_int y hyU
    have hsum_int : IsIntegral ℤ (phiCoords K ω (x + y)).1 ∧
        IsIntegral ℤ (phiCoords K ω (x + y)).2 := by
      rw [phiCoords_add K hconj ω hωK hωim (hUK x hxU) (hUK y hyU)]
      exact ⟨hxint.1.add hyint.1, hxint.2.add hyint.2⟩
    have hv1_int : IsIntegral ℤ v.1 := v_int.1.2
    have hv2_int : IsIntegral ℤ v.2 := v_int.2.2
    unfold B2
    exact (((isIntegral_natCast_ring 2).mul hsum_int.1).mul hv1_int).add
      (ht₀_int.mul ((hsum_int.1.mul hv2_int).add (hsum_int.2.mul hv1_int))) |>.add
      (((isIntegral_natCast_ring 2).mul hν_int).mul hsum_int.2 |>.mul hv2_int)
  · intro w
    change w (B2 t₀ ν (phiCoords K ω z) v) ≤ C_1 * B * placeNorm w v
    have h2w : 2 * w (B2 t₀ ν (phiCoords K ω z) v) =
        w (B2 t₀ ν (phiCoords K ω (x + y)) v) := by
      rw [← hB2eq, infPlace_mul, infPlace_two K w]
    have hbd := hB2_bd w (phiCoords K ω (x + y)) v
    have hadd := hU_add_place x hxU y hyU w
    have hpv := placeNorm_nonneg w v
    have hle : w (B2 t₀ ν (phiCoords K ω (x + y)) v) ≤ C_B2 * (C_U * B) * placeNorm w v :=
      le_trans hbd (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hadd (le_of_lt hCB2_pos)) hpv)
    have hrhs : C_B2 * (C_U * B) * placeNorm w v = 2 * (C_1 * B * placeNorm w v) := by
      rw [hC1_eq]; ring
    linarith

private theorem step3_R_upper
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (U : Finset ℂ) (hUK : ∀ x ∈ U, x ∈ K)
    (hU_int : ∀ x ∈ U, IsIntegral ℤ (phiCoords K ω x).1 ∧ IsIntegral ℤ (phiCoords K ω x).2)
    (C_U B κ₂ C_R : ℝ) (N₀ : ℕ)
    (hB_pos : 0 < B) (hκ₂_pos : 0 < κ₂) (hCR_pos : 0 < C_R) (hN₀_pos : (0 : ℝ) < (N₀ : ℝ))
    (hCR_ge : (N₀ : ℝ) * κ₂ * C_U ≤ C_R)
    (hU_diff_place : ∀ x ∈ U, ∀ y ∈ U, ∀ w : InfinitePlace (realSubfield K),
      placeNorm w (phiCoords K ω (y - x)) ≤ C_U * B)
    (v_int : 𝓞 (realSubfield K) × 𝓞 (realSubfield K))
    (q : ℕ) (r₁ r₂ : 𝓞 (realSubfield K))
    (hv_ne : ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≠ 0)
    (hq1 : 1 ≤ q) (hqN : q ≤ N₀)
    (hr : r₁ * v_int.1 + r₂ * v_int.2 = (q : 𝓞 (realSubfield K)))
    (hR_ge1 : 1 ≤ sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)))
    (hbal_low : ∀ w : InfinitePlace (realSubfield K),
      κ₂⁻¹ * sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≤
        placeNorm w ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)))
    (x y : ℂ) (hxU : x ∈ U) (hyU : y ∈ U) (hxy_ne : x ≠ y)
    (hdir_eq : dirOf (phiCoords K ω (y - x)) =
      dirOf ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))) :
    sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≤ C_R * B := by
  let F := realSubfield K
  let m : ℕ := Module.finrank ℚ F
  have hm_pos : 0 < m := Module.finrank_pos
  let v : F × F := ((v_int.1 : F), (v_int.2 : F))
  let R : ℝ := sizeR F v
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let lam := lamOf v (phiCoords K ω (y - x))
  have hdecomp : phiCoords K ω (y - x) = (lam * v.1, lam * v.2) :=
    eq_smul_of_dirOf_eq hv_ne hdir_eq
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hphi0 : phiCoords K ω (y - x) = 0 := by rw [hdecomp, h0, zero_mul, zero_mul]; rfl
    have hyx0 : y - x = 0 := by
      apply phiCoords_inj K hconj ω hωK hωim (K.sub_mem (hUK y hyU) (hUK x hxU)) K.zero_mem
      have hzero : phiCoords K ω 0 = 0 := by
        have : ((0 : F) : ℂ) + ((0 : F) : ℂ) * ω = 0 := by simp
        rw [← this]; exact phiCoords_eq_of_decomp K hconj ω hωK hωim 0 0
      rw [hphi0, hzero]
    exact hxy_ne (sub_eq_zero.1 hyx0).symm
  have hqlam_int : IsIntegral ℤ ((q : F) * lam) := by
    have hdiff_int : IsIntegral ℤ (phiCoords K ω (y - x)).1 ∧
        IsIntegral ℤ (phiCoords K ω (y - x)).2 := by
      rw [phiCoords_sub K hconj ω hωK hωim (hUK y hyU) (hUK x hxU)]
      exact ⟨(hU_int y hyU).1.sub (hU_int x hxU).1, (hU_int y hyU).2.sub (hU_int x hxU).2⟩
    have h1 : IsIntegral ℤ (lam * v.1) := by
      have hfst : (phiCoords K ω (y - x)).1 = lam * v.1 := congr_arg Prod.fst hdecomp
      rw [← hfst]; exact hdiff_int.1
    have h2 : IsIntegral ℤ (lam * v.2) := by
      have hsnd : (phiCoords K ω (y - x)).2 = lam * v.2 := congr_arg Prod.snd hdecomp
      rw [← hsnd]; exact hdiff_int.2
    have hq_eq : (q : F) = (r₁ : F) * v.1 + (r₂ : F) * v.2 := by
      have h' := congr_arg (algebraMap (𝓞 F) F) hr
      simp only [map_add, map_mul, map_natCast] at h'
      exact h'.symm
    have heq : (q : F) * lam = (r₁ : F) * (lam * v.1) + (r₂ : F) * (lam * v.2) := by
      rw [hq_eq]; ring
    rw [heq]
    exact (r₁.2.mul h1).add (r₂.2.mul h2)
  have hqlam_ne : (⟨(q : F) * lam, hqlam_int⟩ : 𝓞 F) ≠ 0 := by
    intro h0
    have : (q : F) * lam = 0 := congr_arg Subtype.val h0
    have hq_ne : (q : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact hlam_ne ((mul_eq_zero.1 this).resolve_left hq_ne)
  have hqlam_w : ∀ w : InfinitePlace F, w ((q : F) * lam) ≤ C_R * B / R := by
    intro w
    have hbal_w : κ₂⁻¹ * R ≤ placeNorm w v := hbal_low w
    have hlam_w : w lam * placeNorm w v ≤ C_U * B := by
      rw [← h10_placeNorm_smul, ← hdecomp]
      exact hU_diff_place x hxU y hyU w
    have hwq : w (q : F) ≤ (N₀ : ℝ) := by
      rw [nf_infPlace_apply]
      have : w.embedding (q : F) = (q : ℂ) := map_natCast w.embedding q
      rw [this, complex_norm_natCast]
      exact_mod_cast hqN
    have hlam_le : w lam ≤ κ₂ * C_U * B / R := by
      have h1 : w lam * (κ₂⁻¹ * R) ≤ C_U * B :=
        le_trans (mul_le_mul_of_nonneg_left hbal_w (infPlace_nonneg w _)) hlam_w
      rw [le_div_iff₀ hR_pos]
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ₂_pos)
      calc w lam * R = κ₂ * (w lam * (κ₂⁻¹ * R)) := by
            field_simp [ne_of_gt hκ₂_pos] <;> ring
        _ ≤ κ₂ * (C_U * B) := this
        _ = κ₂ * C_U * B := by ring
    calc w ((q : F) * lam) = w (q : F) * w lam := infPlace_mul w _ _
      _ ≤ (N₀ : ℝ) * (κ₂ * C_U * B / R) :=
          mul_le_mul hwq hlam_le (infPlace_nonneg w _) (le_of_lt hN₀_pos)
      _ = ((N₀ : ℝ) * κ₂ * C_U) * B / R := by ring
      _ ≤ C_R * B / R :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCR_ge (le_of_lt hB_pos))
            (le_of_lt hR_pos)
  have hnorm_ge1 : (1 : ℝ) ≤ (C_R * B / R) ^ m := by
    calc (1 : ℝ) ≤ |(Algebra.norm ℚ ((q : F) * lam) : ℝ)| :=
          nf_one_le_abs_norm K ⟨(q : F) * lam, hqlam_int⟩ hqlam_ne
      _ = ∏ w : InfinitePlace F, w ((q : F) * lam) ^ w.mult := (nf_prod_eq_abs_norm K _).symm
      _ ≤ ∏ w : InfinitePlace F, (C_R * B / R) ^ w.mult :=
          finset_prod_le_prod (fun w _ => pow_nonneg (infPlace_nonneg w _) _)
            (fun w _ => pow_le_pow_of_le (infPlace_nonneg w _) (hqlam_w w))
      _ = (C_R * B / R) ^ ∑ w : InfinitePlace F, w.mult := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (C_R * B / R) ^ m := by rw [nf_infPlace_sum_mult]
  by_contra hgt
  have hlt1 : C_R * B / R < 1 := (div_lt_one hR_pos).2 (lt_of_not_ge hgt)
  have hpow_lt : (C_R * B / R) ^ m < 1 ^ m :=
    pow_lt_pow_of_lt (div_pos (mul_pos hCR_pos hB_pos) hR_pos) hlt1 hm_pos
  rw [one_pow] at hpow_lt
  linarith

private theorem step3_lam_card
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (U : Finset ℂ) (hUK : ∀ x ∈ U, x ∈ K)
    (hU_int : ∀ x ∈ U, IsIntegral ℤ (phiCoords K ω x).1 ∧ IsIntegral ℤ (phiCoords K ω x).2)
    (C_U B c_F κ₂ C_R : ℝ) (N₀ : ℕ)
    (hB_pos : 0 < B) (hκ₂_pos : 0 < κ₂) (hN₀_pos : (0 : ℝ) < (N₀ : ℝ))
    (hCR_ge : (N₀ : ℝ) * κ₂ * C_U ≤ C_R)
    (hU_diff_place : ∀ x ∈ U, ∀ y ∈ U, ∀ w : InfinitePlace (realSubfield K),
      placeNorm w (phiCoords K ω (y - x)) ≤ C_U * B)
    (hcount_int : ∀ (S : ℝ), 1 ≤ S → ∀ (T : Finset (realSubfield K)),
      (∀ x ∈ T, IsIntegral ℤ x ∧ ∀ w : InfinitePlace (realSubfield K), w x ≤ S) →
      (T.card : ℝ) ≤ c_F * S ^ Module.finrank ℚ (realSubfield K))
    (v_int : 𝓞 (realSubfield K) × 𝓞 (realSubfield K))
    (q : ℕ) (r₁ r₂ : 𝓞 (realSubfield K))
    (hv_ne : ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≠ 0)
    (hq1 : 1 ≤ q) (hqN : q ≤ N₀)
    (hr : r₁ * v_int.1 + r₂ * v_int.2 = (q : 𝓞 (realSubfield K)))
    (hR_ge1 : 1 ≤ sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)))
    (hR_le : sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≤ C_R * B)
    (hbal_low : ∀ w : InfinitePlace (realSubfield K),
      κ₂⁻¹ * sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≤
        placeNorm w ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)))
    (E_d : Finset (ℂ × ℂ))
    (hEd_sub : ∀ xy ∈ E_d, xy.1 ∈ U ∧ xy.2 ∈ U ∧
      dirOf (phiCoords K ω (xy.2 - xy.1)) =
        dirOf ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))) :
    let v : realSubfield K × realSubfield K := ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))
    ((E_d.image (fun xy => lamOf v (phiCoords K ω (xy.2 - xy.1)))).card : ℝ) ≤
      c_F * (C_R * B / sizeR (realSubfield K) v) ^ Module.finrank ℚ (realSubfield K) := by
  classical
  let F := realSubfield K
  let v : F × F := ((v_int.1 : F), (v_int.2 : F))
  let R : ℝ := sizeR F v
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hq_ne : (q : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq_eq : (q : F) = (r₁ : F) * v.1 + (r₂ : F) * v.2 := by
    have h' := congr_arg (algebraMap (𝓞 F) F) hr
    simp only [map_add, map_mul, map_natCast] at h'
    exact h'.symm
  let lamFn : ℂ × ℂ → F := fun xy => lamOf v (phiCoords K ω (xy.2 - xy.1))
  let T := (E_d.image lamFn).image (fun lam => (q : F) * lam)
  have hT_card : T.card = (E_d.image lamFn).card :=
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hq_ne h)
  change ((E_d.image lamFn).card : ℝ) ≤ c_F * (C_R * B / R) ^ Module.finrank ℚ F
  rw [← hT_card]
  apply hcount_int (C_R * B / R) ((one_le_div hR_pos).2 hR_le) T
  intro s hs
  rcases Finset.mem_image.1 hs with ⟨lam, hlam_mem, rfl⟩
  rcases Finset.mem_image.1 hlam_mem with ⟨⟨x, y⟩, hxy_Ed, rfl⟩
  rcases hEd_sub (x, y) hxy_Ed with ⟨hxU, hyU, hxy_dir⟩
  have hdecomp : phiCoords K ω (y - x) = (lamFn (x, y) * v.1, lamFn (x, y) * v.2) :=
    eq_smul_of_dirOf_eq hv_ne hxy_dir
  constructor
  · have hdiff_int : IsIntegral ℤ (phiCoords K ω (y - x)).1 ∧
        IsIntegral ℤ (phiCoords K ω (y - x)).2 := by
      rw [phiCoords_sub K hconj ω hωK hωim (hUK y hyU) (hUK x hxU)]
      exact ⟨(hU_int y hyU).1.sub (hU_int x hxU).1, (hU_int y hyU).2.sub (hU_int x hxU).2⟩
    have h1 : IsIntegral ℤ (lamFn (x, y) * v.1) := by
      have hfst : (phiCoords K ω (y - x)).1 = lamFn (x, y) * v.1 := congr_arg Prod.fst hdecomp
      rw [← hfst]; exact hdiff_int.1
    have h2 : IsIntegral ℤ (lamFn (x, y) * v.2) := by
      have hsnd : (phiCoords K ω (y - x)).2 = lamFn (x, y) * v.2 := congr_arg Prod.snd hdecomp
      rw [← hsnd]; exact hdiff_int.2
    have heq : (q : F) * lamFn (x, y) = (r₁ : F) * (lamFn (x, y) * v.1) +
        (r₂ : F) * (lamFn (x, y) * v.2) := by rw [hq_eq]; ring
    rw [heq]
    exact (r₁.2.mul h1).add (r₂.2.mul h2)
  · intro w
    have hbal_w : κ₂⁻¹ * R ≤ placeNorm w v := hbal_low w
    have hlam_w : w (lamFn (x, y)) * placeNorm w v ≤ C_U * B := by
      rw [← h10_placeNorm_smul, ← hdecomp]
      exact hU_diff_place x hxU y hyU w
    have hwq : w (q : F) ≤ (N₀ : ℝ) := by
      rw [nf_infPlace_apply]
      have : w.embedding (q : F) = (q : ℂ) := map_natCast w.embedding q
      rw [this, complex_norm_natCast]
      exact_mod_cast hqN
    have hlam_le : w (lamFn (x, y)) ≤ κ₂ * C_U * B / R := by
      have h1 : w (lamFn (x, y)) * (κ₂⁻¹ * R) ≤ C_U * B :=
        le_trans (mul_le_mul_of_nonneg_left hbal_w (infPlace_nonneg w _)) hlam_w
      rw [le_div_iff₀ hR_pos]
      calc w (lamFn (x, y)) * R = κ₂ * (w (lamFn (x, y)) * (κ₂⁻¹ * R)) := by
            field_simp [ne_of_gt hκ₂_pos] <;> ring
        _ ≤ κ₂ * (C_U * B) := mul_le_mul_of_nonneg_left h1 (le_of_lt hκ₂_pos)
        _ = κ₂ * C_U * B := by ring
    calc w ((q : F) * lamFn (x, y)) = w (q : F) * w (lamFn (x, y)) := infPlace_mul w _ _
      _ ≤ (N₀ : ℝ) * (κ₂ * C_U * B / R) :=
          mul_le_mul hwq hlam_le (infPlace_nonneg w _) (le_of_lt hN₀_pos)
      _ = ((N₀ : ℝ) * κ₂ * C_U) * B / R := by ring
      _ ≤ C_R * B / R :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCR_ge (le_of_lt hB_pos))
            (le_of_lt hR_pos)

private theorem step3_fiber_card
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (U : Finset ℂ) (hUK : ∀ x ∈ U, x ∈ K)
    (hU_int : ∀ x ∈ U, IsIntegral ℤ (phiCoords K ω x).1 ∧ IsIntegral ℤ (phiCoords K ω x).2)
    (C_U C_G C_DG C_μ B c_F κ₂ : ℝ) (N₀ : ℕ)
    (hCG : 1 ≤ C_G) (hCDG_ge1 : 1 ≤ C_DG) (hCμ_pos : 0 < C_μ)
    (hB_pos : 0 < B) (hcF : 0 < c_F) (hκ₂_pos : 0 < κ₂) (hN₀_pos : (0 : ℝ) < (N₀ : ℝ))
    (hCμ_ge : C_DG * (N₀ : ℝ) * C_U * C_G * κ₂ ≤ C_μ)
    (hU_diff_place : ∀ x ∈ U, ∀ y ∈ U, ∀ w : InfinitePlace (realSubfield K),
      placeNorm w (phiCoords K ω (y - x)) ≤ C_U * B)
    (hG2_low : ∀ (w : InfinitePlace (realSubfield K)) (v : realSubfield K × realSubfield K),
      placeNorm w v ≤ C_G * placeNorm w (G2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK) v))
    (hwDG_le : ∀ w : InfinitePlace (realSubfield K), w (omegaDisc K hconj ω hωK) ≤ C_DG)
    (hcount_int : ∀ (S : ℝ), 1 ≤ S → ∀ (T : Finset (realSubfield K)),
      (∀ x ∈ T, IsIntegral ℤ x ∧ ∀ w : InfinitePlace (realSubfield K), w x ≤ S) →
      (T.card : ℝ) ≤ c_F * S ^ Module.finrank ℚ (realSubfield K))
    (z : ℂ) (hzK : z ∈ K)
    (v_int : 𝓞 (realSubfield K) × 𝓞 (realSubfield K))
    (q : ℕ) (r₁ r₂ : 𝓞 (realSubfield K))
    (hv_ne : ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≠ 0)
    (hq1 : 1 ≤ q) (hqN : q ≤ N₀)
    (hr : r₁ * v_int.1 + r₂ * v_int.2 = (q : 𝓞 (realSubfield K)))
    (hR_ge1 : 1 ≤ sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)))
    (hR_le : sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≤ C_μ * B)
    (hbal_low : ∀ w : InfinitePlace (realSubfield K),
      κ₂⁻¹ * sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ≤
        placeNorm w ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)))
    (F_lam : Finset (ℂ × ℂ)) (lam : realSubfield K)
    (hF_sub : ∀ xy ∈ F_lam, xy.1 ∈ U ∧ xy.2 ∈ U ∧ xy.1 ≠ xy.2 ∧ dist z xy.1 = dist z xy.2 ∧
      dirOf (phiCoords K ω (xy.2 - xy.1)) =
        dirOf ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K)) ∧
      lamOf ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))
        (phiCoords K ω (xy.2 - xy.1)) = lam) :
    (F_lam.card : ℝ) ≤ c_F * (C_μ * B /
      sizeR (realSubfield K) ((v_int.1 : realSubfield K), (v_int.2 : realSubfield K))) ^
        Module.finrank ℚ (realSubfield K) := by
  classical
  let F := realSubfield K
  let t₀ : F := omegaTrace K hconj ω hωK
  let ν : F := omegaNorm K hconj ω hωK
  let D_G : F := omegaDisc K hconj ω hωK
  let v : F × F := ((v_int.1 : F), (v_int.2 : F))
  let R : ℝ := sizeR F v
  have ht₀_int : IsIntegral ℤ t₀ := omegaTrace_isIntegral K hconj ω hωK hωint
  have hν_int : IsIntegral ℤ ν := omegaNorm_isIntegral K hconj ω hωK hωint
  have hDG_ne : D_G ≠ 0 := omegaDisc_ne_zero K hconj ω hωK hωim
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hq_ne : (q : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq_eq : (q : F) = (r₁ : F) * v.1 + (r₂ : F) * v.2 := by
    have h' := congr_arg (algebraMap (𝓞 F) F) hr
    simp only [map_add, map_mul, map_natCast] at h'
    exact h'.symm
  let gv : F × F := G2 t₀ ν v
  let u : F × F := (-gv.2, gv.1)
  have hgv_ne : gv ≠ 0 := by
    intro hgv0
    apply hv_ne
    have hadj : (D_G * v.1, D_G * v.2) = (0 : F × F) := by
      calc (D_G * v.1, D_G * v.2) = G2_adj t₀ ν (G2 t₀ ν v) := (G2_adj_G2 t₀ ν v).symm
        _ = G2_adj t₀ ν gv := rfl
        _ = G2_adj t₀ ν 0 := by rw [hgv0]
        _ = 0 := by simp [G2_adj]
    exact Prod.ext
      ((mul_eq_zero.1 (show D_G * v.1 = 0 from congr_arg Prod.fst hadj)).resolve_left hDG_ne)
      ((mul_eq_zero.1 (show D_G * v.2 = 0 from congr_arg Prod.snd hadj)).resolve_left hDG_ne)
  have hu_place : ∀ w : InfinitePlace F, placeNorm w v ≤ C_G * placeNorm w u := by
    intro w
    have hpu : placeNorm w u = placeNorm w gv := by
      unfold placeNorm u
      rw [infPlace_neg, max_comm]
    rw [hpu]
    exact hG2_low w v
  change (F_lam.card : ℝ) ≤ c_F * (C_μ * B / R) ^ Module.finrank ℚ F
  by_cases hne : F_lam.Nonempty
  · rcases hne with ⟨⟨x₀, y₀⟩, hxy₀⟩
    rcases hF_sub (x₀, y₀) hxy₀ with ⟨hx₀U, hy₀U, hxy₀_ne, hdist₀, hdir₀, hlam₀⟩
    have hdecomp₀ : phiCoords K ω (y₀ - x₀) = (lam * v.1, lam * v.2) := by
      have hd := eq_smul_of_dirOf_eq hv_ne hdir₀
      change phiCoords K ω (y₀ - x₀) =
        (lamOf v (phiCoords K ω (y₀ - x₀)) * v.1, lamOf v (phiCoords K ω (y₀ - x₀)) * v.2) at hd
      have hl : lamOf v (phiCoords K ω (y₀ - x₀)) = lam := hlam₀
      rwa [hl] at hd
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hphi0 : phiCoords K ω (y₀ - x₀) = 0 := by rw [hdecomp₀, h0, zero_mul, zero_mul]; rfl
      have hyx0 : y₀ - x₀ = 0 := by
        apply phiCoords_inj K hconj ω hωK hωim (K.sub_mem (hUK y₀ hy₀U) (hUK x₀ hx₀U)) K.zero_mem
        have hzero : phiCoords K ω 0 = 0 := by
          have : ((0 : F) : ℂ) + ((0 : F) : ℂ) * ω = 0 := by simp
          rw [← this]; exact phiCoords_eq_of_decomp K hconj ω hωK hωim 0 0
        rw [hphi0, hzero]
      exact hxy₀_ne (sub_eq_zero.1 hyx0).symm
    have hB2_0 : 2 * B2 t₀ ν (phiCoords K ω x₀) v + lam * B2 t₀ ν v v =
        2 * B2 t₀ ν (phiCoords K ω z) v := by
      have heq := equidistant_to_B2 K hconj ω hωK hωim (hUK x₀ hx₀U) (hUK y₀ hy₀U) hzK hdist₀
      have hxy_eq : phiCoords K ω (x₀ + y₀) =
          phiCoords K ω x₀ + (phiCoords K ω x₀ + (lam * v.1, lam * v.2)) := by
        rw [phiCoords_add K hconj ω hωK hωim (hUK x₀ hx₀U) (hUK y₀ hy₀U), ← hdecomp₀,
            phiCoords_sub K hconj ω hωK hωim (hUK y₀ hy₀U) (hUK x₀ hx₀U)]
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [hdecomp₀, B2_smul_right, B2_smul_right] at heq
      have hcancel : 2 * B2 t₀ ν (phiCoords K ω z) v = B2 t₀ ν (phiCoords K ω (x₀ + y₀)) v :=
        mul_left_cancel₀ hlam_ne (by linear_combination heq)
      rw [hcancel, hxy_eq, B2_add_left, B2_add_left, B2_smul_left]
      ring
    let μFn : ℂ × ℂ → F := fun xy => lamOf u (phiCoords K ω (xy.1 - x₀))
    have hμ_spec : ∀ xy ∈ F_lam,
        phiCoords K ω (xy.1 - x₀) = (μFn xy * u.1, μFn xy * u.2) := by
      intro ⟨x, y⟩ hxy
      rcases hF_sub (x, y) hxy with ⟨hxU, hyU, _, hdist, hdir_xy, hlam_xy⟩
      have hdecomp : phiCoords K ω (y - x) = (lam * v.1, lam * v.2) := by
        have hd := eq_smul_of_dirOf_eq hv_ne hdir_xy
        change phiCoords K ω (y - x) =
          (lamOf v (phiCoords K ω (y - x)) * v.1, lamOf v (phiCoords K ω (y - x)) * v.2) at hd
        have hl : lamOf v (phiCoords K ω (y - x)) = lam := hlam_xy
        rwa [hl] at hd
      have hB2_xy : 2 * B2 t₀ ν (phiCoords K ω x) v + lam * B2 t₀ ν v v =
          2 * B2 t₀ ν (phiCoords K ω z) v := by
        have heq := equidistant_to_B2 K hconj ω hωK hωim (hUK x hxU) (hUK y hyU) hzK hdist
        have hxy_eq : phiCoords K ω (x + y) =
            phiCoords K ω x + (phiCoords K ω x + (lam * v.1, lam * v.2)) := by
          rw [phiCoords_add K hconj ω hωK hωim (hUK x hxU) (hUK y hyU), ← hdecomp,
              phiCoords_sub K hconj ω hωK hωim (hUK y hyU) (hUK x hxU)]
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring
        rw [hdecomp, B2_smul_right, B2_smul_right] at heq
        have hcancel : 2 * B2 t₀ ν (phiCoords K ω z) v = B2 t₀ ν (phiCoords K ω (x + y)) v :=
          mul_left_cancel₀ hlam_ne (by linear_combination heq)
        rw [hcancel, hxy_eq, B2_add_left, B2_add_left, B2_smul_left]
        ring
      have horth : (phiCoords K ω (x - x₀)).1 * gv.1 + (phiCoords K ω (x - x₀)).2 * gv.2 = 0 := by
        have h0 : B2 t₀ ν (phiCoords K ω (x - x₀)) v = 0 := by
          rw [phiCoords_sub K hconj ω hωK hωim (hUK x hxU) (hUK x₀ hx₀U), B2_sub_left]
          have : (2 : F) * (B2 t₀ ν (phiCoords K ω x) v - B2 t₀ ν (phiCoords K ω x₀) v) = 0 := by
            linear_combination hB2_xy - hB2_0
          exact (mul_eq_zero.1 this).resolve_left two_ne_zero
        rwa [B2_eq_dot_G2_right] at h0
      exact ortho_eq_lamOf hgv_ne horth
    have hμ_inj : Set.InjOn μFn (↑F_lam : Set (ℂ × ℂ)) := by
      intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      have hs1 : phiCoords K ω (x₁ - x₀) = (μFn (x₁, y₁) * u.1, μFn (x₁, y₁) * u.2) :=
        hμ_spec (x₁, y₁) h1
      have hs2 : phiCoords K ω (x₂ - x₀) = (μFn (x₂, y₂) * u.1, μFn (x₂, y₂) * u.2) :=
        hμ_spec (x₂, y₂) h2
      rcases hF_sub (x₁, y₁) h1 with ⟨hx₁U, hy₁U, _, _, hdir₁, hlam₁⟩
      rcases hF_sub (x₂, y₂) h2 with ⟨hx₂U, hy₂U, _, _, hdir₂, hlam₂⟩
      have hx_phi : phiCoords K ω (x₁ - x₀) = phiCoords K ω (x₂ - x₀) := by rw [hs1, hs2, heq]
      have hx_eq : x₁ = x₂ := by
        have := phiCoords_inj K hconj ω hωK hωim
          (K.sub_mem (hUK x₁ hx₁U) (hUK x₀ hx₀U))
          (K.sub_mem (hUK x₂ hx₂U) (hUK x₀ hx₀U)) hx_phi
        linear_combination this
      have hd1 : phiCoords K ω (y₁ - x₁) = (lam * v.1, lam * v.2) := by
        have hd := eq_smul_of_dirOf_eq hv_ne hdir₁
        change phiCoords K ω (y₁ - x₁) =
          (lamOf v (phiCoords K ω (y₁ - x₁)) * v.1, lamOf v (phiCoords K ω (y₁ - x₁)) * v.2) at hd
        have hl : lamOf v (phiCoords K ω (y₁ - x₁)) = lam := hlam₁
        rwa [hl] at hd
      have hd2 : phiCoords K ω (y₂ - x₂) = (lam * v.1, lam * v.2) := by
        have hd := eq_smul_of_dirOf_eq hv_ne hdir₂
        change phiCoords K ω (y₂ - x₂) =
          (lamOf v (phiCoords K ω (y₂ - x₂)) * v.1, lamOf v (phiCoords K ω (y₂ - x₂)) * v.2) at hd
        have hl : lamOf v (phiCoords K ω (y₂ - x₂)) = lam := hlam₂
        rwa [hl] at hd
      have hyx_eq : y₁ - x₁ = y₂ - x₂ :=
        phiCoords_inj K hconj ω hωK hωim
          (K.sub_mem (hUK y₁ hy₁U) (hUK x₁ hx₁U))
          (K.sub_mem (hUK y₂ hy₂U) (hUK x₂ hx₂U)) (hd1.trans hd2.symm)
      exact Prod.ext hx_eq (by linear_combination hyx_eq + hx_eq)
    have hc_scale_ne : D_G * (q : F) ≠ 0 := mul_ne_zero hDG_ne hq_ne
    let T := (F_lam.image μFn).image (fun μ => (D_G * (q : F)) * μ)
    have hF_card : F_lam.card = T.card := by
      have h1 : F_lam.card = (F_lam.image μFn).card :=
        (Finset.card_image_of_injOn hμ_inj).symm
      have h2 : T.card = (F_lam.image μFn).card :=
        Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hc_scale_ne h)
      omega
    rw [hF_card]
    apply hcount_int (C_μ * B / R) ((one_le_div hR_pos).2 hR_le) T
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨μ, hμ_mem, rfl⟩
    rcases Finset.mem_image.1 hμ_mem with ⟨⟨x, y⟩, hxy_F, rfl⟩
    have hspec : phiCoords K ω (x - x₀) = (μFn (x, y) * u.1, μFn (x, y) * u.2) :=
      hμ_spec (x, y) hxy_F
    have hxU : x ∈ U := (hF_sub (x, y) hxy_F).1
    constructor
    · have hdiff_int : IsIntegral ℤ (phiCoords K ω (x - x₀)).1 ∧
          IsIntegral ℤ (phiCoords K ω (x - x₀)).2 := by
        rw [phiCoords_sub K hconj ω hωK hωim (hUK x hxU) (hUK x₀ hx₀U)]
        exact ⟨(hU_int x hxU).1.sub (hU_int x₀ hx₀U).1, (hU_int x hxU).2.sub (hU_int x₀ hx₀U).2⟩
      have hu1_int : IsIntegral ℤ (μFn (x, y) * u.1) := by
        have hfst : (phiCoords K ω (x - x₀)).1 = μFn (x, y) * u.1 := congr_arg Prod.fst hspec
        rw [← hfst]; exact hdiff_int.1
      have hu2_int : IsIntegral ℤ (μFn (x, y) * u.2) := by
        have hsnd : (phiCoords K ω (x - x₀)).2 = μFn (x, y) * u.2 := congr_arg Prod.snd hspec
        rw [← hsnd]; exact hdiff_int.2
      have hDv1 : D_G * v.1 = 2 * ν * u.2 + t₀ * u.1 := by
        dsimp only [D_G, omegaDisc, t₀, ν, u, gv, G2]; ring
      have hDv2 : D_G * v.2 = -t₀ * u.2 - 2 * u.1 := by
        dsimp only [D_G, omegaDisc, t₀, ν, u, gv, G2]; ring
      have heq : D_G * (q : F) * μFn (x, y) =
          (r₁ : F) * (2 * ν * (μFn (x, y) * u.2) + t₀ * (μFn (x, y) * u.1)) +
          (r₂ : F) * (-t₀ * (μFn (x, y) * u.2) - 2 * (μFn (x, y) * u.1)) := by
        calc D_G * (q : F) * μFn (x, y)
            = ((r₁ : F) * (D_G * v.1) + (r₂ : F) * (D_G * v.2)) * μFn (x, y) := by
              rw [hq_eq]; ring
          _ = _ := by rw [hDv1, hDv2]; ring
      rw [heq]
      exact (r₁.2.mul ((((isIntegral_natCast_ring 2).mul hν_int).mul hu2_int).add
        (ht₀_int.mul hu1_int))).add
        (r₂.2.mul (((ht₀_int.neg).mul hu2_int).sub
        ((isIntegral_natCast_ring 2).mul hu1_int)))
    · intro w
      have hbal_w : κ₂⁻¹ * R ≤ placeNorm w v := hbal_low w
      have hμu : w (μFn (x, y)) * placeNorm w u ≤ C_U * B := by
        rw [← h10_placeNorm_smul, ← hspec]
        exact hU_diff_place x₀ hx₀U x hxU w
      have hCG_pos : 0 < C_G := lt_of_lt_of_le zero_lt_one hCG
      have hlow : (C_G * κ₂)⁻¹ * R ≤ placeNorm w u := by
        have h1 := hu_place w
        calc (C_G * κ₂)⁻¹ * R = C_G⁻¹ * (κ₂⁻¹ * R) := by rw [mul_inv]; ring
          _ ≤ C_G⁻¹ * placeNorm w v :=
              mul_le_mul_of_nonneg_left hbal_w (inv_nonneg.2 (le_of_lt hCG_pos))
          _ ≤ placeNorm w u := by rw [inv_mul_le_iff₀ hCG_pos]; exact h1
      have hμ_le : w (μFn (x, y)) ≤ C_U * C_G * κ₂ * B / R := by
        have h1 : w (μFn (x, y)) * ((C_G * κ₂)⁻¹ * R) ≤ C_U * B :=
          le_trans (mul_le_mul_of_nonneg_left hlow (infPlace_nonneg w _)) hμu
        rw [le_div_iff₀ hR_pos]
        have hCGκ : 0 < C_G * κ₂ := mul_pos hCG_pos hκ₂_pos
        calc w (μFn (x, y)) * R
            = (C_G * κ₂) * (w (μFn (x, y)) * ((C_G * κ₂)⁻¹ * R)) := by
              field_simp [ne_of_gt hCGκ] <;> ring
          _ ≤ (C_G * κ₂) * (C_U * B) := mul_le_mul_of_nonneg_left h1 (le_of_lt hCGκ)
          _ = C_U * C_G * κ₂ * B := by ring
      have hwq : w (q : F) ≤ (N₀ : ℝ) := by
        rw [nf_infPlace_apply]
        have : w.embedding (q : F) = (q : ℂ) := map_natCast w.embedding q
        rw [this, complex_norm_natCast]
        exact_mod_cast hqN
      have hCDG_nn : 0 ≤ C_DG := le_trans zero_le_one hCDG_ge1
      calc w (D_G * (q : F) * μFn (x, y))
          = w D_G * w (q : F) * w (μFn (x, y)) := by rw [infPlace_mul, infPlace_mul]
        _ ≤ C_DG * (N₀ : ℝ) * (C_U * C_G * κ₂ * B / R) := by
            have h1 : w D_G * w (q : F) ≤ C_DG * (N₀ : ℝ) :=
              mul_le_mul (hwDG_le w) hwq (infPlace_nonneg w _) hCDG_nn
            exact mul_le_mul h1 hμ_le (infPlace_nonneg w _)
              (mul_nonneg hCDG_nn (le_of_lt hN₀_pos))
        _ = (C_DG * (N₀ : ℝ) * C_U * C_G * κ₂) * B / R := by ring
        _ ≤ C_μ * B / R :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCμ_ge (le_of_lt hB_pos)) (le_of_lt hR_pos)
  · have h0 : F_lam = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    simp only [h0, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_of_lt hcF)
      (pow_nonneg (div_nonneg (mul_nonneg (le_of_lt hCμ_pos) (le_of_lt hB_pos))
        (le_of_lt hR_pos)) _)

private theorem step4a_det_lower
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (z : ℂ)
    (v₁ v₂ : 𝓞 (realSubfield K) × 𝓞 (realSubfield K))
    (hv₁_ne : ((v₁.1 : realSubfield K), (v₁.2 : realSubfield K)) ≠ 0)
    (hv₂_ne : ((v₂.1 : realSubfield K), (v₂.2 : realSubfield K)) ≠ 0)
    (hne : dirOf ((v₁.1 : realSubfield K), (v₁.2 : realSubfield K)) ≠
           dirOf ((v₂.1 : realSubfield K), (v₂.2 : realSubfield K)))
    (ha₁ : IsIntegral ℤ (2 * B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK)
      (phiCoords K ω z) ((v₁.1 : realSubfield K), (v₁.2 : realSubfield K))))
    (ha₂ : IsIntegral ℤ (2 * B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK)
      (phiCoords K ω z) ((v₂.1 : realSubfield K), (v₂.2 : realSubfield K)))) :
    (denomQ K ω z : ℝ) ≤
      |(Algebra.norm ℚ ((2 : realSubfield K) * omegaDisc K hconj ω hωK) : ℝ)| *
        ∏ w : InfinitePlace (realSubfield K),
          w (det2 ((v₁.1 : realSubfield K), (v₁.2 : realSubfield K))
                  ((v₂.1 : realSubfield K), (v₂.2 : realSubfield K))) ^ w.mult := by
  let F := realSubfield K
  let t₀ : F := omegaTrace K hconj ω hωK
  let ν : F := omegaNorm K hconj ω hωK
  let D_G : F := omegaDisc K hconj ω hωK
  let u₁ : F × F := ((v₁.1 : F), (v₁.2 : F))
  let u₂ : F × F := ((v₂.1 : F), (v₂.2 : F))
  have ht₀_int : IsIntegral ℤ t₀ := omegaTrace_isIntegral K hconj ω hωK hωint
  have hν_int : IsIntegral ℤ ν := omegaNorm_isIntegral K hconj ω hωK hωint
  have hDG_int : IsIntegral ℤ D_G := omegaDisc_isIntegral K hconj ω hωK hωint
  have hDG_ne : D_G ≠ 0 := omegaDisc_ne_zero K hconj ω hωK hωim
  have h2DG_ne : (2 : F) * D_G ≠ 0 := mul_ne_zero two_ne_zero hDG_ne
  have h2DG_int : IsIntegral ℤ ((2 : F) * D_G) := (isIntegral_natCast_ring 2).mul hDG_int
  let a₁ := 2 * B2 t₀ ν (phiCoords K ω z) u₁
  let a₂ := 2 * B2 t₀ ν (phiCoords K ω z) u₂
  have hdet_ne : det2 u₁ u₂ ≠ 0 := det2_ne_zero_of_dirOf_ne hv₁_ne hv₂_ne hne
  have hdet_int : IsIntegral ℤ (det2 u₁ u₂) :=
    (v₁.1.2.mul v₂.2.2).sub (v₁.2.2.mul v₂.1.2)
  have hx_int : IsIntegral ℤ ((2 : F) * D_G * det2 u₁ u₂) := h2DG_int.mul hdet_int
  let x_elt : 𝓞 F := ⟨(2 : F) * D_G * det2 u₁ u₂, hx_int⟩
  have hx_ne : x_elt ≠ 0 := by
    intro h0
    exact mul_ne_zero h2DG_ne hdet_ne (congr_arg Subtype.val h0)
  have hx_mem : x_elt ∈ denomIdealOf K ω z := by
    let wz := G2 t₀ ν (phiCoords K ω z)
    have ha₁_eq : a₁ = 2 * (wz.1 * u₁.1 + wz.2 * u₁.2) := by
      dsimp [a₁, wz]; rw [B2_eq_dot_G2_left]
    have ha₂_eq : a₂ = 2 * (wz.1 * u₂.1 + wz.2 * u₂.2) := by
      dsimp [a₂, wz]; rw [B2_eq_dot_G2_left]
    have hcr1 : det2 u₁ u₂ * (2 * wz.1) = u₂.2 * a₁ - u₁.2 * a₂ := by
      rw [ha₁_eq, ha₂_eq]; simp only [det2]; ring
    have hcr2 : det2 u₁ u₂ * (2 * wz.2) = -u₂.1 * a₁ + u₁.1 * a₂ := by
      rw [ha₁_eq, ha₂_eq]; simp only [det2]; ring
    have hcr1_int : IsIntegral ℤ (det2 u₁ u₂ * (2 * wz.1)) := by
      rw [hcr1]; exact (v₂.2.2.mul ha₁).sub (v₁.2.2.mul ha₂)
    have hcr2_int : IsIntegral ℤ (det2 u₁ u₂ * (2 * wz.2)) := by
      rw [hcr2]; exact (v₂.1.2.neg.mul ha₁).add (v₁.1.2.mul ha₂)
    have hadj := G2_adj_G2 t₀ ν (phiCoords K ω z)
    have hcoord1 : (x_elt : F) * (phiCoords K ω z).1 =
        2 * ν * (det2 u₁ u₂ * (2 * wz.1)) - t₀ * (det2 u₁ u₂ * (2 * wz.2)) := by
      have h1' : (G2_adj t₀ ν wz).1 = D_G * (phiCoords K ω z).1 := congr_arg Prod.fst hadj
      dsimp only [G2_adj] at h1'
      change (2 : F) * D_G * det2 u₁ u₂ * (phiCoords K ω z).1 = _
      linear_combination -2 * det2 u₁ u₂ * h1'
    have hcoord2 : (x_elt : F) * (phiCoords K ω z).2 =
        -t₀ * (det2 u₁ u₂ * (2 * wz.1)) + 2 * (det2 u₁ u₂ * (2 * wz.2)) := by
      have h2' : (G2_adj t₀ ν wz).2 = D_G * (phiCoords K ω z).2 := congr_arg Prod.snd hadj
      dsimp only [G2_adj] at h2'
      change (2 : F) * D_G * det2 u₁ u₂ * (phiCoords K ω z).2 = _
      linear_combination -2 * det2 u₁ u₂ * h2'
    constructor
    · have h1i : IsIntegral ℤ ((x_elt : F) * (phiCoords K ω z).1) := by
        rw [hcoord1]
        exact (((isIntegral_natCast_ring 2).mul hν_int).mul hcr1_int).sub (ht₀_int.mul hcr2_int)
      have h1c := (isIntegral_F_iff_C K ((x_elt : F) * (phiCoords K ω z).1)).1 h1i
      have hmul : (((x_elt : F) * (phiCoords K ω z).1 : F) : ℂ) =
          ((x_elt : F) : ℂ) * ((phiCoords K ω z).1 : ℂ) := by push_cast; rfl
      rwa [hmul] at h1c
    · have h2i : IsIntegral ℤ ((x_elt : F) * (phiCoords K ω z).2) := by
        rw [hcoord2]
        exact ((ht₀_int.neg).mul hcr1_int).add ((isIntegral_natCast_ring 2).mul hcr2_int)
      have h2c := (isIntegral_F_iff_C K ((x_elt : F) * (phiCoords K ω z).2)).1 h2i
      have hmul : (((x_elt : F) * (phiCoords K ω z).2 : F) : ℂ) =
          ((x_elt : F) : ℂ) * ((phiCoords K ω z).2 : ℂ) := by push_cast; rfl
      rwa [hmul] at h2c
  calc (denomQ K ω z : ℝ)
      ≤ |(Algebra.norm ℚ (x_elt : F) : ℝ)| := nf_ideal_absNorm_le_abs_norm K _ x_elt hx_mem hx_ne
    _ = |(Algebra.norm ℚ ((2 : F) * D_G) : ℝ)| * |(Algebra.norm ℚ (det2 u₁ u₂) : ℝ)| := by
        change |(Algebra.norm ℚ ((2 : F) * D_G * det2 u₁ u₂) : ℝ)| = _
        rw [map_mul, Rat.cast_mul, abs_mul]
    _ = |(Algebra.norm ℚ ((2 : F) * D_G) : ℝ)| *
          ∏ w : InfinitePlace F, w (det2 u₁ u₂) ^ w.mult := by
        rw [nf_prod_eq_abs_norm]

private theorem step4bc_chart_bound
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K)
    (n : ℕ) (z : ℂ) (B C_1 C_G C_ball κ₂ N_2DG R : ℝ)
    (hB_pos : 0 < B) (hB_eq : B = (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K))
    (hC1_pos : 0 < C_1) (hCG : 1 ≤ C_G)
    (hCball_ge2 : 2 ≤ C_ball) (hCball_ge4 : 4 * C_1 * C_G ≤ C_ball)
    (hκ₂_pos : 0 < κ₂) (hN2DG_pos : 0 < N_2DG) (hR_pos : 0 < R)
    (hQ_pos : 0 < (denomQ K ω z : ℝ)) (hH_pos : 0 < heightH K ω n z)
    (hG2_low : ∀ (w : InfinitePlace (realSubfield K)) (v : realSubfield K × realSubfield K),
      placeNorm w v ≤ C_G * placeNorm w (G2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK) v))
    (repF : Option (realSubfield K) → realSubfield K × realSubfield K)
    (A_R : Finset (Option (realSubfield K)))
    (hrep_ne : ∀ dir ∈ A_R, repF dir ≠ 0)
    (hrep_upper : ∀ dir ∈ A_R, ∀ w : InfinitePlace (realSubfield K),
      placeNorm w (repF dir) ≤ 2 * κ₂ * R)
    (hB2_adm : ∀ dir ∈ A_R, ∀ w : InfinitePlace (realSubfield K),
      w (B2 (omegaTrace K hconj ω hωK) (omegaNorm K hconj ω hωK) (phiCoords K ω z) (repF dir)) ≤
        C_1 * B * placeNorm w (repF dir))
    (hdet_adm : ∀ dir₁ ∈ A_R, ∀ dir₂ ∈ A_R, dir₁ ≠ dir₂ →
      (denomQ K ω z : ℝ) ≤ N_2DG * ∏ w : InfinitePlace (realSubfield K),
        w (det2 (repF dir₁) (repF dir₂)) ^ w.mult)
    (χ : InfinitePlace (realSubfield K) → Bool) :
    ((A_R.filter (fun dir => ∀ w : InfinitePlace (realSubfield K),
      if χ w then placeNorm w (repF dir) = w (repF dir).2
      else placeNorm w (repF dir) = w (repF dir).1)).card : ℝ) ≤
      (2 : ℝ) ^ Module.finrank ℚ (realSubfield K) *
        (1 + (4 * C_ball * (2 * κ₂) ^ 2) ^ Module.finrank ℚ (realSubfield K) *
          N_2DG * R ^ (2 * Module.finrank ℚ (realSubfield K)) /
          ((denomQ K ω z : ℝ) * heightH K ω n z)) := by
  classical
  let F := realSubfield K
  let m : ℕ := Module.finrank ℚ F
  have hm_pos : 0 < m := Module.finrank_pos
  let t₀ : F := omegaTrace K hconj ω hωK
  let ν : F := omegaNorm K hconj ω hωK
  have hCball_pos : 0 < C_ball := by linarith
  let chartS := A_R.filter (fun dir => ∀ w : InfinitePlace F,
    if χ w then placeNorm w (repF dir) = w (repF dir).2
    else placeNorm w (repF dir) = w (repF dir).1)
  change (chartS.card : ℝ) ≤ (2 : ℝ) ^ m *
    (1 + (4 * C_ball * (2 * κ₂) ^ 2) ^ m * N_2DG * R ^ (2 * m) /
      ((denomQ K ω z : ℝ) * heightH K ω n z))
  by_cases hne : chartS.Nonempty
  · rcases hne with ⟨d₀, hd₀⟩
    let chartCoord : InfinitePlace F → F × F → ℂ := fun w v =>
      if χ w then w.embedding v.1 / w.embedding v.2
      else w.embedding v.2 / w.embedding v.1
    let y : Option F → InfinitePlace F → ℂ := fun dir w =>
      chartCoord w (repF dir) - chartCoord w (repF d₀)
    let h_w : InfinitePlace F → ℝ := fun w =>
      max 1 (placeNorm w (phiCoords K ω z) / B)
    let r : InfinitePlace F → ℝ := fun w => C_ball / h_w w
    have hhw_ge1 : ∀ w, 1 ≤ h_w w := fun w => le_max_left _ _
    have hhw_pos : ∀ w, 0 < h_w w := fun w => lt_of_lt_of_le zero_lt_one (hhw_ge1 w)
    have hr_pos : ∀ w, 0 < r w := fun w => div_pos hCball_pos (hhw_pos w)
    have hPr_eq : ∏ w : InfinitePlace F, r w ^ w.mult = C_ball ^ m / heightH K ω n z := by
      calc ∏ w : InfinitePlace F, (C_ball / h_w w) ^ w.mult
          = ∏ w : InfinitePlace F, (C_ball ^ w.mult / h_w w ^ w.mult) :=
            Finset.prod_congr rfl fun w _ => div_pow _ _ _
        _ = (∏ w : InfinitePlace F, C_ball ^ w.mult) / ∏ w : InfinitePlace F, h_w w ^ w.mult := by
            rw [Finset.prod_div_distrib]
        _ = C_ball ^ (∑ w : InfinitePlace F, w.mult) / heightH K ω n z := by
            rw [Finset.prod_pow_eq_pow_sum]
            congr 1
            unfold heightH
            exact Finset.prod_congr rfl fun w _ => by dsimp only [h_w]; rw [hB_eq]
        _ = C_ball ^ m / heightH K ω n z := by rw [nf_infPlace_sum_mult]
    have h2kR_pos : 0 < 2 * κ₂ * R := mul_pos (mul_pos (by norm_num) hκ₂_pos) hR_pos
    have hδ_denom_pos : 0 < N_2DG * (2 * κ₂ * R) ^ (2 * m) :=
      mul_pos hN2DG_pos (pow_pos h2kR_pos (2 * m))
    let δ : ℝ := (denomQ K ω z : ℝ) / (N_2DG * (2 * κ₂ * R) ^ (2 * m))
    have hδ_pos : 0 < δ := div_pos hQ_pos hδ_denom_pos
    have hdenom_norm : ∀ dir ∈ chartS, ∀ w : InfinitePlace F,
        ‖if χ w then w.embedding (repF dir).2 else w.embedding (repF dir).1‖ =
          placeNorm w (repF dir) := by
      intro dir hdir w
      have hχ := (Finset.mem_filter.1 hdir).2 w
      cases hc : χ w
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hχ ⊢
        rw [← nf_infPlace_apply, hχ]
      · simp only [hc, ↓reduceIte] at hχ ⊢
        rw [← nf_infPlace_apply, hχ]
    have hchart_le1 : ∀ dir ∈ chartS, ∀ w : InfinitePlace F, ‖chartCoord w (repF dir)‖ ≤ 1 := by
      intro dir hdir w
      have hdirA : dir ∈ A_R := (Finset.mem_filter.1 hdir).1
      have hχ := (Finset.mem_filter.1 hdir).2 w
      have hpl_pos : 0 < placeNorm w (repF dir) := h10_placeNorm_pos w (hrep_ne dir hdirA)
      cases hc : χ w
      · simp only [chartCoord, hc, Bool.false_eq_true, ↓reduceIte, norm_div] at hχ ⊢
        rw [← nf_infPlace_apply, ← nf_infPlace_apply, ← hχ]
        exact (div_le_one hpl_pos).2 (le_max_right _ _)
      · simp only [chartCoord, hc, ↓reduceIte, norm_div] at hχ ⊢
        rw [← nf_infPlace_apply, ← nf_infPlace_apply, ← hχ]
        exact (div_le_one hpl_pos).2 (le_max_left _ _)
    let u_z := G2 t₀ ν (phiCoords K ω z)
    have hlin : ∀ dir ∈ chartS, ∀ w : InfinitePlace F,
        let α := if χ w then w.embedding u_z.2 else w.embedding u_z.1
        let β := if χ w then w.embedding u_z.1 else w.embedding u_z.2
        ‖α + β * chartCoord w (repF dir)‖ ≤ C_1 * B := by
      intro dir hdir w α β
      have hdirA : dir ∈ A_R := (Finset.mem_filter.1 hdir).1
      have hpl_pos : 0 < placeNorm w (repF dir) := h10_placeNorm_pos w (hrep_ne dir hdirA)
      have hdn := hdenom_norm dir hdir w
      have hdn_ne : (if χ w then w.embedding (repF dir).2 else w.embedding (repF dir).1) ≠ 0 :=
        norm_pos_iff.1 (by rw [hdn]; exact hpl_pos)
      have hid : α + β * chartCoord w (repF dir) =
          w.embedding (B2 t₀ ν (phiCoords K ω z) (repF dir)) /
            (if χ w then w.embedding (repF dir).2 else w.embedding (repF dir).1) := by
        rw [B2_eq_dot_G2_left]
        change _ = w.embedding (u_z.1 * (repF dir).1 + u_z.2 * (repF dir).2) / _
        rw [map_add, map_mul, map_mul]
        cases hc : χ w
        · simp only [α, β, chartCoord, hc, Bool.false_eq_true, ↓reduceIte] at hdn_ne ⊢
          field_simp [hdn_ne] <;> ring
        · simp only [α, β, chartCoord, hc, ↓reduceIte] at hdn_ne ⊢
          field_simp [hdn_ne] <;> ring
      rw [hid, norm_div, hdn, ← nf_infPlace_apply]
      exact (div_le_iff₀ hpl_pos).2 (hB2_adm dir hdirA w)
    have hbound_y : ∀ dir ∈ chartS, ∀ w : InfinitePlace F, ‖y dir w‖ ≤ r w := by
      intro dir hdir w
      let α := if χ w then w.embedding u_z.2 else w.embedding u_z.1
      let β := if χ w then w.embedding u_z.1 else w.embedding u_z.2
      have hy_le2 : ‖y dir w‖ ≤ 2 := by
        calc ‖chartCoord w (repF dir) - chartCoord w (repF d₀)‖
            ≤ ‖chartCoord w (repF dir)‖ + ‖chartCoord w (repF d₀)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hchart_le1 dir hdir w) (hchart_le1 d₀ hd₀ w)
          _ = 2 := by norm_num
      have hmax_uz : max ‖α‖ ‖β‖ = placeNorm w u_z := by
        cases hc : χ w
        · simp only [α, β, hc, Bool.false_eq_true, ↓reduceIte]
          rw [← infPlace_apply, ← infPlace_apply]
          rfl
        · simp only [α, β, hc, ↓reduceIte]
          rw [← infPlace_apply, ← infPlace_apply]
          exact max_comm _ _
      have hβy : ‖β‖ * ‖y dir w‖ ≤ 2 * C_1 * B := by
        rw [← norm_mul]
        have heq : β * y dir w =
            (α + β * chartCoord w (repF dir)) - (α + β * chartCoord w (repF d₀)) := by
          dsimp [y]; ring
        rw [heq]
        calc ‖(α + β * chartCoord w (repF dir)) - (α + β * chartCoord w (repF d₀))‖
            ≤ ‖α + β * chartCoord w (repF dir)‖ + ‖α + β * chartCoord w (repF d₀)‖ :=
              norm_sub_le _ _
          _ ≤ C_1 * B + C_1 * B := add_le_add (hlin dir hdir w) (hlin d₀ hd₀ w)
          _ = 2 * C_1 * B := by ring
      have hα_le : ‖α‖ ≤ C_1 * B + ‖β‖ := by
        have heq : α = (α + β * chartCoord w (repF d₀)) - β * chartCoord w (repF d₀) := by ring
        calc ‖α‖ = ‖(α + β * chartCoord w (repF d₀)) - β * chartCoord w (repF d₀)‖ := by rw [← heq]
          _ ≤ ‖α + β * chartCoord w (repF d₀)‖ + ‖β * chartCoord w (repF d₀)‖ := norm_sub_le _ _
          _ = ‖α + β * chartCoord w (repF d₀)‖ + ‖β‖ * ‖chartCoord w (repF d₀)‖ := by rw [norm_mul]
          _ ≤ C_1 * B + ‖β‖ * 1 :=
              add_le_add (hlin d₀ hd₀ w) (mul_le_mul_of_nonneg_left (hchart_le1 d₀ hd₀ w) (norm_nonneg _))
          _ = C_1 * B + ‖β‖ := by ring
      have huz_le : placeNorm w u_z ≤ C_1 * B + ‖β‖ := by
        rw [← hmax_uz]
        exact max_le hα_le (by linarith [mul_pos hC1_pos hB_pos])
      have hz_le_uz : placeNorm w (phiCoords K ω z) ≤ C_G * placeNorm w u_z :=
        hG2_low w (phiCoords K ω z)
      dsimp [r]
      rw [le_div_iff₀ (hhw_pos w)]
      by_cases hh1 : placeNorm w (phiCoords K ω z) / B ≤ 1
      · have : h_w w = 1 := max_eq_left hh1
        rw [this, mul_one]
        exact le_trans hy_le2 hCball_ge2
      · have hhw_eq : h_w w = placeNorm w (phiCoords K ω z) / B :=
          max_eq_right (le_of_not_ge hh1)
        rw [hhw_eq]
        by_cases huz_big : 2 * C_1 * B ≤ placeNorm w u_z
        · have huz_pos : 0 < placeNorm w u_z := by linarith [mul_pos hC1_pos hB_pos]
          have hβ_ge : placeNorm w u_z / 2 ≤ ‖β‖ := by linarith
          have hy_small : ‖y dir w‖ ≤ 4 * C_1 * B / placeNorm w u_z := by
            have h1 : (placeNorm w u_z / 2) * ‖y dir w‖ ≤ 2 * C_1 * B :=
              le_trans (mul_le_mul_of_nonneg_right hβ_ge (norm_nonneg _)) hβy
            rw [le_div_iff₀ huz_pos]
            have heq : ‖y dir w‖ * placeNorm w u_z = 2 * ((placeNorm w u_z / 2) * ‖y dir w‖) := by ring
            linarith
          have h4CB_nn : 0 ≤ 4 * C_1 * B / placeNorm w u_z :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hC1_pos)) (le_of_lt hB_pos))
              (le_of_lt huz_pos)
          calc ‖y dir w‖ * (placeNorm w (phiCoords K ω z) / B)
              ≤ (4 * C_1 * B / placeNorm w u_z) * (C_G * placeNorm w u_z / B) :=
                mul_le_mul hy_small (div_le_div_of_nonneg_right hz_le_uz (le_of_lt hB_pos))
                  (div_nonneg (placeNorm_nonneg w _) (le_of_lt hB_pos)) h4CB_nn
            _ = 4 * C_1 * C_G := by
                field_simp [ne_of_gt huz_pos, ne_of_gt hB_pos] <;> ring
            _ ≤ C_ball := hCball_ge4
        · have huz_lt : placeNorm w u_z < 2 * C_1 * B := lt_of_not_ge huz_big
          have hfrac : placeNorm w (phiCoords K ω z) / B ≤ 2 * C_1 * C_G := by
            rw [div_le_iff₀ hB_pos]
            calc placeNorm w (phiCoords K ω z) ≤ C_G * placeNorm w u_z := hz_le_uz
              _ ≤ C_G * (2 * C_1 * B) := mul_le_mul_of_nonneg_left (le_of_lt huz_lt) (by linarith)
              _ = 2 * C_1 * C_G * B := by ring
          calc ‖y dir w‖ * (placeNorm w (phiCoords K ω z) / B)
              ≤ 2 * (2 * C_1 * C_G) :=
                mul_le_mul hy_le2 hfrac (div_nonneg (placeNorm_nonneg w _) (le_of_lt hB_pos))
                  (by norm_num)
            _ = 4 * C_1 * C_G := by ring
            _ ≤ C_ball := hCball_ge4
    have hreal_y : ∀ w : InfinitePlace F, w.mult = 1 → ∀ dir ∈ chartS, (y dir w).im = 0 := by
      intro w hw1 dir _
      have him0 : ∀ a : F, (w.embedding a).im = 0 := by
        rcases nf_infPlace_mult_cases K w with ⟨_, him⟩ | hw2
        · exact him
        · omega
      have hdiv_im : ∀ a b : F, (w.embedding a / w.embedding b).im = 0 := by
        intro a b
        have ha : w.embedding a = ((w.embedding a).re : ℂ) := by
          apply Complex.ext <;> simp [him0 a]
        have hb : w.embedding b = ((w.embedding b).re : ℂ) := by
          apply Complex.ext <;> simp [him0 b]
        rw [ha, hb, ← Complex.ofReal_div, Complex.ofReal_im]
      have hcc_im : ∀ v : F × F, (chartCoord w v).im = 0 := by
        intro v
        cases hc : χ w
        · simp only [chartCoord, hc, Bool.false_eq_true, ↓reduceIte, hdiv_im]
        · simp only [chartCoord, hc, ↓reduceIte, hdiv_im]
      dsimp [y]
      rw [hcc_im, hcc_im, sub_self]
    have hsep_y : ∀ dir₁ ∈ chartS, ∀ dir₂ ∈ chartS, dir₁ ≠ dir₂ →
        δ ≤ ∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult := by
      intro dir₁ h1 dir₂ h2 hne
      have h1A : dir₁ ∈ A_R := (Finset.mem_filter.1 h1).1
      have h2A : dir₂ ∈ A_R := (Finset.mem_filter.1 h2).1
      have hdet_w : ∀ w : InfinitePlace F,
          w (det2 (repF dir₁) (repF dir₂)) ≤ (2 * κ₂ * R) ^ 2 * ‖y dir₁ w - y dir₂ w‖ := by
        intro w
        have hdn1 := hdenom_norm dir₁ h1 w
        have hdn2 := hdenom_norm dir₂ h2 w
        have hpl1_pos : 0 < placeNorm w (repF dir₁) := h10_placeNorm_pos w (hrep_ne dir₁ h1A)
        have hpl2_pos : 0 < placeNorm w (repF dir₂) := h10_placeNorm_pos w (hrep_ne dir₂ h2A)
        have hdn1_ne : (if χ w then w.embedding (repF dir₁).2 else w.embedding (repF dir₁).1) ≠ 0 :=
          norm_pos_iff.1 (by rw [hdn1]; exact hpl1_pos)
        have hdn2_ne : (if χ w then w.embedding (repF dir₂).2 else w.embedding (repF dir₂).1) ≠ 0 :=
          norm_pos_iff.1 (by rw [hdn2]; exact hpl2_pos)
        have hdiff_eq : y dir₁ w - y dir₂ w = chartCoord w (repF dir₁) - chartCoord w (repF dir₂) := by
          dsimp [y]; ring
        have hdet_eq : w (det2 (repF dir₁) (repF dir₂)) =
            placeNorm w (repF dir₁) * placeNorm w (repF dir₂) * ‖y dir₁ w - y dir₂ w‖ := by
          rw [hdiff_eq, nf_infPlace_apply]
          unfold det2
          rw [map_sub, map_mul, map_mul]
          cases hc : χ w
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdn1 hdn2 hdn1_ne hdn2_ne
            have hid : w.embedding (repF dir₁).1 * w.embedding (repF dir₂).2 -
                w.embedding (repF dir₁).2 * w.embedding (repF dir₂).1 =
                -(w.embedding (repF dir₁).1 * w.embedding (repF dir₂).1) *
                  (chartCoord w (repF dir₁) - chartCoord w (repF dir₂)) := by
              simp only [chartCoord, hc, Bool.false_eq_true, ↓reduceIte]
              field_simp [hdn1_ne, hdn2_ne] <;> ring
            rw [hid, norm_mul, norm_neg, norm_mul, hdn1, hdn2]
          · simp only [hc, ↓reduceIte] at hdn1 hdn2 hdn1_ne hdn2_ne
            have hid : w.embedding (repF dir₁).1 * w.embedding (repF dir₂).2 -
                w.embedding (repF dir₁).2 * w.embedding (repF dir₂).1 =
                w.embedding (repF dir₁).2 * w.embedding (repF dir₂).2 *
                  (chartCoord w (repF dir₁) - chartCoord w (repF dir₂)) := by
              simp only [chartCoord, hc, ↓reduceIte]
              field_simp [hdn1_ne, hdn2_ne] <;> ring
            rw [hid, norm_mul, norm_mul, hdn1, hdn2]
        rw [hdet_eq]
        have hmul_le : placeNorm w (repF dir₁) * placeNorm w (repF dir₂) ≤ (2 * κ₂ * R) ^ 2 := by
          have := mul_le_mul (hrep_upper dir₁ h1A w) (hrep_upper dir₂ h2A w)
            (placeNorm_nonneg w _) (le_of_lt h2kR_pos)
          linarith [sq (2 * κ₂ * R)]
        exact mul_le_mul_of_nonneg_right hmul_le (norm_nonneg _)
      have hprod_le : ∏ w : InfinitePlace F, w (det2 (repF dir₁) (repF dir₂)) ^ w.mult ≤
          (2 * κ₂ * R) ^ (2 * m) * ∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult := by
        calc ∏ w : InfinitePlace F, w (det2 (repF dir₁) (repF dir₂)) ^ w.mult
            ≤ ∏ w : InfinitePlace F, ((2 * κ₂ * R) ^ 2 * ‖y dir₁ w - y dir₂ w‖) ^ w.mult :=
              finset_prod_le_prod (fun w _ => pow_nonneg (infPlace_nonneg w _) _)
                (fun w _ => pow_le_pow_of_le (infPlace_nonneg w _) (hdet_w w))
          _ = ∏ w : InfinitePlace F, (((2 * κ₂ * R) ^ 2) ^ w.mult * ‖y dir₁ w - y dir₂ w‖ ^ w.mult) :=
              Finset.prod_congr rfl fun w _ => mul_pow _ _ _
          _ = (∏ w : InfinitePlace F, ((2 * κ₂ * R) ^ 2) ^ w.mult) *
                ∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult := Finset.prod_mul_distrib
          _ = ((2 * κ₂ * R) ^ 2) ^ (∑ w : InfinitePlace F, w.mult) *
                ∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ = (2 * κ₂ * R) ^ (2 * m) * ∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult := by
              rw [nf_infPlace_sum_mult, ← pow_mul]
      have hQ_le : (denomQ K ω z : ℝ) ≤
          N_2DG * ((2 * κ₂ * R) ^ (2 * m) * ∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult) :=
        le_trans (hdet_adm dir₁ h1A dir₂ h2A hne)
          (mul_le_mul_of_nonneg_left hprod_le (le_of_lt hN2DG_pos))
      dsimp [δ]
      rw [div_le_iff₀ hδ_denom_pos]
      linarith [show (∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult) *
          (N_2DG * (2 * κ₂ * R) ^ (2 * m)) =
          N_2DG * ((2 * κ₂ * R) ^ (2 * m) * ∏ w : InfinitePlace F, ‖y dir₁ w - y dir₂ w‖ ^ w.mult) by
          ring]
    have hpack := multiPlace_packing (fun w : InfinitePlace F => w.mult)
      (fun w => (nf_infPlace_mult_cases K w).imp And.left id)
      m (nf_infPlace_sum_mult K) hm_pos chartS y hreal_y r hr_pos hbound_y δ hδ_pos hsep_y
    have hsimp : (4 : ℝ) ^ m * (∏ w : InfinitePlace F, r w ^ w.mult) / δ =
        (4 * C_ball * (2 * κ₂) ^ 2) ^ m * N_2DG * R ^ (2 * m) /
          ((denomQ K ω z : ℝ) * heightH K ω n z) := by
      rw [hPr_eq]
      dsimp [δ]
      have hpow1 : (2 * κ₂ * R) ^ (2 * m) = ((2 * κ₂) ^ 2) ^ m * R ^ (2 * m) := by
        rw [mul_pow, pow_mul]
      have hpow2 : (4 * C_ball * (2 * κ₂) ^ 2) ^ m =
          (4 : ℝ) ^ m * C_ball ^ m * ((2 * κ₂) ^ 2) ^ m := by
        rw [mul_pow, mul_pow]
      have h2kR_ne : ((2 * κ₂) ^ 2) ^ m * R ^ (2 * m) ≠ 0 :=
        ne_of_gt (mul_pos (pow_pos (sq_pos_of_pos (mul_pos (by norm_num) hκ₂_pos)) m)
          (pow_pos hR_pos (2 * m)))
      rw [hpow1, hpow2]
      field_simp [ne_of_gt hQ_pos, ne_of_gt hH_pos, ne_of_gt hN2DG_pos, h2kR_ne] <;> ring
    rw [hsimp] at hpack
    exact hpack
  · have h0 : chartS = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    simp only [h0, Finset.card_empty, Nat.cast_zero]
    have hbase_nn : 0 ≤ 4 * C_ball * (2 * κ₂) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCball_pos)) (sq_nonneg _)
    exact mul_nonneg (pow_nonneg (by norm_num) m)
      (add_nonneg zero_le_one
        (div_nonneg
          (mul_nonneg (mul_nonneg (pow_nonneg hbase_nn m) (le_of_lt hN2DG_pos))
            (pow_nonneg (le_of_lt hR_pos) (2 * m)))
          (mul_nonneg (le_of_lt hQ_pos) (le_of_lt hH_pos))))

private theorem step5_dyadic_sum
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m d : ℕ) (hm_pos : 0 < m) (hd_pos : 0 < d)
    (n : ℕ) (hn2 : 2 ≤ n)
    (B C_R C_dir C_pack1 C_pack2 QH C_log : ℝ)
    (hB_ge1 : 1 ≤ B) (hB_log : Real.log B = (1 / (d : ℝ)) * Real.log (n : ℝ))
    (hCR_ge1 : 1 ≤ C_R) (hCdir_pos : 0 < C_dir)
    (hCpack1_pos : 0 < C_pack1) (hCpack2_pos : 0 < C_pack2) (hQH_pos : 0 < QH)
    (hClog_eq : C_log = (Real.log C_R / Real.log 2 + 1) / Real.log 2 + 1 / ((d : ℝ) * Real.log 2))
    (E_set : Finset β) (dirMap : β → α) (Rof : α → ℝ)
    (hR_bound : ∀ dir ∈ E_set.image dirMap, 1 ≤ Rof dir ∧ Rof dir ≤ C_R * B)
    (hdir_count : ∀ dir ∈ E_set.image dirMap,
      ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) ≤
        C_dir * (n : ℝ) / Rof dir ^ (2 * m))
    (hshell_card : ∀ R : ℝ, 1 ≤ R →
      (((E_set.image dirMap).filter (fun dir => R ≤ Rof dir ∧ Rof dir < 2 * R)).card : ℝ) ≤
        C_pack1 + C_pack2 * R ^ (2 * m) / QH) :
    (E_set.card : ℝ) ≤
      (2 * C_pack1 * C_dir) * (n : ℝ) +
      (C_pack2 * C_dir * C_log) * (n : ℝ) * Real.log (2 * (n : ℝ)) / QH := by
  classical
  let admDirs := E_set.image dirMap
  let L : ℝ := Real.log (2 * (n : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn2
    linarith
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
  have hCR_pos : 0 < C_R := lt_of_lt_of_le zero_lt_one hCR_ge1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let K_max : ℕ := ⌊Real.log (C_R * B) / Real.log 2⌋₊ + 1
  let shell : ℕ → Finset α := fun k =>
    admDirs.filter (fun dir => (2 : ℝ) ^ k ≤ Rof dir ∧ Rof dir < (2 : ℝ) ^ (k + 1))
  have hadm_cov : admDirs ⊆ (Finset.range K_max).biUnion shell := by
    intro dir hdir
    rw [Finset.mem_biUnion]
    rcases hR_bound dir hdir with ⟨hR1, hRu⟩
    rcases dyadic_shell_exists hR1 hRu with ⟨k, hk_mem, hkl, hku⟩
    exact ⟨k, hk_mem, Finset.mem_filter.2 ⟨hdir, hkl, hku⟩⟩
  have hE_sum : (E_set.card : ℝ) = ∑ dir ∈ admDirs,
      ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) := by
    exact_mod_cast finset_card_eq_sum_fibers E_set dirMap
  have hsum_union : ∀ (A B : Finset α) (f : α → ℕ),
      ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    intro A B f
    have heq : A ∪ B = (A \ B) ∪ B := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (A \ B) B := by
      rw [Finset.disjoint_left]; intro x hx; exact (Finset.mem_sdiff.1 hx).2
    rw [heq, Finset.sum_union hdisj]
    exact Nat.add_le_add (Finset.sum_le_sum_of_subset Finset.sdiff_subset) le_rfl
  have hE_le_bi : ∑ dir ∈ admDirs, ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) ≤
      ∑ k ∈ Finset.range K_max, ∑ dir ∈ shell k,
        ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) := by
    have h1 : ∑ dir ∈ admDirs, (E_set.filter (fun xy => dirMap xy = dir)).card ≤
        ∑ dir ∈ (Finset.range K_max).biUnion shell,
          (E_set.filter (fun xy => dirMap xy = dir)).card :=
      Finset.sum_le_sum_of_subset hadm_cov
    have h2 : ∀ s : Finset ℕ,
        ∑ dir ∈ s.biUnion shell, (E_set.filter (fun xy => dirMap xy = dir)).card ≤
        ∑ k ∈ s, ∑ dir ∈ shell k, (E_set.filter (fun xy => dirMap xy = dir)).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact le_trans (hsum_union (shell a) (t.biUnion shell) _) (Nat.add_le_add le_rfl ih)
    have hnat := le_trans h1 (h2 (Finset.range K_max))
    exact_mod_cast hnat
  have hshell_sum : ∀ k ∈ Finset.range K_max,
      ∑ dir ∈ shell k, ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) ≤
        C_pack1 * C_dir * (n : ℝ) * ((1 : ℝ) / 2) ^ k +
        C_pack2 * C_dir * (n : ℝ) / QH := by
    intro k _
    have hRk : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (1 : ℝ) = (1 : ℝ) ^ k := (one_pow k).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_of_le zero_le_one (by norm_num)
    have hRk_pos : (0 : ℝ) < (2 : ℝ) ^ k := lt_of_lt_of_le zero_lt_one hRk
    have hRk2m_pos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ (2 * m) := pow_pos hRk_pos _
    have hterm : ∀ dir ∈ shell k,
        ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) ≤
          C_dir * (n : ℝ) / ((2 : ℝ) ^ k) ^ (2 * m) := by
      intro dir hdir
      have hdir_adm : dir ∈ admDirs := (Finset.mem_filter.1 hdir).1
      have hdir_ge : (2 : ℝ) ^ k ≤ Rof dir := (Finset.mem_filter.1 hdir).2.1
      calc ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ)
          ≤ C_dir * (n : ℝ) / Rof dir ^ (2 * m) := hdir_count dir hdir_adm
        _ ≤ C_dir * (n : ℝ) / ((2 : ℝ) ^ k) ^ (2 * m) :=
            div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hCdir_pos) (le_of_lt hn_pos))
              hRk2m_pos (pow_le_pow_of_le (le_of_lt hRk_pos) hdir_ge)
    have hsh_eq : shell k = admDirs.filter (fun dir => (2 : ℝ) ^ k ≤ Rof dir ∧
        Rof dir < 2 * (2 : ℝ) ^ k) := by
      ext dir
      simp only [shell, Finset.mem_filter, pow_succ']
    have hsh_card : ((shell k).card : ℝ) ≤
        C_pack1 + C_pack2 * ((2 : ℝ) ^ k) ^ (2 * m) / QH := by
      rw [hsh_eq]
      exact hshell_card ((2 : ℝ) ^ k) hRk
    have hinv_le : (1 : ℝ) / ((2 : ℝ) ^ k) ^ (2 * m) ≤ ((1 : ℝ) / 2) ^ k := by
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
        have h2 : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
          conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * m - 1) := by
          calc (1 : ℝ) = (1 : ℝ) ^ (2 * m - 1) := (one_pow _).symm
            _ ≤ (2 : ℝ) ^ (2 * m - 1) := pow_le_pow_of_le zero_le_one (by norm_num)
        linarith
      have heq : ((2 : ℝ) ^ k) ^ (2 * m) = ((2 : ℝ) ^ (2 * m)) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]
      have hpow_eq : (1 : ℝ) / ((2 : ℝ) ^ (2 * m)) ^ k = ((1 : ℝ) / (2 : ℝ) ^ (2 * m)) ^ k := by
        rw [div_pow, one_pow]
      rw [heq, hpow_eq]
      exact pow_le_pow_of_le (div_nonneg zero_le_one (pow_nonneg (by norm_num) (2 * m)))
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) h2m)
    calc ∑ dir ∈ shell k, ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ)
        ≤ ∑ _dir ∈ shell k, (C_dir * (n : ℝ) / ((2 : ℝ) ^ k) ^ (2 * m)) :=
          Finset.sum_le_sum hterm
      _ = ((shell k).card : ℝ) * (C_dir * (n : ℝ) / ((2 : ℝ) ^ k) ^ (2 * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_pack1 + C_pack2 * ((2 : ℝ) ^ k) ^ (2 * m) / QH) *
            (C_dir * (n : ℝ) / ((2 : ℝ) ^ k) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_right hsh_card
            (div_nonneg (mul_nonneg (le_of_lt hCdir_pos) (le_of_lt hn_pos)) (le_of_lt hRk2m_pos))
      _ = C_pack1 * C_dir * (n : ℝ) * (1 / ((2 : ℝ) ^ k) ^ (2 * m)) +
          C_pack2 * C_dir * (n : ℝ) / QH := by
          field_simp [ne_of_gt hRk2m_pos, ne_of_gt hQH_pos] <;> ring
      _ ≤ C_pack1 * C_dir * (n : ℝ) * ((1 : ℝ) / 2) ^ k +
          C_pack2 * C_dir * (n : ℝ) / QH :=
          add_le_add
            (mul_le_mul_of_nonneg_left hinv_le
              (mul_nonneg (mul_nonneg (le_of_lt hCpack1_pos) (le_of_lt hCdir_pos)) (le_of_lt hn_pos)))
            le_rfl
  have hKmax_le : (K_max : ℝ) ≤ C_log * L := by
    have hlog_CR : 0 ≤ Real.log C_R := Real.log_nonneg hCR_ge1
    have hlog_prod : Real.log (C_R * B) = Real.log C_R + (1 / (d : ℝ)) * Real.log (n : ℝ) := by
      rw [Real.log_mul (ne_of_gt hCR_pos) (ne_of_gt hB_pos), hB_log]
    have hCRB_ge1 : 1 ≤ C_R * B := by
      have := mul_le_mul hCR_ge1 hB_ge1 zero_le_one (le_of_lt hCR_pos)
      linarith
    have hlog_nn : 0 ≤ Real.log (C_R * B) := Real.log_nonneg hCRB_ge1
    have hfl : (K_max : ℝ) ≤ Real.log (C_R * B) / Real.log 2 + 1 := by
      dsimp [K_max]
      push_cast
      linarith [Nat.floor_le (div_nonneg hlog_nn (le_of_lt hlog2))]
    have hlog2_le_L : Real.log 2 ≤ L :=
      Real.log_le_log (by norm_num) (by linarith [show (2 : ℝ) ≤ (n : ℝ) from Nat.cast_le.2 hn2])
    have hlogn_le_L : Real.log (n : ℝ) ≤ L :=
      Real.log_le_log hn_pos (by linarith)
    calc (K_max : ℝ)
        ≤ (Real.log C_R / Real.log 2 + 1) + (1 / ((d : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by
          rw [hlog_prod] at hfl
          linarith [show (Real.log C_R + 1 / (d : ℝ) * Real.log (n : ℝ)) / Real.log 2 + 1 =
            (Real.log C_R / Real.log 2 + 1) + (1 / ((d : ℝ) * Real.log 2)) * Real.log (n : ℝ) by
            ring]
      _ = ((Real.log C_R / Real.log 2 + 1) / Real.log 2) * Real.log 2 +
          (1 / ((d : ℝ) * Real.log 2)) * Real.log (n : ℝ) := by
          field_simp [ne_of_gt hlog2] <;> ring
      _ ≤ ((Real.log C_R / Real.log 2 + 1) / Real.log 2) * L +
          (1 / ((d : ℝ) * Real.log 2)) * L :=
          add_le_add
            (mul_le_mul_of_nonneg_left hlog2_le_L
              (div_nonneg (add_nonneg (div_nonneg hlog_CR (le_of_lt hlog2)) zero_le_one) (le_of_lt hlog2)))
            (mul_le_mul_of_nonneg_left hlogn_le_L
              (div_nonneg zero_le_one (mul_nonneg (le_of_lt hd_real) (le_of_lt hlog2))))
      _ = C_log * L := by rw [hClog_eq]; ring
  calc (E_set.card : ℝ)
      ≤ ∑ k ∈ Finset.range K_max, ∑ dir ∈ shell k,
          ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) := by
        rw [hE_sum]; exact hE_le_bi
    _ ≤ ∑ k ∈ Finset.range K_max,
          (C_pack1 * C_dir * (n : ℝ) * ((1 : ℝ) / 2) ^ k +
           C_pack2 * C_dir * (n : ℝ) / QH) :=
        Finset.sum_le_sum hshell_sum
    _ = C_pack1 * C_dir * (n : ℝ) * (∑ k ∈ Finset.range K_max, ((1 : ℝ) / 2) ^ k) +
        (K_max : ℝ) * (C_pack2 * C_dir * (n : ℝ) / QH) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ C_pack1 * C_dir * (n : ℝ) * 2 +
        (C_log * L) * (C_pack2 * C_dir * (n : ℝ) / QH) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (geom_half_sum_le K_max)
            (mul_nonneg (mul_nonneg (le_of_lt hCpack1_pos) (le_of_lt hCdir_pos)) (le_of_lt hn_pos)))
          (mul_le_mul_of_nonneg_right hKmax_le
            (div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCpack2_pos) (le_of_lt hCdir_pos))
              (le_of_lt hn_pos)) (le_of_lt hQH_pos)))
    _ = (2 * C_pack1 * C_dir) * (n : ℝ) + (C_pack2 * C_dir * C_log) * (n : ℝ) * L / QH := by ring

/-! ### Main Theorem 5.2 -/

/-- Theorem 5.2 (Every point): for `n ≥ n₁`, every `z ∈ P` lies in `K` and satisfies
`Q(z) H(z) ≤ J √(log (2n))`. -/
theorem thm_5_2_bound
    (C : ℝ) (hC : 1 ≤ C)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (c₁ M : ℝ) (hc₁ : 0 < c₁) :
    ∃ (J : ℝ) (n₁ : ℕ), ∀ P : Finset ℂ, n₁ ≤ P.card → DistBound C P →
      c₁ * P.card ≤ (coreIntSet K ω M P).ncard →
      ∀ z ∈ P, z ∈ K ∧
        (denomQ K ω z : ℝ) * heightH K ω P.card z ≤ J * Real.sqrt (Real.log (2 * P.card)) := by
  classical
  have hC_pos : 0 < C := by linarith
  let F := realSubfield K
  let m : ℕ := Module.finrank ℚ F
  let d : ℕ := Module.finrank ℚ K
  have hd_eq : d = 2 * m := finrank_eq_two_mul K hconj ω hωK hωim
  have hm_pos : 0 < m := Module.finrank_pos
  have hd_pos : 0 < d := by omega
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
  let t₀ : F := omegaTrace K hconj ω hωK
  let ν : F := omegaNorm K hconj ω hωK
  let D_G : F := omegaDisc K hconj ω hωK
  have hDG_int : IsIntegral ℤ D_G := omegaDisc_isIntegral K hconj ω hωK hωint
  have hDG_ne : D_G ≠ 0 := omegaDisc_ne_zero K hconj ω hωK hωim
  have h2DG_ne : (2 : F) * D_G ≠ 0 := mul_ne_zero two_ne_zero hDG_ne
  have h2DG_int : IsIntegral ℤ ((2 : F) * D_G) := (isIntegral_natCast_ring 2).mul hDG_int
  let N_2DG : ℝ := |(Algebra.norm ℚ ((2 : F) * D_G) : ℝ)|
  have hN2DG_ge1 : 1 ≤ N_2DG := by
    have hx : (⟨(2 : F) * D_G, h2DG_int⟩ : 𝓞 F) ≠ 0 := by
      intro h0; exact h2DG_ne (congr_arg Subtype.val h0)
    exact nf_one_le_abs_norm K ⟨(2 : F) * D_G, h2DG_int⟩ hx
  have hN2DG_pos : 0 < N_2DG := lt_of_lt_of_le zero_lt_one hN2DG_ge1
  rcases exists_phiCoords_box_const K hconj ω hωK hωim with ⟨C_φ, hCφ, hbox_φ⟩
  rcases exists_G2_lower_const K hconj ω hωK hωim with ⟨C_G, hCG, hG2_low⟩
  rcases exists_balanced_rep K with ⟨N₀, κ₂, hN₀, hκ₂, hbal⟩
  have hκ₂_pos : 0 < κ₂ := by linarith
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.2 (by omega)
  choose repV repQ repR1 repR2 hrep using hbal
  rcases count_ringOfIntegers_box K with ⟨c_F, hcF, hcount_int⟩
  let repF : Option F → F × F := fun dir => (((repV dir).1 : F), ((repV dir).2 : F))
  let Rof : Option F → ℝ := fun dir => sizeR F (repF dir)
  let M' : ℝ := max M 1
  have hM'_ge1 : 1 ≤ M' := le_max_right M 1
  let C_U : ℝ := 2 * C_φ * M'
  have hCU_ge1 : 1 ≤ C_U := by
    have h1 : (1 : ℝ) ≤ C_φ * M' := by
      have := mul_le_mul hCφ hM'_ge1 zero_le_one (by linarith)
      linarith
    dsimp only [C_U]; linarith
  have hCU_pos : 0 < C_U := by linarith
  let C_B2 : ℝ := 1 + ∑ w : InfinitePlace F, (2 + 2 * w t₀ + 2 * w ν)
  have hCB2_ge1 : 1 ≤ C_B2 := by
    have : 0 ≤ ∑ w : InfinitePlace F, (2 + 2 * w t₀ + 2 * w ν) :=
      Finset.sum_nonneg fun w _ => by linarith [infPlace_nonneg w t₀, infPlace_nonneg w ν]
    linarith
  have hCB2_pos : 0 < C_B2 := by linarith
  have hB2_bd : ∀ (w : InfinitePlace F) (u v : F × F),
      w (B2 t₀ ν u v) ≤ C_B2 * placeNorm w u * placeNorm w v := by
    intro w u v
    have hle := infPlace_B2_le K w t₀ ν u v
    have hmem : 2 + 2 * w t₀ + 2 * w ν ≤ C_B2 := by
      have := Finset.single_le_sum (f := fun w' => 2 + 2 * w' t₀ + 2 * w' ν)
        (fun w' _ => show (0 : ℝ) ≤ 2 + 2 * w' t₀ + 2 * w' ν by
          linarith [infPlace_nonneg w' t₀, infPlace_nonneg w' ν])
        (Finset.mem_univ w)
      linarith
    have hpu := placeNorm_nonneg w u
    have hpv := placeNorm_nonneg w v
    calc w (B2 t₀ ν u v) ≤ (2 + 2 * w t₀ + 2 * w ν) * placeNorm w u * placeNorm w v := hle
      _ ≤ C_B2 * placeNorm w u * placeNorm w v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmem hpu) hpv
  let C_DG : ℝ := 1 + ∑ w : InfinitePlace F, w D_G
  have hCDG_ge1 : 1 ≤ C_DG := by
    have : 0 ≤ ∑ w : InfinitePlace F, w D_G := Finset.sum_nonneg fun w _ => infPlace_nonneg w _
    linarith
  have hwDG_le : ∀ w : InfinitePlace F, w D_G ≤ C_DG := fun w => by
    have := Finset.single_le_sum (f := fun w' => w' D_G)
      (fun w' _ => infPlace_nonneg w' D_G) (Finset.mem_univ w)
    linarith
  let C_R : ℝ := max 1 ((N₀ : ℝ) * κ₂ * C_U)
  have hCR_ge1 : 1 ≤ C_R := le_max_left _ _
  have hCR_pos : 0 < C_R := by linarith
  let C_μ : ℝ := max 1 (C_DG * (N₀ : ℝ) * C_U * C_G * κ₂)
  have hCμ_ge1 : 1 ≤ C_μ := le_max_left _ _
  have hCμ_pos : 0 < C_μ := by linarith
  have hCR_le_Cμ : C_R ≤ C_μ := by
    dsimp only [C_R, C_μ]
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ C_DG * C_G := by
      have := mul_le_mul hCDG_ge1 hCG zero_le_one (by linarith)
      linarith
    have h2 : 0 ≤ (N₀ : ℝ) * κ₂ * C_U :=
      mul_nonneg (mul_nonneg (le_of_lt hN₀_pos) (le_of_lt hκ₂_pos)) (le_of_lt hCU_pos)
    calc (N₀ : ℝ) * κ₂ * C_U = 1 * ((N₀ : ℝ) * κ₂ * C_U) := (one_mul _).symm
      _ ≤ (C_DG * C_G) * ((N₀ : ℝ) * κ₂ * C_U) := mul_le_mul_of_nonneg_right h1 h2
      _ = C_DG * (N₀ : ℝ) * C_U * C_G * κ₂ := by ring
  let C_dir : ℝ := c_F ^ 2 * (C_R * C_μ) ^ m
  have hCdir_pos : 0 < C_dir := by dsimp only [C_dir]; positivity
  let C_1 : ℝ := C_B2 * C_U / 2
  have hC1_pos : 0 < C_1 := by dsimp only [C_1]; positivity
  let C_ball : ℝ := max 2 (4 * C_1 * C_G)
  let nCharts : ℝ := (2 : ℝ) ^ Fintype.card (InfinitePlace F)
  have hnCharts_pos : 0 < nCharts := by dsimp only [nCharts]; positivity
  let C_pack1 : ℝ := nCharts * (2 : ℝ) ^ m
  let C_pack2 : ℝ := nCharts * (2 : ℝ) ^ m * (4 * C_ball * (2 * κ₂) ^ 2) ^ m * N_2DG
  have hCpack1_pos : 0 < C_pack1 := by dsimp only [C_pack1]; positivity
  have hCpack2_pos : 0 < C_pack2 := by
    have hCball_pos : 0 < C_ball := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp only [C_pack2]; positivity
  let C_log : ℝ := (Real.log C_R / Real.log 2 + 1) / Real.log 2 + 1 / ((d : ℝ) * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hClog_pos : 0 < C_log := by
    have h1 : 0 ≤ Real.log C_R := Real.log_nonneg hCR_ge1
    dsimp only [C_log]; positivity
  let c_E : ℝ := c₁ ^ 2 / (4 * C)
  have hcE_pos : 0 < c_E := by dsimp only [c_E]; positivity
  let C_5 : ℝ := 2 * C_pack1 * C_dir
  let C_6 : ℝ := C_pack2 * C_dir * C_log
  have hC5_pos : 0 < C_5 := by dsimp only [C_5]; positivity
  have hC6_pos : 0 < C_6 := by dsimp only [C_6]; positivity
  let J : ℝ := 2 * C_6 / c_E
  have hJ_pos : 0 < J := by dsimp only [J]; positivity
  let n₁ : ℕ := max 2 (max (⌈Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2)⌉₊ + 1)
    (⌈Real.exp ((2 * C_5 / c_E) ^ 2)⌉₊ + 1))
  refine ⟨J, n₁, ?_⟩
  intro P hnP hDB hcore z hz
  have hn2 : 2 ≤ P.card := le_trans (le_max_left _ _) hnP
  have hn_pos : (0 : ℝ) < (P.card : ℝ) := by
    have : (2 : ℝ) ≤ (P.card : ℝ) := Nat.cast_le.2 hn2
    linarith
  have hn_exp1 : Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2) ≤ 2 * (P.card : ℝ) := by
    have h1 : ⌈Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2)⌉₊ + 1 ≤ P.card :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnP
    have h2 : Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2) ≤
        (⌈Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2)⌉₊ : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast (show ⌈Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2)⌉₊ ≤ P.card by omega)
    linarith
  have hn_exp2 : Real.exp ((2 * C_5 / c_E) ^ 2) ≤ 2 * (P.card : ℝ) := by
    have h1 : ⌈Real.exp ((2 * C_5 / c_E) ^ 2)⌉₊ + 1 ≤ P.card :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnP
    have h2 : Real.exp ((2 * C_5 / c_E) ^ 2) ≤
        (⌈Real.exp ((2 * C_5 / c_E) ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈Real.exp ((2 * C_5 / c_E) ^ 2)⌉₊ : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast (show ⌈Real.exp ((2 * C_5 / c_E) ^ 2)⌉₊ ≤ P.card by omega)
    linarith
  let U : Finset ℂ := P.filter (· ∈ coreIntSet K ω M P)
  have hUP : U ⊆ P := Finset.filter_subset _ P
  have hU_eq : (coreIntSet K ω M P) = (↑U : Set ℂ) := by
    ext x
    simp only [U, Finset.mem_coe, Finset.mem_filter, coreIntSet, Set.mem_setOf_eq]
    tauto
  have hU_card : c₁ * P.card ≤ (U.card : ℝ) := by
    rw [hU_eq] at hcore
    simpa using hcore
  have hUK : ∀ x ∈ U, x ∈ K := by
    intro x hx
    have hx' : x ∈ coreIntSet K ω M P := (Finset.mem_filter.1 hx).2
    rcases hx'.2.1 with ⟨hxK', _, _⟩
    exact hxK'
  let L : ℝ := Real.log (2 * (P.card : ℝ))
  have hL_ge2 : (2 * C_5 / c_E) ^ 2 ≤ L := by
    calc (2 * C_5 / c_E) ^ 2 = Real.log (Real.exp ((2 * C_5 / c_E) ^ 2)) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) hn_exp2
  have hsqrtL_ge2 : 2 * C_5 / c_E ≤ Real.sqrt L := by
    calc 2 * C_5 / c_E = Real.sqrt ((2 * C_5 / c_E) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL_ge2
  have hsqrtL_pos : 0 < Real.sqrt L := lt_of_lt_of_le (by positivity) hsqrtL_ge2
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge2
  -- Step 2: `z ∈ K`
  have h2DP : 2 * D P < U.card := by
    have hmin_pos : 0 < min c₁ (c₁ ^ 2) := lt_min hc₁ (sq_pos_of_pos hc₁)
    have hL1 : (4 * C / min c₁ (c₁ ^ 2)) ^ 2 ≤ L := by
      calc (4 * C / min c₁ (c₁ ^ 2)) ^ 2
          = Real.log (Real.exp ((4 * C / min c₁ (c₁ ^ 2)) ^ 2)) := (Real.log_exp _).symm
        _ ≤ L := Real.log_le_log (Real.exp_pos _) hn_exp1
    have hs1 : 4 * C / c₁ ≤ Real.sqrt L := by
      calc 4 * C / c₁ ≤ 4 * C / min c₁ (c₁ ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_left _ _)
        _ = Real.sqrt ((4 * C / min c₁ (c₁ ^ 2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL1
    have hDB' : (D P : ℝ) ≤ C * (P.card : ℝ) / Real.sqrt L := hDB
    have hlt : 2 * (D P : ℝ) < (U.card : ℝ) := by
      have h1 : 2 * C / Real.sqrt L ≤ c₁ / 2 := by
        rw [div_le_iff₀ hsqrtL_pos]
        have h1' : 4 * C ≤ Real.sqrt L * c₁ := (div_le_iff₀ hc₁).1 hs1
        have h1'' : c₁ / 2 * Real.sqrt L = (Real.sqrt L * c₁) / 2 := by ring
        linarith
      have hhalf_lt : (c₁ / 2) * (P.card : ℝ) < c₁ * (P.card : ℝ) := by
        have hpos := mul_pos hc₁ hn_pos
        have h2' : (c₁ / 2) * (P.card : ℝ) = (c₁ * (P.card : ℝ)) / 2 := by ring
        linarith
      calc 2 * (D P : ℝ) ≤ (2 * C / Real.sqrt L) * (P.card : ℝ) := by
            have := mul_le_mul_of_nonneg_left hDB' (by norm_num : (0 : ℝ) ≤ 2)
            linarith [show 2 * (C * (P.card : ℝ) / Real.sqrt L) =
              (2 * C / Real.sqrt L) * (P.card : ℝ) by ring]
        _ ≤ (c₁ / 2) * (P.card : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
        _ < c₁ * (P.card : ℝ) := hhalf_lt
        _ ≤ (U.card : ℝ) := hU_card
    exact_mod_cast hlt
  have hzK : z ∈ K := PlanarDistinctDistances.thm_5_2_field K hconj P U hUP hUK h2DP z hz
  refine ⟨hzK, ?_⟩
  by_cases hQ0 : denomQ K ω z = 0
  · simp only [hQ0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (le_of_lt hJ_pos) (Real.sqrt_nonneg _)
  have hQ_pos : 0 < (denomQ K ω z : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hQ0)
  have hH_ge1 : 1 ≤ heightH K ω P.card z := by
    unfold heightH
    calc (1 : ℝ) = ∏ _w : InfinitePlace (realSubfield K), (1 : ℝ) := by simp
      _ ≤ ∏ w : InfinitePlace (realSubfield K),
            max 1 (placeNorm w (phiCoords K ω z) / (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w.mult :=
        finset_prod_le_prod (fun _ _ => zero_le_one) fun w _ => by
          calc (1 : ℝ) = (1 : ℝ) ^ w.mult := (one_pow w.mult).symm
            _ ≤ max 1 (placeNorm w (phiCoords K ω z) /
                  (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^ w.mult :=
              pow_le_pow_of_le zero_le_one (le_max_left _ _)
  have hH_pos : 0 < heightH K ω P.card z := lt_of_lt_of_le zero_lt_one hH_ge1
  let B : ℝ := (P.card : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hB_ge1 : 1 ≤ B :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ P.card by omega))
      (div_nonneg zero_le_one (le_of_lt hd_real))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hB_pow : B ^ (2 * m) = (P.card : ℝ) := by
    rw [← hd_eq]
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos),
        one_div_mul_cancel (Nat.cast_ne_zero.2 (ne_of_gt hd_pos)), Real.rpow_one]
  -- Core element bounds
  have hU_place : ∀ x ∈ U, ∀ w : InfinitePlace F, placeNorm w (phiCoords K ω x) ≤ C_φ * M' * B := by
    intro x hx w
    have hx' : x ∈ coreIntSet K ω M P := (Finset.mem_filter.1 hx).2
    have hbox_x : BoxPt K (M' * B) x := by
      rcases hx'.2.1 with ⟨hxK', hxint, hσ⟩
      exact ⟨hxK', hxint, fun σ => le_trans (hσ σ)
        (mul_le_mul_of_nonneg_right (le_max_left M 1) (le_of_lt hB_pos))⟩
    calc placeNorm w (phiCoords K ω x) ≤ C_φ * (M' * B) :=
          hbox_φ (M' * B) (mul_nonneg (by linarith) (le_of_lt hB_pos)) x hbox_x w
      _ = C_φ * M' * B := by ring
  have hU_int : ∀ x ∈ U, IsIntegral ℤ (phiCoords K ω x).1 ∧ IsIntegral ℤ (phiCoords K ω x).2 := by
    intro x hx
    have hx' : HasIntCoords K ω x := ((Finset.mem_filter.1 hx).2).2.2
    exact ⟨(isIntegral_F_iff_C K _).2 hx'.1, (isIntegral_F_iff_C K _).2 hx'.2⟩
  have hU_diff_place : ∀ x ∈ U, ∀ y ∈ U, ∀ w : InfinitePlace F,
      placeNorm w (phiCoords K ω (y - x)) ≤ C_U * B := by
    intro x hx y hy w
    rw [phiCoords_sub K hconj ω hωK hωim (hUK y hy) (hUK x hx)]
    calc placeNorm w (phiCoords K ω y - phiCoords K ω x)
        ≤ placeNorm w (phiCoords K ω y) + placeNorm w (phiCoords K ω x) := placeNorm_sub_le w _ _
      _ ≤ C_φ * M' * B + C_φ * M' * B := add_le_add (hU_place y hy w) (hU_place x hx w)
      _ = C_U * B := by dsimp [C_U]; ring
  have hU_add_place : ∀ x ∈ U, ∀ y ∈ U, ∀ w : InfinitePlace F,
      placeNorm w (phiCoords K ω (x + y)) ≤ C_U * B := by
    intro x hx y hy w
    rw [phiCoords_add K hconj ω hωK hωim (hUK x hx) (hUK y hy)]
    calc placeNorm w (phiCoords K ω x + phiCoords K ω y)
        ≤ placeNorm w (phiCoords K ω x) + placeNorm w (phiCoords K ω y) := placeNorm_add_le w _ _
      _ ≤ C_φ * M' * B + C_φ * M' * B := add_le_add (hU_place x hx w) (hU_place y hy w)
      _ = C_U * B := by dsimp [C_U]; ring
  -- Step 1: Lower bound on `E_set`
  let E_set := (U ×ˢ U).filter (fun xy => xy.1 ≠ xy.2 ∧ dist z xy.1 = dist z xy.2)
  have hE_lower : c_E * (P.card : ℝ) * Real.sqrt L ≤ (E_set.card : ℝ) :=
    equidistant_pairs_lower C c₁ hC hc₁ P U hUP hDB hU_card hn2 hn_exp1 z hz
  let dirMap : ℂ × ℂ → Option F := fun xy => dirOf (phiCoords K ω (xy.2 - xy.1))
  let admDirs := E_set.image dirMap
  -- Step 3: Admissible `B2`, `R` upper bound, and per-direction pair count
  have hadm_B2 : ∀ dir ∈ admDirs,
      IsIntegral ℤ (2 * B2 t₀ ν (phiCoords K ω z) (repF dir)) ∧
      ∀ w : InfinitePlace F, w (B2 t₀ ν (phiCoords K ω z) (repF dir)) ≤
        C_1 * B * placeNorm w (repF dir) := by
    intro dir hdir
    rcases Finset.mem_image.1 hdir with ⟨⟨x, y⟩, hxyE, hxy_dir⟩
    simp only [E_set, Finset.mem_filter, Finset.mem_product] at hxyE
    rcases hxyE with ⟨⟨hxU, hyU⟩, hxy_ne, hdist⟩
    exact step3_adm_B2 K hconj ω hωK hωint hωim U hUK hU_int C_U C_B2 C_1 B
      hCB2_pos rfl hU_add_place hB2_bd z hzK (repV dir) (hrep dir).1
      x y hxU hyU hxy_ne hdist (hxy_dir.trans (hrep dir).2.1.symm)
  have hadm_R_bound : ∀ dir ∈ admDirs, 1 ≤ Rof dir ∧ Rof dir ≤ C_R * B := by
    intro dir hdir
    refine ⟨(hrep dir).2.2.2.2.2.1, ?_⟩
    rcases Finset.mem_image.1 hdir with ⟨⟨x, y⟩, hxyE, hxy_dir⟩
    simp only [E_set, Finset.mem_filter, Finset.mem_product] at hxyE
    rcases hxyE with ⟨⟨hxU, hyU⟩, hxy_ne, _⟩
    exact step3_R_upper K hconj ω hωK hωim U hUK hU_int C_U B κ₂ C_R N₀
      hB_pos hκ₂_pos hCR_pos hN₀_pos (le_max_right _ _) hU_diff_place
      (repV dir) (repQ dir) (repR1 dir) (repR2 dir) (hrep dir).1
      (hrep dir).2.2.1 (hrep dir).2.2.2.1 (hrep dir).2.2.2.2.1 (hrep dir).2.2.2.2.2.1
      (fun w => ((hrep dir).2.2.2.2.2.2 w).1)
      x y hxU hyU hxy_ne (hxy_dir.trans (hrep dir).2.1.symm)
  have hdir_count : ∀ dir ∈ admDirs,
      ((E_set.filter (fun xy => dirMap xy = dir)).card : ℝ) ≤
        C_dir * (P.card : ℝ) / Rof dir ^ (2 * m) := by
    intro dir hdir
    let E_d := E_set.filter (fun xy => dirMap xy = dir)
    let lamFn : ℂ × ℂ → F := fun xy => lamOf (repF dir) (phiCoords K ω (xy.2 - xy.1))
    have hR_ge1 : 1 ≤ Rof dir := (hadm_R_bound dir hdir).1
    have hR_le : Rof dir ≤ C_R * B := (hadm_R_bound dir hdir).2
    have hR_pos : 0 < Rof dir := lt_of_lt_of_le zero_lt_one hR_ge1
    have hlam_card : ((E_d.image lamFn).card : ℝ) ≤ c_F * (C_R * B / Rof dir) ^ m :=
      step3_lam_card K hconj ω hωK hωim U hUK hU_int C_U B c_F κ₂ C_R N₀
        hB_pos hκ₂_pos hN₀_pos (le_max_right _ _) hU_diff_place hcount_int
        (repV dir) (repQ dir) (repR1 dir) (repR2 dir) (hrep dir).1
        (hrep dir).2.2.1 (hrep dir).2.2.2.1 (hrep dir).2.2.2.2.1 hR_ge1 hR_le
        (fun w => ((hrep dir).2.2.2.2.2.2 w).1) E_d fun ⟨x, y⟩ hxy => by
          simp only [E_d, E_set, Finset.mem_filter, Finset.mem_product] at hxy
          exact ⟨hxy.1.1.1, hxy.1.1.2, hxy.2.trans (hrep dir).2.1.symm⟩
    have hfiber_card : ∀ lam ∈ E_d.image lamFn,
        ((E_d.filter (fun xy => lamFn xy = lam)).card : ℝ) ≤ c_F * (C_μ * B / Rof dir) ^ m := by
      intro lam _
      exact step3_fiber_card K hconj ω hωK hωint hωim U hUK hU_int C_U C_G C_DG C_μ B c_F κ₂ N₀
        hCG hCDG_ge1 hCμ_pos hB_pos hcF hκ₂_pos hN₀_pos (le_max_right _ _)
        hU_diff_place hG2_low hwDG_le hcount_int z hzK
        (repV dir) (repQ dir) (repR1 dir) (repR2 dir) (hrep dir).1
        (hrep dir).2.2.1 (hrep dir).2.2.2.1 (hrep dir).2.2.2.2.1 hR_ge1
        (le_trans hR_le (mul_le_mul_of_nonneg_right hCR_le_Cμ (le_of_lt hB_pos)))
        (fun w => ((hrep dir).2.2.2.2.2.2 w).1)
        (E_d.filter (fun xy => lamFn xy = lam)) lam fun ⟨x, y⟩ hxy => by
          simp only [E_d, E_set, Finset.mem_filter, Finset.mem_product] at hxy
          exact ⟨hxy.1.1.1.1, hxy.1.1.1.2, hxy.1.1.2.1, hxy.1.1.2.2,
            hxy.1.2.trans (hrep dir).2.1.symm, hxy.2⟩
    have hsum : (E_d.card : ℝ) = ∑ lam ∈ E_d.image lamFn,
        ((E_d.filter (fun xy => lamFn xy = lam)).card : ℝ) := by
      exact_mod_cast finset_card_eq_sum_fibers E_d lamFn
    have hfib_nn : 0 ≤ c_F * (C_μ * B / Rof dir) ^ m :=
      mul_nonneg (le_of_lt hcF)
        (pow_nonneg (div_nonneg (mul_nonneg (le_of_lt hCμ_pos) (le_of_lt hB_pos))
          (le_of_lt hR_pos)) m)
    calc (E_d.card : ℝ)
        = ∑ lam ∈ E_d.image lamFn, ((E_d.filter (fun xy => lamFn xy = lam)).card : ℝ) := hsum
      _ ≤ ∑ _lam ∈ E_d.image lamFn, (c_F * (C_μ * B / Rof dir) ^ m) :=
          Finset.sum_le_sum hfiber_card
      _ = ((E_d.image lamFn).card : ℝ) * (c_F * (C_μ * B / Rof dir) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (c_F * (C_R * B / Rof dir) ^ m) * (c_F * (C_μ * B / Rof dir) ^ m) :=
          mul_le_mul_of_nonneg_right hlam_card hfib_nn
      _ = c_F ^ 2 * (C_R * C_μ) ^ m * B ^ (2 * m) / Rof dir ^ (2 * m) := by
          have hB2 : B ^ m * B ^ m = B ^ (2 * m) := by rw [← pow_add, two_mul]
          have hR2 : Rof dir ^ m * Rof dir ^ m = Rof dir ^ (2 * m) := by rw [← pow_add, two_mul]
          have hRm_ne : Rof dir ^ m ≠ 0 := ne_of_gt (pow_pos hR_pos m)
          rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, ← hB2, ← hR2]
          field_simp [hRm_ne] <;> ring
      _ = C_dir * (P.card : ℝ) / Rof dir ^ (2 * m) := by rw [hB_pow]
  -- Step 4: Determinant lower bound and dyadic shell packing
  have hdet_lower : ∀ dir₁ ∈ admDirs, ∀ dir₂ ∈ admDirs, dir₁ ≠ dir₂ →
      (denomQ K ω z : ℝ) ≤ N_2DG * ∏ w : InfinitePlace F, w (det2 (repF dir₁) (repF dir₂)) ^ w.mult := by
    intro dir₁ h1 dir₂ h2 hne
    exact step4a_det_lower K hconj ω hωK hωint hωim z (repV dir₁) (repV dir₂)
      (hrep dir₁).1 (hrep dir₂).1 (by rw [(hrep dir₁).2.1, (hrep dir₂).2.1]; exact hne)
      (hadm_B2 dir₁ h1).1 (hadm_B2 dir₂ h2).1
  have hshell_card : ∀ R : ℝ, 1 ≤ R →
      ((admDirs.filter (fun dir => R ≤ Rof dir ∧ Rof dir < 2 * R)).card : ℝ) ≤
        C_pack1 + C_pack2 * R ^ (2 * m) / ((denomQ K ω z : ℝ) * heightH K ω P.card z) := by
    intro R hR1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    let A_R := admDirs.filter (fun dir => R ≤ Rof dir ∧ Rof dir < 2 * R)
    let chartSet : (InfinitePlace F → Bool) → Finset (Option F) := fun χ =>
      A_R.filter (fun dir => ∀ w : InfinitePlace F,
        if χ w then placeNorm w (repF dir) = w (repF dir).2
        else placeNorm w (repF dir) = w (repF dir).1)
    have hcov : A_R ⊆ (Finset.univ : Finset (InfinitePlace F → Bool)).biUnion chartSet := by
      intro dir hdir
      rw [Finset.mem_biUnion]
      let χ : InfinitePlace F → Bool := fun w => decide (w (repF dir).1 < w (repF dir).2)
      refine ⟨χ, Finset.mem_univ _, Finset.mem_filter.2 ⟨hdir, ?_⟩⟩
      intro w
      dsimp [χ]
      by_cases hlt : w (repF dir).1 < w (repF dir).2
      · simp [hlt, placeNorm, max_eq_right (le_of_lt hlt)]
      · simp [hlt, placeNorm, max_eq_left (not_lt.1 hlt)]
    have hchart_bound : ∀ χ : InfinitePlace F → Bool,
        ((chartSet χ).card : ℝ) ≤
          (2 : ℝ) ^ m * (1 + (4 * C_ball * (2 * κ₂) ^ 2) ^ m * N_2DG * R ^ (2 * m) /
            ((denomQ K ω z : ℝ) * heightH K ω P.card z)) := by
      intro χ
      exact step4bc_chart_bound K hconj ω hωK P.card z B C_1 C_G C_ball κ₂ N_2DG R
        hB_pos rfl hC1_pos hCG (le_max_left _ _) (le_max_right _ _)
        hκ₂_pos hN2DG_pos hR_pos hQ_pos hH_pos hG2_low repF A_R
        (fun dir _ => (hrep dir).1)
        (fun dir hdir w => by
          have hlt : Rof dir < 2 * R := (Finset.mem_filter.1 hdir).2.2
          calc placeNorm w (repF dir) ≤ κ₂ * Rof dir := ((hrep dir).2.2.2.2.2.2 w).2
            _ ≤ κ₂ * (2 * R) := mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hκ₂_pos)
            _ = 2 * κ₂ * R := by ring)
        (fun dir hdir w => (hadm_B2 dir (Finset.mem_filter.1 hdir).1).2 w)
        (fun dir₁ h1 dir₂ h2 hne =>
          hdet_lower dir₁ (Finset.mem_filter.1 h1).1 dir₂ (Finset.mem_filter.1 h2).1 hne)
        χ
    have hcard_bi : (A_R.card : ℝ) ≤ ∑ χ : InfinitePlace F → Bool, ((chartSet χ).card : ℝ) := by
      have h1 : A_R.card ≤ ((Finset.univ : Finset (InfinitePlace F → Bool)).biUnion chartSet).card :=
        Finset.card_le_card hcov
      have h2 := le_trans h1 Finset.card_biUnion_le
      exact_mod_cast h2
    have hcard_bool : ((Finset.univ : Finset (InfinitePlace F → Bool)).card : ℝ) = nCharts := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
      push_cast; rfl
    calc (A_R.card : ℝ)
        ≤ ∑ χ : InfinitePlace F → Bool, ((chartSet χ).card : ℝ) := hcard_bi
      _ ≤ ∑ _χ : InfinitePlace F → Bool,
            (2 : ℝ) ^ m * (1 + (4 * C_ball * (2 * κ₂) ^ 2) ^ m * N_2DG * R ^ (2 * m) /
              ((denomQ K ω z : ℝ) * heightH K ω P.card z)) :=
          Finset.sum_le_sum fun χ _ => hchart_bound χ
      _ = nCharts * ((2 : ℝ) ^ m * (1 + (4 * C_ball * (2 * κ₂) ^ 2) ^ m * N_2DG * R ^ (2 * m) /
            ((denomQ K ω z : ℝ) * heightH K ω P.card z))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_bool]
      _ = C_pack1 + C_pack2 * R ^ (2 * m) / ((denomQ K ω z : ℝ) * heightH K ω P.card z) := by
          dsimp [C_pack1, C_pack2]; ring
  -- Step 5: Dyadic summation and conclusion
  have hQH_pos : 0 < (denomQ K ω z : ℝ) * heightH K ω P.card z := mul_pos hQ_pos hH_pos
  have hB_log : Real.log B = (1 / (d : ℝ)) * Real.log (P.card : ℝ) := by
    dsimp only [B]
    rw [Real.log_rpow hn_pos]
  have hE_upper : (E_set.card : ℝ) ≤
      C_5 * (P.card : ℝ) + C_6 * (P.card : ℝ) * L / ((denomQ K ω z : ℝ) * heightH K ω P.card z) :=
    step5_dyadic_sum m d hm_pos hd_pos P.card hn2 B C_R C_dir C_pack1 C_pack2
      ((denomQ K ω z : ℝ) * heightH K ω P.card z) C_log
      hB_ge1 hB_log hCR_ge1 hCdir_pos hCpack1_pos hCpack2_pos hQH_pos rfl
      E_set dirMap Rof hadm_R_bound hdir_count hshell_card
  have hcomb : c_E * Real.sqrt L ≤
      C_5 + C_6 * L / ((denomQ K ω z : ℝ) * heightH K ω P.card z) := by
    have h1 := le_trans hE_lower hE_upper
    have hL1 : (P.card : ℝ) * (c_E * Real.sqrt L) = c_E * (P.card : ℝ) * Real.sqrt L := by ring
    have hR1 : (P.card : ℝ) * (C_5 + C_6 * L / ((denomQ K ω z : ℝ) * heightH K ω P.card z)) =
        C_5 * (P.card : ℝ) + C_6 * (P.card : ℝ) * L / ((denomQ K ω z : ℝ) * heightH K ω P.card z) := by
      ring
    have h2 : (P.card : ℝ) * (c_E * Real.sqrt L) ≤
        (P.card : ℝ) * (C_5 + C_6 * L / ((denomQ K ω z : ℝ) * heightH K ω P.card z)) := by
      linarith
    exact le_of_mul_le_mul_left h2 hn_pos
  have hC5_half : C_5 ≤ (c_E / 2) * Real.sqrt L := by
    have h1 : 2 * C_5 ≤ Real.sqrt L * c_E := (div_le_iff₀ hcE_pos).1 hsqrtL_ge2
    have h2 : (c_E / 2) * Real.sqrt L = (Real.sqrt L * c_E) / 2 := by ring
    linarith
  have hhalf_le : (c_E / 2) * Real.sqrt L ≤
      C_6 * L / ((denomQ K ω z : ℝ) * heightH K ω P.card z) := by
    have hsplit_cE : c_E * Real.sqrt L = (c_E / 2) * Real.sqrt L + (c_E / 2) * Real.sqrt L := by ring
    linarith
  have hmul_QH : (c_E / 2) * Real.sqrt L * ((denomQ K ω z : ℝ) * heightH K ω P.card z) ≤ C_6 * L :=
    (le_div_iff₀ hQH_pos).1 hhalf_le
  have hL_eq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt (le_of_lt hL_pos)).symm
  have hmul_sqrt : Real.sqrt L * ((c_E / 2) * ((denomQ K ω z : ℝ) * heightH K ω P.card z)) ≤
      Real.sqrt L * (C_6 * Real.sqrt L) := by
    calc Real.sqrt L * ((c_E / 2) * ((denomQ K ω z : ℝ) * heightH K ω P.card z))
        = (c_E / 2) * Real.sqrt L * ((denomQ K ω z : ℝ) * heightH K ω P.card z) := by ring
      _ ≤ C_6 * L := hmul_QH
      _ = Real.sqrt L * (C_6 * Real.sqrt L) := by linear_combination C_6 * hL_eq
  have hcancel := le_of_mul_le_mul_left hmul_sqrt hsqrtL_pos
  have hdiv : (denomQ K ω z : ℝ) * heightH K ω P.card z ≤ (C_6 * Real.sqrt L) / (c_E / 2) :=
    (le_div_iff₀ (div_pos hcE_pos (by norm_num))).2 (by rw [mul_comm]; exact hcancel)
  calc (denomQ K ω z : ℝ) * heightH K ω P.card z
      ≤ (C_6 * Real.sqrt L) / (c_E / 2) := hdiv
    _ = J * Real.sqrt L := by dsimp [J]; field_simp [ne_of_gt hcE_pos] <;> ring

end

end PlanarDistinctDistances
