-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Proofs.Thm56Setup

/-!
# Theorem 5.6 Step 4 — Bounded Multiplicity & `u = (y - z) / (x - z)` Contradiction

Proves Step 4 of Theorem 5.6:
1. `step4_unique_pair_bound`: if two distinct core points `x, y ∈ 𝒪_K` have `|σ x|, |σ y| ≤ M B`,
   satisfy the Archimedean bound `c_lo * max B |σ z| ≤ |σ(x - z)| ≤ c_hi * max B |σ z|` (and same for `y`),
   satisfy the small-prime valuation bound `∑_{P ∈ 𝒟} max(0, v_P(x - z)) log N(P) ≤ (1/(4d)) log X`,
   and have identical valuations `v_P(y - z) = v_P(x - z)` for every `P ∉ 𝒟`, then
   `Q(z) H(z) ≤ C₄ * X^{1/4}`.
2. `step4_dist_multiplicity_bound`: at a single pin `z` with `X ≤ Q(z) H(z) < 2 X`, `X ≤ J √L`,
   every distance among remaining survivors `S ⊆ coreIntSet K ω M P` has bounded multiplicity
   `C_alloc(K, ω, M, J, η, c_lo, c_hi)`, yielding `|S| ≤ C_alloc * D(P)`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors Classical
open NumberField IsDedekindDomain

namespace PlanarDistinctDistances

noncomputable section

/-! ### 1. Coordinates in `K = F(ω)`, degree `d = 2m`, and embedding extensions -/

private lemma coe_algebraMap_realSubfield (K : IntermediateField ℚ ℂ) (a : realSubfield K) :
    ((algebraMap (realSubfield K) K a : K) : ℂ) = (a : ℂ) := rfl

private lemma coord_decomp (ω z : ℂ) (hωim : ω.im ≠ 0) :
    z = (coord₁ ω z : ℂ) + (coord₂ ω z : ℂ) * ω := by
  apply Complex.ext
  · simp [coord₁, coord₂]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, coord₂]
    exact (div_mul_cancel₀ z.im hωim).symm

private lemma coord₂_eq_div (ω z : ℂ) (hωim : ω.im ≠ 0) :
    (coord₂ ω z : ℂ) = (z - conj z) / (ω - conj ω) := by
  have hden : ω - conj ω ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at him
    exact hωim (by linarith)
  rw [eq_div_iff hden]
  apply Complex.ext
  · simp [coord₂]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, sub_self, mul_zero, zero_mul,
      add_zero, sub_neg_eq_add, coord₂]
    field_simp

private lemma coords_mem_realSubfield (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {z : ℂ} (hzK : z ∈ K) :
    (coord₁ ω z : ℂ) ∈ realSubfield K ∧ (coord₂ ω z : ℂ) ∈ realSubfield K := by
  have h2K : (coord₂ ω z : ℂ) ∈ K := by
    rw [coord₂_eq_div ω z hωim]
    exact K.div_mem (K.sub_mem hzK (hconj z hzK)) (K.sub_mem hωK (hconj ω hωK))
  have h2 : (coord₂ ω z : ℂ) ∈ realSubfield K := ⟨h2K, Complex.ofReal_im _⟩
  have h1eq : (coord₁ ω z : ℂ) = z - (coord₂ ω z : ℂ) * ω := by
    have hd := coord_decomp ω z hωim
    linear_combination -hd
  have h1K : (coord₁ ω z : ℂ) ∈ K := by
    rw [h1eq]
    exact K.sub_mem hzK (K.mul_mem h2K hωK)
  exact ⟨⟨h1K, Complex.ofReal_im _⟩, h2⟩

private lemma phiCoords_spec (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) {z : ℂ} (hzK : z ∈ K) :
    ((phiCoords K ω z).1 : ℂ) = (coord₁ ω z : ℂ) ∧
    ((phiCoords K ω z).2 : ℂ) = (coord₂ ω z : ℂ) := by
  have h := coords_mem_realSubfield K hconj ω hωK hωim hzK
  simp only [phiCoords, dif_pos h, true_and]

private lemma phiCoords_decomp_K (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) (v : K) :
    v = algebraMap (realSubfield K) K (phiCoords K ω (v : ℂ)).1 +
        algebraMap (realSubfield K) K (phiCoords K ω (v : ℂ)).2 * ⟨ω, hωK⟩ := by
  obtain ⟨h1, h2⟩ := phiCoords_spec K hconj ω hωK hωim v.2
  apply Subtype.ext
  change (v : ℂ) = ((phiCoords K ω (v : ℂ)).1 : ℂ) + ((phiCoords K ω (v : ℂ)).2 : ℂ) * ω
  rw [h1, h2]
  exact coord_decomp ω (v : ℂ) hωim

private lemma phiCoords_unique (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (a b : realSubfield K) :
    phiCoords K ω ((a : ℂ) + (b : ℂ) * ω) = (a, b) := by
  have hzK : (a : ℂ) + (b : ℂ) * ω ∈ K := K.add_mem a.2.1 (K.mul_mem b.2.1 hωK)
  obtain ⟨h1, h2⟩ := phiCoords_spec K hconj ω hωK hωim hzK
  have ha_im : (a : ℂ).im = 0 := a.2.2
  have hb_im : (b : ℂ).im = 0 := b.2.2
  have hc2 : coord₂ ω ((a : ℂ) + (b : ℂ) * ω) = (b : ℂ).re := by
    simp only [coord₂, Complex.add_im, ha_im, zero_add, Complex.mul_im, hb_im, zero_mul, add_zero]
    exact mul_div_cancel_right₀ (b : ℂ).re hωim
  have hc1 : coord₁ ω ((a : ℂ) + (b : ℂ) * ω) = (a : ℂ).re := by
    simp only [coord₁, hc2, Complex.add_re, Complex.mul_re, hb_im, zero_mul, sub_zero,
      add_sub_cancel_right]
  ext : 1
  · apply Subtype.ext
    rw [h1, hc1]
    exact Complex.ext rfl (by simp [ha_im])
  · apply Subtype.ext
    rw [h2, hc2]
    exact Complex.ext rfl (by simp [hb_im])

private lemma conjEquiv_algebraMap_realSubfield (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (a : realSubfield K) :
    conjEquiv K hconj (algebraMap (realSubfield K) K a) = algebraMap (realSubfield K) K a := by
  apply Subtype.ext
  change conj (a : ℂ) = (a : ℂ)
  exact Complex.conj_eq_iff_im.mpr a.2.2

private lemma conjInt_algebraMap_realSubfield (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (a : 𝓞 (realSubfield K)) :
    conjInt K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) =
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) a := by
  apply Subtype.ext
  change conjEquiv K hconj (algebraMap (𝓞 K) K (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a)) =
    algebraMap (𝓞 K) K (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a)
  have h1 : algebraMap (𝓞 K) K (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) =
      algebraMap (realSubfield K) K (algebraMap (𝓞 (realSubfield K)) (realSubfield K) a) := by
    apply Subtype.ext
    rfl
  rw [h1]
  exact conjEquiv_algebraMap_realSubfield K hconj _

private lemma finrank_realSubfield_K (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    Module.finrank (realSubfield K) K = 2 := by
  let e : (realSubfield K × realSubfield K) ≃ₗ[realSubfield K] K :=
    { toFun := fun p => algebraMap (realSubfield K) K p.1 +
        algebraMap (realSubfield K) K p.2 * ⟨ω, hωK⟩
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        rw [Algebra.smul_def, map_mul, map_mul]
        ring
      invFun := fun v => phiCoords K ω (v : ℂ)
      left_inv := fun p => by
        change phiCoords K ω ((p.1 : ℂ) + (p.2 : ℂ) * ω) = p
        exact phiCoords_unique K hconj ω hωK hωim p.1 p.2
      right_inv := fun v => (phiCoords_decomp_K K hconj ω hωK hωim v).symm }
  have h := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

private lemma finrank_K_eq_two_mul (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0) :
    Module.finrank ℚ K = 2 * Module.finrank ℚ (realSubfield K) := by
  haveI : FiniteDimensional (realSubfield K) K := FiniteDimensional.right ℚ (realSubfield K) K
  have h := Module.finrank_mul_finrank ℚ (realSubfield K) K
  rw [finrank_realSubfield_K K hconj ω hωK hωim] at h
  omega

private lemma exists_embedding_extending (K : IntermediateField ℚ ℂ) (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (ρ : realSubfield K →+* ℂ) :
    ∃ σ : K →+* ℂ, ∀ a : realSubfield K, σ (algebraMap (realSubfield K) K a) = ρ a := by
  let s : realSubfield K := ⟨ω + conj ω, K.add_mem hωK (hconj ω hωK), by simp⟩
  let p : realSubfield K := ⟨ω * conj ω, K.mul_mem hωK (hconj ω hωK), by simp; ring⟩
  let c : ℂ := (ρ s) ^ 2 - 4 * ρ p
  let r : ℂ := if c = 0 then ρ s / 2 else (ρ s + Complex.exp (Complex.log c / 2)) / 2
  have hr : r ^ 2 = ρ s * r - ρ p := by
    by_cases hc : c = 0
    · simp only [r, if_pos hc]
      have hsq : (ρ s) ^ 2 - 4 * ρ p = 0 := hc
      linear_combination -hsq / 4
    · simp only [r, if_neg hc]
      have ht : (Complex.exp (Complex.log c / 2)) ^ 2 = c := by
        rw [← Complex.exp_nat_mul]
        push_cast
        rw [mul_div_cancel₀ _ (two_ne_zero), Complex.exp_log hc]
      have hce : (Complex.exp (Complex.log c / 2)) ^ 2 - ((ρ s) ^ 2 - 4 * ρ p) = 0 :=
        sub_eq_zero.mpr ht
      linear_combination hce / 4
  have hωsq : ω * ω = (s : ℂ) * ω - (p : ℂ) := by
    change ω * ω = (ω + conj ω) * ω - ω * conj ω
    ring
  let σ : K →+* ℂ :=
    { toFun := fun v => ρ (phiCoords K ω (v : ℂ)).1 + ρ (phiCoords K ω (v : ℂ)).2 * r
      map_one' := by
        have h1 : phiCoords K ω ((1 : K) : ℂ) = (1, 0) := by
          have := phiCoords_unique K hconj ω hωK hωim 1 0
          simpa using this
        rw [h1]
        simp
      map_zero' := by
        have h0 : phiCoords K ω ((0 : K) : ℂ) = (0, 0) := by
          have := phiCoords_unique K hconj ω hωK hωim 0 0
          simpa using this
        rw [h0]
        simp
      map_add' := fun v w => by
        set v₁ := (phiCoords K ω (v : ℂ)).1
        set v₂ := (phiCoords K ω (v : ℂ)).2
        set w₁ := (phiCoords K ω (w : ℂ)).1
        set w₂ := (phiCoords K ω (w : ℂ)).2
        have hv : (v : ℂ) = (v₁ : ℂ) + (v₂ : ℂ) * ω := by
          simpa [v₁, v₂, coe_algebraMap_realSubfield] using
            congrArg Subtype.val (phiCoords_decomp_K K hconj ω hωK hωim v)
        have hw : (w : ℂ) = (w₁ : ℂ) + (w₂ : ℂ) * ω := by
          simpa [w₁, w₂, coe_algebraMap_realSubfield] using
            congrArg Subtype.val (phiCoords_decomp_K K hconj ω hωK hωim w)
        have hvw : ((v + w : K) : ℂ) = ((v₁ + w₁ : realSubfield K) : ℂ) +
            ((v₂ + w₂ : realSubfield K) : ℂ) * ω := by
          change (v : ℂ) + (w : ℂ) = ((v₁ : ℂ) + (w₁ : ℂ)) + ((v₂ : ℂ) + (w₂ : ℂ)) * ω
          rw [hv, hw]; ring
        rw [hvw, phiCoords_unique K hconj ω hωK hωim (v₁ + w₁) (v₂ + w₂)]
        simp only [map_add]
        ring
      map_mul' := fun v w => by
        set v₁ := (phiCoords K ω (v : ℂ)).1
        set v₂ := (phiCoords K ω (v : ℂ)).2
        set w₁ := (phiCoords K ω (w : ℂ)).1
        set w₂ := (phiCoords K ω (w : ℂ)).2
        have hv : (v : ℂ) = (v₁ : ℂ) + (v₂ : ℂ) * ω := by
          simpa [v₁, v₂, coe_algebraMap_realSubfield] using
            congrArg Subtype.val (phiCoords_decomp_K K hconj ω hωK hωim v)
        have hw : (w : ℂ) = (w₁ : ℂ) + (w₂ : ℂ) * ω := by
          simpa [w₁, w₂, coe_algebraMap_realSubfield] using
            congrArg Subtype.val (phiCoords_decomp_K K hconj ω hωK hωim w)
        let a' : realSubfield K := v₁ * w₁ - v₂ * w₂ * p
        let b' : realSubfield K := v₁ * w₂ + v₂ * w₁ + v₂ * w₂ * s
        have hvw : ((v * w : K) : ℂ) = (a' : ℂ) + (b' : ℂ) * ω := by
          change (v : ℂ) * (w : ℂ) = ((v₁ : ℂ) * (w₁ : ℂ) - (v₂ : ℂ) * (w₂ : ℂ) * (p : ℂ)) +
            ((v₁ : ℂ) * (w₂ : ℂ) + (v₂ : ℂ) * (w₁ : ℂ) + (v₂ : ℂ) * (w₂ : ℂ) * (s : ℂ)) * ω
          rw [hv, hw]
          linear_combination (v₂ : ℂ) * (w₂ : ℂ) * hωsq
        rw [hvw, phiCoords_unique K hconj ω hωK hωim a' b']
        simp only [a', b', map_add, map_sub, map_mul]
        linear_combination -(ρ v₂ * ρ w₂) * hr }
  refine ⟨σ, fun a => ?_⟩
  change ρ (phiCoords K ω (a : ℂ)).1 + ρ (phiCoords K ω (a : ℂ)).2 * r = ρ a
  have ha : phiCoords K ω (a : ℂ) = (a, 0) := by
    have := phiCoords_unique K hconj ω hωK hωim a 0
    simpa using this
  rw [ha]
  simp

/-! ### 2. Additive valuation `ordP` and conjugation invariance -/

private lemma valuation_eq_ofAdd_neg_ordP {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    P.valuation L x =
      ((Multiplicative.ofAdd (-ordP P x) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  unfold ordP
  simp [hx]

private lemma ordP_eq_iff {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) (k : ℤ) :
    ordP P x = k ↔
      P.valuation L x =
        ((Multiplicative.ofAdd (-k) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [valuation_eq_ofAdd_neg_ordP P hx, WithZero.coe_inj]
  constructor
  · intro h; rw [h]
  · intro h
    have h1 := Multiplicative.ofAdd.injective h
    omega

private lemma ordP_le_iff {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) (k : ℤ) :
    k ≤ ordP P x ↔
      P.valuation L x ≤
        ((Multiplicative.ofAdd (-k) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [valuation_eq_ofAdd_neg_ordP P hx, WithZero.coe_le_coe]
  simp

private lemma ordP_neg {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) (x : L) :
    ordP P (-x) = ordP P x := by
  by_cases hx : x = 0
  · subst hx; simp [ordP]
  · rw [ordP_eq_iff P (neg_ne_zero.mpr hx), Valuation.map_neg, valuation_eq_ofAdd_neg_ordP P hx]

private lemma ordP_mul {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordP P (x * y) = ordP P x + ordP P y := by
  rw [ordP_eq_iff P (mul_ne_zero hx hy), map_mul, valuation_eq_ofAdd_neg_ordP P hx,
    valuation_eq_ofAdd_neg_ordP P hy, ← WithZero.coe_mul, ← ofAdd_add, neg_add]

private lemma ordP_div {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordP P (x / y) = ordP P x - ordP P y := by
  have h := ordP_mul P (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  omega

private lemma valuation_add_le_max {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) (x y : L) :
    P.valuation L (x + y) ≤ max (P.valuation L x) (P.valuation L y) :=
  (P.valuation L).map_add_le_max' x y

private lemma valuation_sub_le_max {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) (x y : L) :
    P.valuation L (x - y) ≤ max (P.valuation L x) (P.valuation L y) := by
  rw [sub_eq_add_neg]
  exact (valuation_add_le_max P x (-y)).trans (by rw [Valuation.map_neg])

private lemma valuation_add_eq_of_lt {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) {x y : L} (h : P.valuation L x < P.valuation L y) :
    P.valuation L (x + y) = P.valuation L y := by
  apply le_antisymm
  · exact (valuation_add_le_max P x y).trans (max_le h.le le_rfl)
  · by_contra hlt
    push_neg at hlt
    have heq : y = (x + y) + (-x) := by ring
    have hle : P.valuation L y ≤ max (P.valuation L (x + y)) (P.valuation L (-x)) := by
      conv_lhs => rw [heq]
      exact valuation_add_le_max P (x + y) (-x)
    rw [Valuation.map_neg] at hle
    exact (max_lt hlt h).not_ge hle

private lemma valuation_sub_eq_of_lt {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) {x y : L} (h : P.valuation L x < P.valuation L y) :
    P.valuation L (x - y) = P.valuation L y := by
  rw [sub_eq_add_neg, valuation_add_eq_of_lt P (by rwa [Valuation.map_neg]), Valuation.map_neg]

private lemma mem_pow_iff_valuation_le {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) (e : ℕ) :
    r ∈ P.asIdeal ^ e ↔
      P.valuation L (algebraMap (𝓞 L) L r) ≤
        ((Multiplicative.ofAdd (-(e : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact (P.intValuation_le_pow_iff_mem r e).symm

private lemma valuation_algebraMap_le_one {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    P.valuation L (algebraMap (𝓞 L) L r) ≤ 1 := by
  have h := (mem_pow_iff_valuation_le P r 0).mp (by simp)
  simpa using h

private lemma ordP_algebraMap_nonneg {L : Type*} [Field L] [NumberField L]
    (P : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    0 ≤ ordP P (algebraMap (𝓞 L) L r) := by
  by_cases hr : algebraMap (𝓞 L) L r = 0
  · rw [hr]; simp [ordP]
  · rw [ordP_le_iff P hr]
    simpa using valuation_algebraMap_le_one P r

private lemma conjPrime_valuation (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (P : HeightOneSpectrum (𝓞 K)) (x : K) :
    (conjPrime K hconj P).valuation K (conjEquiv K hconj x) = P.valuation K x := by
  have hsurj : Function.Surjective (conjInt K hconj).toRingHom := (conjInt K hconj).surjective
  have hmap_ideal : Ideal.map (conjInt K hconj).toRingHom P.asIdeal =
      (conjPrime K hconj P).asIdeal := by
    ext a
    rw [Ideal.mem_map_iff_of_surjective _ hsurj]
    constructor
    · rintro ⟨b, hb, rfl⟩
      change conjInt K hconj (conjInt K hconj b) ∈ P.asIdeal
      rwa [conjInt_invol]
    · intro ha
      refine ⟨conjInt K hconj a, ha, conjInt_invol K hconj a⟩
  have hpow : ∀ (e : ℕ) (a : 𝓞 K),
      a ∈ P.asIdeal ^ e ↔ conjInt K hconj a ∈ (conjPrime K hconj P).asIdeal ^ e := by
    intro e a
    rw [← hmap_ideal, ← Ideal.map_pow]
    constructor
    · exact fun ha => Ideal.mem_map_of_mem _ ha
    · intro ha
      rw [Ideal.mem_map_iff_of_surjective _ hsurj] at ha
      obtain ⟨b, hb, hba⟩ := ha
      have : b = a := (conjInt K hconj).injective hba
      rwa [← this]
  have hint : ∀ a : 𝓞 K,
      (conjPrime K hconj P).valuation K (conjEquiv K hconj (algebraMap (𝓞 K) K a)) =
        P.valuation K (algebraMap (𝓞 K) K a) := by
    intro a
    have hcoe : conjEquiv K hconj (algebraMap (𝓞 K) K a) =
        algebraMap (𝓞 K) K (conjInt K hconj a) := rfl
    rw [hcoe]
    by_cases ha : a = 0
    · subst ha; simp
    · have haK : algebraMap (𝓞 K) K a ≠ 0 := by
        intro h; exact ha (Subtype.ext h)
      have hcaK : algebraMap (𝓞 K) K (conjInt K hconj a) ≠ 0 := by
        intro h
        have h0 : conjInt K hconj a = 0 := Subtype.ext h
        exact ha ((conjInt K hconj).injective (h0.trans (map_zero _).symm))
      have h1 : 0 ≤ ordP P (algebraMap (𝓞 K) K a) := ordP_algebraMap_nonneg P a
      have h2 : 0 ≤ ordP (conjPrime K hconj P) (algebraMap (𝓞 K) K (conjInt K hconj a)) :=
        ordP_algebraMap_nonneg (conjPrime K hconj P) (conjInt K hconj a)
      have hle_iff : ∀ e : ℕ,
          (e : ℤ) ≤ ordP P (algebraMap (𝓞 K) K a) ↔
            (e : ℤ) ≤ ordP (conjPrime K hconj P) (algebraMap (𝓞 K) K (conjInt K hconj a)) := by
        intro e
        rw [ordP_le_iff P haK, ordP_le_iff (conjPrime K hconj P) hcaK,
          ← mem_pow_iff_valuation_le, ← mem_pow_iff_valuation_le]
        exact hpow e a
      have heq_ord : ordP (conjPrime K hconj P) (algebraMap (𝓞 K) K (conjInt K hconj a)) =
          ordP P (algebraMap (𝓞 K) K a) := by
        have hle1 : ordP P (algebraMap (𝓞 K) K a) ≤
            ordP (conjPrime K hconj P) (algebraMap (𝓞 K) K (conjInt K hconj a)) := by
          have hk := (hle_iff (ordP P (algebraMap (𝓞 K) K a)).toNat).mp (by omega)
          omega
        have hle2 : ordP (conjPrime K hconj P) (algebraMap (𝓞 K) K (conjInt K hconj a)) ≤
            ordP P (algebraMap (𝓞 K) K a) := by
          have hk := (hle_iff
            (ordP (conjPrime K hconj P) (algebraMap (𝓞 K) K (conjInt K hconj a))).toNat).mpr
            (by omega)
          omega
        omega
      rw [valuation_eq_ofAdd_neg_ordP (conjPrime K hconj P) hcaK,
        valuation_eq_ofAdd_neg_ordP P haK, heq_ord]
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  rw [map_div₀, map_div₀, map_div₀, hint a, hint b]

private lemma ordP_conjEquiv (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (P : HeightOneSpectrum (𝓞 K)) (x : K) :
    ordP P (conjEquiv K hconj x) = ordP (conjPrime K hconj P) x := by
  by_cases hx : x = 0
  · subst hx; simp [ordP]
  · have hcx : conjEquiv K hconj x ≠ 0 := by
      intro h; exact hx ((conjEquiv K hconj).injective (by simpa using h))
    rw [ordP_eq_iff P hcx]
    have hval := conjPrime_valuation K hconj (conjPrime K hconj P) x
    rw [conjPrime_invol] at hval
    rw [hval, valuation_eq_ofAdd_neg_ordP (conjPrime K hconj P) hx]

/-! ### 3. Norms, infinite places, and embeddings -/

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_prod_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))

private lemma isIntegral_natCast' {A : Type*} [CommRing A] (n : ℕ) :
    IsIntegral ℤ (n : A) := by
  have h : IsIntegral ℤ (algebraMap ℤ A (n : ℤ)) := isIntegral_algebraMap
  simpa using h

private lemma natAbs_cast_eq_abs_ratCast (z : ℤ) :
    (z.natAbs : ℝ) = |((z : ℚ) : ℝ)| := by
  rw [Rat.cast_intCast]
  rcases Int.natAbs_eq z with h | h
  · have hR : (z : ℝ) = (z.natAbs : ℝ) := by
      simpa using congrArg (fun k : ℤ => (k : ℝ)) h
    rw [hR, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hR : (z : ℝ) = -(z.natAbs : ℝ) := by
      simpa using congrArg (fun k : ℤ => (k : ℝ)) h
    rw [hR, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma coe_algebraMap_norm {L : Type*} [Field L] [NumberField L] (a : 𝓞 L) :
    ((Algebra.norm ℤ a : ℤ) : ℚ) = Algebra.norm ℚ (algebraMap (𝓞 L) L a) := by
  let b := RingOfIntegers.basis L
  have hb_li : LinearIndependent ℚ (fun i => algebraMap (𝓞 L) L (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let D : ℕ := ∏ i, (g i).den
    have hD : (D : ℚ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ => (g i).den_pos.ne'
    let c : _ → ℤ := fun i => (g i).num * ((D / (g i).den : ℕ) : ℤ)
    have hc : ∀ i, (D : ℚ) * g i = (c i : ℚ) := by
      intro i
      have hdvd : (g i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden : ((g i).den : ℚ) ≠ 0 := by exact_mod_cast (g i).den_pos.ne'
      have hdiv : ((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hq : g i * ((g i).den : ℚ) = ((g i).num : ℚ) := by
        calc g i * ((g i).den : ℚ)
            = ((g i).num : ℚ) / ((g i).den : ℚ) * ((g i).den : ℚ) :=
              congrArg (· * ((g i).den : ℚ)) (Rat.num_div_den (g i)).symm
          _ = ((g i).num : ℚ) := div_mul_cancel₀ _ hden
      dsimp only [c]
      push_cast
      have hmul : (D : ℚ) * g i * ((g i).den : ℚ) =
          ((g i).num : ℚ) * ((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ) := by
        calc (D : ℚ) * g i * ((g i).den : ℚ)
            = (D : ℚ) * (g i * ((g i).den : ℚ)) := by ring
          _ = (D : ℚ) * ((g i).num : ℚ) := by rw [hq]
          _ = ((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ) * ((g i).num : ℚ) := by rw [hdiv]
          _ = ((g i).num : ℚ) * ((D / (g i).den : ℕ) : ℚ) * ((g i).den : ℚ) := by ring
      exact mul_right_cancel₀ hden hmul
    have hsum : ∑ i, c i • b i = 0 := by
      apply Subtype.val_injective
      change algebraMap (𝓞 L) L (∑ i, c i • b i) = 0
      rw [map_sum]
      have h1 : (D : ℚ) • (∑ i, g i • algebraMap (𝓞 L) L (b i)) = 0 := by
        rw [hg, smul_zero]
      rw [Finset.smul_sum] at h1
      convert h1 using 2 with i
      rw [smul_smul, hc i, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
    have hci := Fintype.linearIndependent_iff.mp b.linearIndependent c hsum
    intro i
    have h0 : (D : ℚ) * g i = 0 := by rw [hc i, hci i]; simp
    exact (mul_eq_zero.mp h0).resolve_left hD
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 L)) = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank L]
  let bQ : Module.Basis _ ℚ L := basisOfLinearIndependentOfCardEqFinrank hb_li hcard
  rw [Algebra.norm_eq_matrix_det b a, Algebra.norm_eq_matrix_det bQ (algebraMap (𝓞 L) L a)]
  change (Int.castRingHom ℚ) (Matrix.det _) = Matrix.det _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
  rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply]
  simp only [LinearMap.toMatrix_apply]
  change ((b.repr (a * b j) i : ℤ) : ℚ) = bQ.repr (algebraMap (𝓞 L) L a * bQ j) i
  have hbj : bQ j = algebraMap (𝓞 L) L (b j) := by simp [bQ]
  have hrepr : algebraMap (𝓞 L) L (a * b j) =
      ∑ k, ((b.repr (a * b j) k : ℤ) : ℚ) • bQ k := by
    conv_lhs => rw [← b.sum_repr (a * b j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
    simp [bQ]
  rw [hbj, ← map_mul, hrepr, map_sum]
  simp only [Finsupp.finset_sum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma absNorm_span_natCast {L : Type*} [Field L] [NumberField L] (c : ℕ) :
    Ideal.absNorm (Ideal.span {(c : 𝓞 L)}) = c ^ Module.finrank ℚ L := by
  rw [Ideal.absNorm_span_singleton]
  have hc : (c : 𝓞 L) = algebraMap ℤ (𝓞 L) (c : ℤ) := by simp
  rw [hc, Algebra.norm_algebraMap, RingOfIntegers.rank L]
  simp [Int.natAbs_pow]

private lemma card_fiber_infinitePlace {L : Type*} [Field L] [NumberField L]
    (w : InfinitePlace L) :
    (Finset.univ.filter (fun σ : L →+* ℂ => InfinitePlace.mk σ = w)).card = w.mult := by
  have hconj_invol : ∀ τ : L →+* ℂ,
      ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := by
    intro τ
    ext x
    exact Complex.conj_conj (τ x)
  have hmem : ∀ σ : L →+* ℂ,
      σ ∈ Finset.univ.filter (fun σ : L →+* ℂ => InfinitePlace.mk σ = w) ↔
        σ = w.embedding ∨ σ = ComplexEmbedding.conjugate w.embedding := by
    intro σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_lhs => rw [← InfinitePlace.mk_embedding w]
    rw [InfinitePlace.mk_eq_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [← h, hconj_invol])
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [h, hconj_invol])
  have hreal_iff : w.IsReal ↔ ComplexEmbedding.conjugate w.embedding = w.embedding := by
    constructor
    · rintro ⟨φ, hφ, hφw⟩
      have hφc : ComplexEmbedding.conjugate φ = φ := ComplexEmbedding.isReal_iff.mp hφ
      have hmk : InfinitePlace.mk φ = InfinitePlace.mk w.embedding :=
        hφw.trans (InfinitePlace.mk_embedding w).symm
      rcases InfinitePlace.mk_eq_iff.mp hmk with h | h
      · rw [← h, hφc]
      · rw [hφc] at h; rw [← h, hφc]
    · intro h
      exact ⟨w.embedding, ComplexEmbedding.isReal_iff.mpr h, InfinitePlace.mk_embedding w⟩
  by_cases hr : w.IsReal
  · have hconj : ComplexEmbedding.conjugate w.embedding = w.embedding := hreal_iff.mp hr
    have hset : Finset.univ.filter (fun σ : L →+* ℂ => InfinitePlace.mk σ = w) =
        {w.embedding} := by
      ext σ
      rw [hmem, hconj, Finset.mem_singleton, or_self]
    rw [hset, Finset.card_singleton]
    simp [InfinitePlace.mult, hr]
  · have hne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := by
      intro h
      exact hr (hreal_iff.mpr h.symm)
    have hset : Finset.univ.filter (fun σ : L →+* ℂ => InfinitePlace.mk σ = w) =
        {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext σ
      rw [hmem, Finset.mem_insert, Finset.mem_singleton]
    rw [hset, Finset.card_pair hne]
    simp [InfinitePlace.mult, hr]

private lemma card_embeddings_eq_finrank (L : Type*) [Field L] [NumberField L] :
    Fintype.card (L →+* ℂ) = Module.finrank ℚ L := by
  have h1 : (Finset.univ : Finset (L →+* ℂ)).card =
      ∑ w : InfinitePlace L,
        (Finset.univ.filter (fun σ : L →+* ℂ => InfinitePlace.mk σ = w)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun σ : L →+* ℂ => InfinitePlace.mk σ)
      (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h1
  rw [h1]
  simp_rw [card_fiber_infinitePlace]
  exact InfinitePlace.sum_mult_eq

private lemma prod_embeddings_eq_abs_norm {L : Type*} [Field L] [NumberField L] (x : L) :
    ∏ σ : L →+* ℂ, ‖σ x‖ = |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← NumberField.InfinitePlace.prod_eq_abs_norm x]
  symm
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun σ : L →+* ℂ => InfinitePlace.mk σ) (f := fun σ => ‖σ x‖)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : L →+* ℂ => InfinitePlace.mk σ = w),
      ‖σ x‖ = w x := by
    intro σ hσ
    have heq : InfinitePlace.mk σ = w := (Finset.mem_filter.mp hσ).2
    rw [← heq]
    rfl
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_fiber_infinitePlace]

/-! ### 4. Proof of `step4_unique_pair_bound` -/

theorem step4_unique_pair_bound
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (M c_lo c_hi : ℝ) (hM : 1 ≤ M) (hclo : 0 < c_lo) (hchi : 1 ≤ c_hi) :
    ∃ C₄ : ℝ, 0 < C₄ ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (X : ℝ), 1 ≤ X →
      ∀ (z : ℂ) (hzK : z ∈ K) (𝒟 : Finset (HeightOneSpectrum (𝓞 K)))
        (x y : ℂ) (hxK : x ∈ K) (hyK : y ∈ K),
        x ≠ y →
        IsIntegral ℤ (⟨x, hxK⟩ : K) →
        IsIntegral ℤ (⟨y, hyK⟩ : K) →
        (let B := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
         (∀ σ : K →+* ℂ, ‖σ ⟨x, hxK⟩‖ ≤ M * B ∧ ‖σ ⟨y, hyK⟩‖ ≤ M * B) ∧
         (∀ σ : K →+* ℂ,
           c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ ‖σ (⟨x, hxK⟩ - ⟨z, hzK⟩)‖ ∧
           ‖σ (⟨x, hxK⟩ - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖ ∧
           c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ ‖σ (⟨y, hyK⟩ - ⟨z, hzK⟩)‖ ∧
           ‖σ (⟨y, hyK⟩ - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖) ∧
         (∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P (⟨x, hxK⟩ - ⟨z, hzK⟩)) : ℝ) *
             Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤
           (1 / (4 * (Module.finrank ℚ K : ℝ))) * Real.log X) ∧
         (∀ P : HeightOneSpectrum (𝓞 K), P ∉ 𝒟 →
           ordP P (⟨y, hyK⟩ - ⟨z, hzK⟩) = ordP P (⟨x, hxK⟩ - ⟨z, hzK⟩))) →
        (denomQ K ω z : ℝ) * heightH K ω n z ≤ C₄ * X ^ ((1 : ℝ) / 4) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le zero_lt_one hchi
  let F := realSubfield K
  let d := Module.finrank ℚ K
  let m := Module.finrank ℚ F
  have hd_eq : d = 2 * m := finrank_K_eq_two_mul K hconj ω hωK hωim
  have hm_pos : 0 < m := Module.finrank_pos
  have hd_pos : 0 < d := by omega
  have hωintK : IsIntegral ℤ (⟨ω, hωK⟩ : K) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).mp hωint
  let ωO : 𝓞 K := ⟨⟨ω, hωK⟩, hωintK⟩
  let δ_ω : 𝓞 K := ωO - conjInt K hconj ωO
  have hδ_ne : (δ_ω : K) ≠ 0 := by
    intro h
    have hc : ω - conj ω = 0 := congrArg Subtype.val h
    have him := congrArg Complex.im hc
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at him
    exact hωim (by linarith)
  have hδO_ne : δ_ω ≠ 0 := fun h => hδ_ne (by simp [h])
  let f₀ : ℕ := Ideal.absNorm (Ideal.span {δ_ω})
  have hf₀_pos : 0 < f₀ := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hbot := Ideal.absNorm_eq_zero_iff.mp h0
    exact hδO_ne (Ideal.span_singleton_eq_bot.mp hbot)
  have hf₀_div : ∃ t : 𝓞 K, (f₀ : 𝓞 K) = δ_ω * t :=
    Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {δ_ω}))
  obtain ⟨t_δ, ht_δ⟩ := hf₀_div
  let C_u : ℝ := 1 + c_hi / c_lo
  have hCu_pos : 0 < C_u := by positivity
  let C_z : ℝ := M + 2 * M * C_u ^ (d - 1)
  have hCz_pos : 0 < C_z := by positivity
  let M_inv : ℝ := ∑ τ : K →+* ℂ, ‖τ (δ_ω : K)‖⁻¹
  have hMinv_nonneg : 0 ≤ M_inv := Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  let M_ω : ℝ := ∑ τ : K →+* ℂ, ‖τ ⟨ω, hωK⟩‖
  have hMω_nonneg : 0 ≤ M_ω := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C_H0 : ℝ := max 1 (max (2 * C_z * M_inv) (C_z * (1 + 2 * M_inv * M_ω)))
  have hCH0_ge : 1 ≤ C_H0 := le_max_left _ _
  have hCH0_pos : 0 < C_H0 := lt_of_lt_of_le zero_lt_one hCH0_ge
  let C₄ : ℝ := ((f₀ : ℝ) * C_u ^ d * C_H0) ^ m
  have hC₄_pos : 0 < C₄ := by
    have hf₀R : (0 : ℝ) < (f₀ : ℝ) := by exact_mod_cast hf₀_pos
    positivity
  refine ⟨C₄, hC₄_pos, ?_⟩
  intro n hn X hX z hzK 𝒟 x y hxK hyK hxy hxint hyint hhyp
  dsimp only at hhyp
  obtain ⟨hbox, harch, hsmall, hord_eq⟩ := hhyp
  set B : ℝ := (n : ℝ) ^ ((1 : ℝ) / d)
  set κ : ℝ := 1 / (4 * (d : ℝ))
  have hκ_pos : 0 < κ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hn_pos _
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hXκ_ge : 1 ≤ X ^ κ := Real.one_le_rpow hX hκ_pos.le
  let xK : K := ⟨x, hxK⟩
  let yK : K := ⟨y, hyK⟩
  let zK : K := ⟨z, hzK⟩
  let xO : 𝓞 K := ⟨xK, hxint⟩
  let yO : 𝓞 K := ⟨yK, hyint⟩
  have hxz_ne : xK - zK ≠ 0 := by
    intro h0
    have hlow := (harch K.val.toRingHom).1
    rw [h0, map_zero, norm_zero] at hlow
    have hpos : 0 < c_lo * max B ‖K.val.toRingHom zK‖ :=
      mul_pos hclo (lt_of_lt_of_le hB_pos (le_max_left _ _))
    linarith
  have hyz_ne : yK - zK ≠ 0 := by
    intro h0
    have hlow := (harch K.val.toRingHom).2.2.1
    rw [h0, map_zero, norm_zero] at hlow
    have hpos : 0 < c_lo * max B ‖K.val.toRingHom zK‖ :=
      mul_pos hclo (lt_of_lt_of_le hB_pos (le_max_left _ _))
    linarith
  let u : K := (yK - zK) / (xK - zK)
  have h1u_ne : 1 - u ≠ 0 := by
    intro h0
    have hu1 : u = 1 := (sub_eq_zero.mp h0).symm
    have hyeq : yK - zK = xK - zK := by
      have := congrArg (· * (xK - zK)) hu1
      simpa [u, div_mul_cancel₀ _ hxz_ne] using this
    have hxyK : yK = xK := sub_left_inj.mp hyeq
    exact hxy (congrArg Subtype.val hxyK).symm
  -- Archimedean bound on `1 - u`
  have h1u_bound : ∀ σ : K →+* ℂ, ‖σ (1 - u)‖ ≤ C_u := by
    intro σ
    have hσ := harch σ
    have hmax_pos : 0 < max B ‖σ zK‖ := lt_of_lt_of_le hB_pos (le_max_left _ _)
    have hden_pos : 0 < ‖σ (xK - zK)‖ := lt_of_lt_of_le (mul_pos hclo hmax_pos) hσ.1
    have hu_le : ‖σ u‖ ≤ c_hi / c_lo := by
      simp only [u, map_div₀, norm_div]
      rw [div_le_div_iff₀ hden_pos hclo]
      calc ‖σ (yK - zK)‖ * c_lo
          ≤ (c_hi * max B ‖σ zK‖) * c_lo := mul_le_mul_of_nonneg_right hσ.2.2.2 hclo.le
        _ = c_hi * (c_lo * max B ‖σ zK‖) := by ring
        _ ≤ c_hi * ‖σ (xK - zK)‖ := mul_le_mul_of_nonneg_left hσ.1 hchi_pos.le
    calc ‖σ (1 - u)‖ = ‖(1 : ℂ) - σ u‖ := by simp
      _ ≤ ‖(1 : ℂ)‖ + ‖σ u‖ := norm_sub_le _ _
      _ ≤ 1 + c_hi / c_lo := by rw [norm_one]; linarith
  -- Denominator ideal `I_den`
  let e : HeightOneSpectrum (𝓞 K) → ℕ := fun P => (ordP P (xK - zK)).toNat
  let I_den : Ideal (𝓞 K) := ∏ P ∈ 𝒟, P.asIdeal ^ (e P)
  have hIden_ne_bot : I_den ≠ ⊥ := by
    change (∏ P ∈ 𝒟, P.asIdeal ^ (e P)) ≠ 0
    rw [Finset.prod_ne_zero_iff]
    intro P _
    exact pow_ne_zero (e P) P.ne_bot
  have hIden_norm_pos : (0 : ℝ) < (Ideal.absNorm I_den : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hIden_ne_bot)
  have hIden_norm_le : (Ideal.absNorm I_den : ℝ) ≤ X ^ κ := by
    have hprod_nat : Ideal.absNorm I_den = ∏ P ∈ 𝒟, Ideal.absNorm P.asIdeal ^ (e P) := by
      simp only [I_den, map_prod, map_pow]
    have hlog : Real.log (Ideal.absNorm I_den : ℝ) ≤ κ * Real.log X := by
      rw [hprod_nat]
      push_cast
      rw [Real.log_prod (fun P _ => pow_ne_zero _ (by
        exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot))]
      calc ∑ P ∈ 𝒟, Real.log ((Ideal.absNorm P.asIdeal : ℝ) ^ e P)
          = ∑ P ∈ 𝒟, (e P : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
            refine Finset.sum_congr rfl fun P _ => Real.log_pow _ _
        _ = ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P (xK - zK)) : ℝ) *
              Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
            refine Finset.sum_congr rfl fun P _ => ?_
            congr 1
            dsimp only [e]
            rcases le_total 0 (ordP P (xK - zK)) with hle | hle
            · rw [Int.cast_zero, max_eq_right (by exact_mod_cast hle)]
              have : ((ordP P (xK - zK)).toNat : ℤ) = ordP P (xK - zK) := Int.toNat_of_nonneg hle
              exact_mod_cast this
            · rw [Int.cast_zero, max_eq_left (by exact_mod_cast hle)]
              have : (ordP P (xK - zK)).toNat = 0 := Int.toNat_eq_zero.mpr hle
              simp [this]
        _ ≤ κ * Real.log X := hsmall
    calc (Ideal.absNorm I_den : ℝ)
        = Real.exp (Real.log (Ideal.absNorm I_den : ℝ)) := (Real.exp_log hIden_norm_pos).symm
      _ ≤ Real.exp (κ * Real.log X) := Real.exp_le_exp.mpr hlog
      _ = X ^ κ := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  -- Every `r ∈ I_den` clears `(1 - u)` into `𝓞 K`
  have hclear : ∀ r ∈ I_den, ∃ c : 𝓞 K, algebraMap (𝓞 K) K c = (1 - u) * algebraMap (𝓞 K) K r := by
    intro r hr
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K)
    intro P
    rw [map_mul]
    by_cases hP : P ∈ 𝒟
    · have h1_le : (1 : WithZero (Multiplicative ℤ)) ≤
          ((Multiplicative.ofAdd (e P : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
        rw [← WithZero.coe_one, ← ofAdd_zero, WithZero.coe_le_coe]
        simp [-ofAdd_zero]
      have hu_le : P.valuation K u ≤
          ((Multiplicative.ofAdd (e P : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
        have hx_le : P.valuation K xK ≤ 1 := valuation_algebraMap_le_one P xO
        have hy_le : P.valuation K yK ≤ 1 := valuation_algebraMap_le_one P yO
        by_cases hz1 : P.valuation K zK ≤ 1
        · have hyz_le : P.valuation K (yK - zK) ≤ 1 :=
            (valuation_sub_le_max P yK zK).trans (max_le hy_le hz1)
          have hxz_ge :
              ((Multiplicative.ofAdd (-(e P : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
                P.valuation K (xK - zK) := by
            rw [valuation_eq_ofAdd_neg_ordP P hxz_ne, WithZero.coe_le_coe]
            simp
            dsimp only [e]; omega
          have hxz_vpos : (0 : WithZero (Multiplicative ℤ)) < P.valuation K (xK - zK) :=
            lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff (P.valuation K)).mpr hxz_ne).symm
          simp only [u, map_div₀]
          rw [div_le_iff₀ hxz_vpos]
          calc P.valuation K (yK - zK) ≤ 1 := hyz_le
            _ = ((Multiplicative.ofAdd (e P : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) *
                  ((Multiplicative.ofAdd (-(e P : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
                rw [← WithZero.coe_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, WithZero.coe_one]
            _ ≤ ((Multiplicative.ofAdd (e P : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) *
                  P.valuation K (xK - zK) := by
                gcongr
        · push_neg at hz1
          have hxz_eq : P.valuation K (xK - zK) = P.valuation K zK :=
            valuation_sub_eq_of_lt P (lt_of_le_of_lt hx_le hz1)
          have hyz_eq : P.valuation K (yK - zK) = P.valuation K zK :=
            valuation_sub_eq_of_lt P (lt_of_le_of_lt hy_le hz1)
          have hz_vne : P.valuation K zK ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hz1)
          have hu1 : P.valuation K u = 1 := by
            simp only [u, map_div₀, hxz_eq, hyz_eq, div_self hz_vne]
          rw [hu1]
          exact h1_le
      have h1u_le : P.valuation K (1 - u) ≤
          ((Multiplicative.ofAdd (e P : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
        (valuation_sub_le_max P 1 u).trans (max_le (by simpa using h1_le) hu_le)
      have hr_pow : r ∈ P.asIdeal ^ (e P) := by
        have hle : I_den ≤ P.asIdeal ^ (e P) := by
          dsimp only [I_den]
          rw [← Finset.mul_prod_erase 𝒟 (fun Q => Q.asIdeal ^ (e Q)) hP]
          exact Ideal.mul_le_inf.trans inf_le_left
        exact hle hr
      have hr_le : P.valuation K (algebraMap (𝓞 K) K r) ≤
          ((Multiplicative.ofAdd (-(e P : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) :=
        (mem_pow_iff_valuation_le P r (e P)).mp hr_pow
      calc P.valuation K (1 - u) * P.valuation K (algebraMap (𝓞 K) K r)
          ≤ ((Multiplicative.ofAdd (e P : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) *
              ((Multiplicative.ofAdd (-(e P : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
            gcongr
        _ = 1 := by
            rw [← WithZero.coe_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, WithZero.coe_one]
    · have heq := hord_eq P hP
      have hv_eq : P.valuation K (yK - zK) = P.valuation K (xK - zK) := by
        rw [valuation_eq_ofAdd_neg_ordP P hyz_ne, valuation_eq_ofAdd_neg_ordP P hxz_ne, heq]
      have hxz_vne : P.valuation K (xK - zK) ≠ 0 := (Valuation.ne_zero_iff (P.valuation K)).mpr hxz_ne
      have hu1 : P.valuation K u = 1 := by
        simp only [u, map_div₀, hv_eq, div_self hxz_vne]
      have h1u_le : P.valuation K (1 - u) ≤ 1 :=
        (valuation_sub_le_max P 1 u).trans (max_le (by simp) hu1.le)
      exact mul_le_one' h1u_le (valuation_algebraMap_le_one P r)
  -- Numerator integral ideal `I_num = (1 - u) * I_den`
  let I_num : Ideal (𝓞 K) :=
    { carrier := { c | ∃ r ∈ I_den, algebraMap (𝓞 K) K c = (1 - u) * algebraMap (𝓞 K) K r }
      add_mem' := by
        rintro c₁ c₂ ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
        refine ⟨r₁ + r₂, I_den.add_mem hr₁ hr₂, ?_⟩
        rw [map_add, map_add, h₁, h₂, mul_add]
      zero_mem' := ⟨0, I_den.zero_mem, by simp⟩
      smul_mem' := by
        rintro s c ⟨r, hr, hcr⟩
        refine ⟨s * r, I_den.mul_mem_left s hr, ?_⟩
        change algebraMap (𝓞 K) K (s * c) = (1 - u) * algebraMap (𝓞 K) K (s * r)
        rw [map_mul, map_mul, hcr]
        ring }
  have hInum_ne_bot : I_num ≠ ⊥ := by
    intro hbot
    apply hIden_ne_bot
    rw [Submodule.eq_bot_iff]
    intro r hr
    obtain ⟨c, hc⟩ := hclear r hr
    have hc_mem : c ∈ I_num := ⟨r, hr, hc⟩
    rw [hbot, Submodule.mem_bot] at hc_mem
    rw [hc_mem, map_zero] at hc
    have hr0 : algebraMap (𝓞 K) K r = 0 := (mul_eq_zero.mp hc.symm).resolve_left h1u_ne
    exact Subtype.ext hr0
  let a : ℕ := Ideal.absNorm I_num
  have ha_pos : 0 < a := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hInum_ne_bot)
  have ha_R_ge : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
  -- Relate `a = |N(1 - u)| * N(I_den)` by clearing denominator of `1 - u`
  obtain ⟨p_num, q_den, hq_mem, h1u_frac⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (1 - u)
  have hq_ne : q_den ≠ 0 := by
    try rw [mem_nonZeroDivisors_iff_ne_zero] at hq_mem
    exact hq_mem
  have hqK_ne : algebraMap (𝓞 K) K q_den ≠ 0 := by
    intro h; exact hq_ne (Subtype.ext h)
  have hideal_eq : Ideal.span {q_den} * I_num = Ideal.span {p_num} * I_den := by
    apply le_antisymm
    · rw [Ideal.mul_le]
      rintro s hs c ⟨r, hr, hcr⟩
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hs
      have hqb : q_den * c = p_num * r := by
        apply Subtype.val_injective
        change algebraMap (𝓞 K) K (q_den * c) = algebraMap (𝓞 K) K (p_num * r)
        rw [map_mul, map_mul, hcr, ← h1u_frac, ← mul_assoc,
          mul_comm (algebraMap (𝓞 K) K q_den), div_mul_cancel₀ _ hqK_ne]
      have heq : q_den * k * c = (p_num * k) * r := by
        calc q_den * k * c = k * (q_den * c) := by ring
          _ = k * (p_num * r) := by rw [hqb]
          _ = (p_num * k) * r := by ring
      rw [heq]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) hr
    · rw [Ideal.mul_le]
      rintro s hs r hr
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hs
      obtain ⟨c, hcr⟩ := hclear r hr
      have hc_mem : c ∈ I_num := ⟨r, hr, hcr⟩
      have hpr : p_num * r = q_den * c := by
        apply Subtype.val_injective
        change algebraMap (𝓞 K) K (p_num * r) = algebraMap (𝓞 K) K (q_den * c)
        rw [map_mul, map_mul, hcr, ← h1u_frac, ← mul_assoc,
          mul_comm (algebraMap (𝓞 K) K q_den), div_mul_cancel₀ _ hqK_ne]
      have heq : p_num * k * r = (q_den * k) * c := by
        calc p_num * k * r = k * (p_num * r) := by ring
          _ = k * (q_den * c) := by rw [hpr]
          _ = (q_den * k) * c := by ring
      rw [heq]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) hc_mem
  have ha_eq : (a : ℝ) = |(Algebra.norm ℚ (1 - u) : ℝ)| * (Ideal.absNorm I_den : ℝ) := by
    have hnorm_eq : Ideal.absNorm (Ideal.span {q_den}) * a =
        Ideal.absNorm (Ideal.span {p_num}) * Ideal.absNorm I_den := by
      have h := congrArg Ideal.absNorm hideal_eq
      simpa only [map_mul] using h
    have hq_norm : (Ideal.absNorm (Ideal.span {q_den}) : ℝ) =
        |(Algebra.norm ℚ (algebraMap (𝓞 K) K q_den) : ℝ)| := by
      rw [Ideal.absNorm_span_singleton, ← coe_algebraMap_norm q_den]
      exact natAbs_cast_eq_abs_ratCast (Algebra.norm ℤ q_den)
    have hp_norm : (Ideal.absNorm (Ideal.span {p_num}) : ℝ) =
        |(Algebra.norm ℚ (algebraMap (𝓞 K) K p_num) : ℝ)| := by
      rw [Ideal.absNorm_span_singleton, ← coe_algebraMap_norm p_num]
      exact natAbs_cast_eq_abs_ratCast (Algebra.norm ℤ p_num)
    have hq_norm_ne : |(Algebra.norm ℚ (algebraMap (𝓞 K) K q_den) : ℝ)| ≠ 0 := by
      rw [← hq_norm]
      have hne : Ideal.span {q_den} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hq_ne
      exact_mod_cast mt Ideal.absNorm_eq_zero_iff.mp hne
    have h1u_norm : |(Algebra.norm ℚ (1 - u) : ℝ)| =
        |(Algebra.norm ℚ (algebraMap (𝓞 K) K p_num) : ℝ)| /
          |(Algebra.norm ℚ (algebraMap (𝓞 K) K q_den) : ℝ)| := by
      have hmul_K : (1 - u) * algebraMap (𝓞 K) K q_den = algebraMap (𝓞 K) K p_num := by
        rw [← h1u_frac, div_mul_cancel₀ _ hqK_ne]
      have hmul_Q := congrArg (Algebra.norm ℚ) hmul_K
      rw [map_mul] at hmul_Q
      have hmul_R : |(Algebra.norm ℚ (1 - u) : ℝ)| *
          |(Algebra.norm ℚ (algebraMap (𝓞 K) K q_den) : ℝ)| =
          |(Algebra.norm ℚ (algebraMap (𝓞 K) K p_num) : ℝ)| := by
        rw [← abs_mul, ← Rat.cast_mul, hmul_Q]
      exact eq_div_of_mul_eq hq_norm_ne hmul_R
    rw [h1u_norm]
    have hcast : (Ideal.absNorm (Ideal.span {q_den}) : ℝ) * (a : ℝ) =
        (Ideal.absNorm (Ideal.span {p_num}) : ℝ) * (Ideal.absNorm I_den : ℝ) := by
      exact_mod_cast hnorm_eq
    rw [hq_norm, hp_norm] at hcast
    rw [div_mul_eq_mul_div, eq_div_iff hq_norm_ne, mul_comm]
    exact hcast
  -- Norm bounds on `1 - u` and `a`
  have hnorm_1u_pos : 0 < |(Algebra.norm ℚ (1 - u) : ℝ)| := by
    rw [← prod_embeddings_eq_abs_norm]
    exact Finset.prod_pos fun σ _ => norm_pos_iff.mpr (by rw [map_ne_zero]; exact h1u_ne)
  have hnorm_1u_le : |(Algebra.norm ℚ (1 - u) : ℝ)| ≤ C_u ^ d := by
    rw [← prod_embeddings_eq_abs_norm]
    calc ∏ σ : K →+* ℂ, ‖σ (1 - u)‖
        ≤ ∏ _σ : K →+* ℂ, C_u :=
          finset_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun σ _ => h1u_bound σ)
      _ = C_u ^ Fintype.card (K →+* ℂ) := by simp
      _ = C_u ^ d := by rw [card_embeddings_eq_finrank]
  have ha_le : (a : ℝ) ≤ C_u ^ d * X ^ κ := by
    rw [ha_eq]
    exact mul_le_mul hnorm_1u_le hIden_norm_le hIden_norm_pos.le (by positivity)
  have hnorm_1u_inv : |(Algebra.norm ℚ (1 - u) : ℝ)|⁻¹ ≤ X ^ κ := by
    have h1 : 1 ≤ |(Algebra.norm ℚ (1 - u) : ℝ)| * X ^ κ := by
      calc (1 : ℝ) ≤ (a : ℝ) := ha_R_ge
        _ = |(Algebra.norm ℚ (1 - u) : ℝ)| * (Ideal.absNorm I_den : ℝ) := ha_eq
        _ ≤ |(Algebra.norm ℚ (1 - u) : ℝ)| * X ^ κ :=
          mul_le_mul_of_nonneg_left hIden_norm_le hnorm_1u_pos.le
    calc |(Algebra.norm ℚ (1 - u) : ℝ)|⁻¹
        = |(Algebra.norm ℚ (1 - u) : ℝ)|⁻¹ * 1 := by ring
      _ ≤ |(Algebra.norm ℚ (1 - u) : ℝ)|⁻¹ * (|(Algebra.norm ℚ (1 - u) : ℝ)| * X ^ κ) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hnorm_1u_pos.le)
      _ = X ^ κ := by rw [← mul_assoc, inv_mul_cancel₀ hnorm_1u_pos.ne', one_mul]
  -- Bound on `‖σ (1 - u)‖⁻¹`
  have h1u_inv_bound : ∀ σ : K →+* ℂ, ‖σ (1 - u)‖⁻¹ ≤ C_u ^ (d - 1) * X ^ κ := by
    intro σ
    have hσ_pos : 0 < ‖σ (1 - u)‖ := norm_pos_iff.mpr (by rw [map_ne_zero]; exact h1u_ne)
    have hprod : ‖σ (1 - u)‖ * ∏ τ ∈ Finset.univ.erase σ, ‖τ (1 - u)‖ =
        |(Algebra.norm ℚ (1 - u) : ℝ)| := by
      rw [← prod_embeddings_eq_abs_norm]
      exact Finset.mul_prod_erase Finset.univ (fun τ : K →+* ℂ => ‖τ (1 - u)‖) (Finset.mem_univ σ)
    have hrest : ∏ τ ∈ Finset.univ.erase σ, ‖τ (1 - u)‖ ≤ C_u ^ (d - 1) := by
      calc ∏ τ ∈ Finset.univ.erase σ, ‖τ (1 - u)‖
          ≤ ∏ _τ ∈ Finset.univ.erase σ, C_u :=
            finset_prod_le_prod (Finset.univ.erase σ) _ _ (fun _ _ => norm_nonneg _)
              (fun τ _ => h1u_bound τ)
        _ = C_u ^ (Finset.univ.erase σ).card := by simp
        _ = C_u ^ (d - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              card_embeddings_eq_finrank]
    have heq_inv : ‖σ (1 - u)‖⁻¹ =
        (∏ τ ∈ Finset.univ.erase σ, ‖τ (1 - u)‖) * |(Algebra.norm ℚ (1 - u) : ℝ)|⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hnorm_1u_pos.ne', ← hprod, inv_mul_cancel_left₀ hσ_pos.ne']
    rw [heq_inv]
    exact mul_le_mul hrest hnorm_1u_inv (inv_nonneg.mpr hnorm_1u_pos.le) (by positivity)
  -- Recover `zK = xK + (yK - xK) / (1 - u)` and integrality of `a * zK`
  have hz_recover : zK = xK + (yK - xK) / (1 - u) := by
    have h1u_eq : 1 - u = (xK - yK) / (xK - zK) := by
      dsimp only [u]
      rw [one_sub_div hxz_ne]
      congr 1; ring
    have hxyK_ne : xK - yK ≠ 0 := by
      intro h0
      exact hxy (congrArg Subtype.val (sub_eq_zero.mp h0))
    rw [h1u_eq, div_div_eq_mul_div]
    have hneg : yK - xK = -(xK - yK) := by ring
    rw [hneg, neg_mul, neg_div, mul_div_cancel_left₀ _ hxyK_ne]
    ring
  have ha_div_int : IsIntegral ℤ ((a : K) / (1 - u)) := by
    have ha_mem : (a : 𝓞 K) ∈ I_num := Ideal.absNorm_mem I_num
    obtain ⟨r, _, hcr⟩ := ha_mem
    have heq : (a : K) / (1 - u) = algebraMap (𝓞 K) K r := by
      have hcr' : (a : K) = (1 - u) * algebraMap (𝓞 K) K r := by simpa using hcr
      rw [hcr', mul_div_cancel_left₀ _ h1u_ne]
    rw [heq]
    exact r.2
  have haz_int : IsIntegral ℤ ((a : K) * zK) := by
    have heq : (a : K) * zK = (a : K) * xK + (yK - xK) * ((a : K) / (1 - u)) := by
      conv_lhs => rw [hz_recover]
      ring
    rw [heq]
    exact ((isIntegral_natCast' a).mul hxint).add ((hyint.sub hxint).mul ha_div_int)
  -- Archimedean bound on `zK`
  have hz_bound : ∀ σ : K →+* ℂ, ‖σ zK‖ ≤ C_z * B * X ^ κ := by
    intro σ
    rw [hz_recover, map_add, map_div₀, map_sub]
    calc ‖σ xK + (σ yK - σ xK) / σ (1 - u)‖
        ≤ ‖σ xK‖ + ‖(σ yK - σ xK) / σ (1 - u)‖ := norm_add_le _ _
      _ = ‖σ xK‖ + ‖σ yK - σ xK‖ * ‖σ (1 - u)‖⁻¹ := by rw [norm_div, div_eq_mul_inv]
      _ ≤ M * B + (‖σ yK‖ + ‖σ xK‖) * (C_u ^ (d - 1) * X ^ κ) := by
          refine add_le_add (hbox σ).1 ?_
          exact mul_le_mul (norm_sub_le _ _) (h1u_inv_bound σ)
            (inv_nonneg.mpr (norm_nonneg _)) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ M * B + (M * B + M * B) * (C_u ^ (d - 1) * X ^ κ) := by
          refine add_le_add le_rfl ?_
          exact mul_le_mul_of_nonneg_right (add_le_add (hbox σ).2 (hbox σ).1) (by positivity)
      _ ≤ M * B * X ^ κ + (2 * M * C_u ^ (d - 1)) * B * X ^ κ := by
          have h1 : M * B ≤ M * B * X ^ κ := le_mul_of_one_le_right (by positivity) hXκ_ge
          linarith
      _ = C_z * B * X ^ κ := by dsimp only [C_z]; ring
  -- Bound `denomQ K ω z`
  have hf₀a_mem : ((f₀ * a : ℕ) : 𝓞 F) ∈ denomIdealOf K ω z := by
    obtain ⟨hφ1, hφ2⟩ := phiCoords_spec K hconj ω hωK hωim hzK
    have ht_intC : IsIntegral ℤ (((t_δ : 𝓞 K) : K) : ℂ) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).mpr t_δ.2
    have ht_eqC : (((t_δ : 𝓞 K) : K) : ℂ) = (f₀ : ℂ) / (ω - conj ω) := by
      have h1 : (f₀ : ℂ) = (ω - conj ω) * (((t_δ : 𝓞 K) : K) : ℂ) := by
        let φ : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
        have hmul := congrArg φ ht_δ
        rw [map_natCast, map_mul] at hmul
        have hδC : φ δ_ω = ω - conj ω := by
          change φ (ωO - conjInt K hconj ωO) = ω - conj ω
          rw [map_sub]
          rfl
        rw [hδC] at hmul
        exact hmul
      have hden : ω - conj ω ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at him
        exact hωim (by linarith)
      rw [eq_div_iff hden, mul_comm]
      exact h1.symm
    have haz_intC : IsIntegral ℤ ((a : ℂ) * z) := by
      have h := (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).mpr haz_int
      simpa [zK] using h
    have hac_intC : IsIntegral ℤ ((a : ℂ) * conj z) := by
      have hc : IsIntegral ℤ (conjEquiv K hconj ((a : K) * zK)) :=
        haz_int.map (conjEquiv K hconj).toRingHom.toIntAlgHom
      have h := (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)).mpr hc
      simpa [zK, conjEquiv] using h
    have hz2_int : IsIntegral ℤ (((f₀ * a : ℕ) : ℂ) * ((phiCoords K ω z).2 : ℂ)) := by
      rw [hφ2, coord₂_eq_div ω z hωim]
      have heq : (((f₀ * a : ℕ) : ℂ) * ((z - conj z) / (ω - conj ω))) =
          ((f₀ : ℂ) / (ω - conj ω)) * ((a : ℂ) * z - (a : ℂ) * conj z) := by
        push_cast; ring
      rw [heq, ← ht_eqC]
      exact ht_intC.mul (haz_intC.sub hac_intC)
    have hz1_int : IsIntegral ℤ (((f₀ * a : ℕ) : ℂ) * ((phiCoords K ω z).1 : ℂ)) := by
      have h1eq : ((phiCoords K ω z).1 : ℂ) = z - ((phiCoords K ω z).2 : ℂ) * ω := by
        rw [hφ1, hφ2]
        have hd := coord_decomp ω z hωim
        linear_combination -hd
      rw [h1eq]
      have heq : ((f₀ * a : ℕ) : ℂ) * (z - ((phiCoords K ω z).2 : ℂ) * ω) =
          (f₀ : ℂ) * ((a : ℂ) * z) - (((f₀ * a : ℕ) : ℂ) * ((phiCoords K ω z).2 : ℂ)) * ω := by
        push_cast; ring
      rw [heq]
      exact ((isIntegral_natCast' f₀).mul haz_intC).sub (hz2_int.mul hωint)
    exact ⟨by simpa using hz1_int, by simpa using hz2_int⟩
  have hQ_le : (denomQ K ω z : ℝ) ≤ ((f₀ : ℝ) * C_u ^ d) ^ m * X ^ ((m : ℝ) * κ) := by
    have hspan_le : Ideal.span {((f₀ * a : ℕ) : 𝓞 F)} ≤ denomIdealOf K ω z := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hf₀a_mem
    obtain ⟨J_fac, hJ_fac⟩ := Ideal.dvd_iff_le.mpr hspan_le
    have hdvd : denomQ K ω z ∣ Ideal.absNorm (Ideal.span {((f₀ * a : ℕ) : 𝓞 F)}) := by
      change Ideal.absNorm (denomIdealOf K ω z) ∣ _
      rw [hJ_fac, map_mul]
      exact dvd_mul_right _ _
    have hnorm_span : Ideal.absNorm (Ideal.span {((f₀ * a : ℕ) : 𝓞 F)}) = (f₀ * a) ^ m :=
      absNorm_span_natCast (f₀ * a)
    have hQ_nat : denomQ K ω z ≤ (f₀ * a) ^ m := by
      rw [hnorm_span] at hdvd
      exact Nat.le_of_dvd (pow_pos (mul_pos hf₀_pos ha_pos) m) hdvd
    have hQ_real : (denomQ K ω z : ℝ) ≤ ((f₀ : ℝ) * (a : ℝ)) ^ m := by
      exact_mod_cast hQ_nat
    calc (denomQ K ω z : ℝ)
        ≤ ((f₀ : ℝ) * (a : ℝ)) ^ m := hQ_real
      _ ≤ ((f₀ : ℝ) * (C_u ^ d * X ^ κ)) ^ m := by
          gcongr
      _ = ((f₀ : ℝ) * C_u ^ d) ^ m * (X ^ κ) ^ m := by
          rw [← mul_assoc, mul_pow]
      _ = ((f₀ : ℝ) * C_u ^ d) ^ m * X ^ ((m : ℝ) * κ) := by
          rw [← Real.rpow_natCast (X ^ κ) m, ← Real.rpow_mul hX_pos.le, mul_comm κ]
  -- Bound `heightH K ω n z`
  have hH_le : heightH K ω n z ≤ C_H0 ^ m * X ^ ((m : ℝ) * κ) := by
    have hplace : ∀ w : InfinitePlace F,
        max 1 (placeNorm w (phiCoords K ω z) / B) ≤ C_H0 * X ^ κ := by
      intro w
      have hw_apply : ∀ c : F, w c = ‖w.embedding c‖ := by
        intro c
        conv_lhs => rw [← InfinitePlace.mk_embedding w]
        rfl
      obtain ⟨σ, hσ_ext⟩ := exists_embedding_extending K hconj ω hωK hωim w.embedding
      let σ' : K →+* ℂ := σ.comp (conjEquiv K hconj).toRingHom
      have hσ'_ext : ∀ c : realSubfield K,
          σ' (algebraMap (realSubfield K) K c) = w.embedding c := by
        intro c
        change σ (conjEquiv K hconj (algebraMap (realSubfield K) K c)) = w.embedding c
        rw [conjEquiv_algebraMap_realSubfield, hσ_ext]
      set z₁ := (phiCoords K ω z).1
      set z₂ := (phiCoords K ω z).2
      have hdec := phiCoords_decomp_K K hconj ω hωK hωim zK
      have hσz : σ zK = w.embedding z₁ + w.embedding z₂ * σ ⟨ω, hωK⟩ := by
        conv_lhs => rw [hdec]
        simp only [map_add, map_mul, hσ_ext, z₁, z₂, zK]
      have hσ'z : σ' zK = w.embedding z₁ + w.embedding z₂ * σ' ⟨ω, hωK⟩ := by
        conv_lhs => rw [hdec]
        simp only [map_add, map_mul, hσ'_ext, z₁, z₂, zK]
      have hdiff : σ zK - σ' zK = w.embedding z₂ * σ (δ_ω : K) := by
        have hδ_val : σ (δ_ω : K) = σ ⟨ω, hωK⟩ - σ' ⟨ω, hωK⟩ := by
          change σ (⟨ω, hωK⟩ - conjEquiv K hconj ⟨ω, hωK⟩) = _
          rw [map_sub]
          rfl
        rw [hσz, hσ'z, hδ_val]
        ring
      have hσδ_pos : 0 < ‖σ (δ_ω : K)‖ := norm_pos_iff.mpr (by simpa using hδ_ne)
      have hσδ_inv_le : ‖σ (δ_ω : K)‖⁻¹ ≤ M_inv :=
        Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ (δ_ω : K)‖⁻¹)
          (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ σ)
      have hσω_le : ‖σ ⟨ω, hωK⟩‖ ≤ M_ω :=
        Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ ⟨ω, hωK⟩‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
      have hwz2 : w z₂ ≤ (2 * C_z * M_inv) * B * X ^ κ := by
        have h2eq : ‖w.embedding z₂‖ = ‖σ zK - σ' zK‖ * ‖σ (δ_ω : K)‖⁻¹ := by
          have := congrArg norm hdiff
          rw [norm_mul] at this
          rw [this, mul_inv_cancel_right₀ hσδ_pos.ne']
        rw [hw_apply z₂, h2eq]
        calc ‖σ zK - σ' zK‖ * ‖σ (δ_ω : K)‖⁻¹
            ≤ (‖σ zK‖ + ‖σ' zK‖) * M_inv :=
              mul_le_mul (norm_sub_le _ _) hσδ_inv_le (inv_nonneg.mpr (norm_nonneg _))
                (add_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (C_z * B * X ^ κ + C_z * B * X ^ κ) * M_inv :=
              mul_le_mul_of_nonneg_right (add_le_add (hz_bound σ) (hz_bound σ')) hMinv_nonneg
          _ = (2 * C_z * M_inv) * B * X ^ κ := by ring
      have hwz1 : w z₁ ≤ (C_z * (1 + 2 * M_inv * M_ω)) * B * X ^ κ := by
        have h1eq : w.embedding z₁ = σ zK - w.embedding z₂ * σ ⟨ω, hωK⟩ := by
          linear_combination -hσz
        rw [hw_apply z₁, h1eq]
        calc ‖σ zK - w.embedding z₂ * σ ⟨ω, hωK⟩‖
            ≤ ‖σ zK‖ + ‖w.embedding z₂ * σ ⟨ω, hωK⟩‖ := norm_sub_le _ _
          _ = ‖σ zK‖ + w z₂ * ‖σ ⟨ω, hωK⟩‖ := by rw [norm_mul, hw_apply z₂]
          _ ≤ C_z * B * X ^ κ + ((2 * C_z * M_inv) * B * X ^ κ) * M_ω :=
              add_le_add (hz_bound σ)
                (mul_le_mul hwz2 hσω_le (norm_nonneg _) (by positivity))
          _ = (C_z * (1 + 2 * M_inv * M_ω)) * B * X ^ κ := by ring
      have hpn : placeNorm w (phiCoords K ω z) ≤ C_H0 * B * X ^ κ := by
        unfold placeNorm
        refine max_le ?_ ?_
        · exact hwz1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hB_pos.le)
            (by positivity))
        · exact hwz2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hB_pos.le)
            (by positivity))
      refine max_le (one_le_mul_of_one_le_of_one_le hCH0_ge hXκ_ge) ?_
      rw [div_le_iff₀ hB_pos]
      calc placeNorm w (phiCoords K ω z) ≤ C_H0 * B * X ^ κ := hpn
        _ = C_H0 * X ^ κ * B := by ring
    unfold heightH
    calc ∏ w : InfinitePlace F, max 1 (placeNorm w (phiCoords K ω z) / B) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (C_H0 * X ^ κ) ^ w.mult := by
          refine finset_prod_le_prod Finset.univ _ _
            (fun w _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) ?_
          intro w _
          exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (hplace w) _
      _ = (C_H0 * X ^ κ) ^ (∑ w : InfinitePlace F, w.mult) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (C_H0 * X ^ κ) ^ m := by rw [InfinitePlace.sum_mult_eq]
      _ = C_H0 ^ m * (X ^ κ) ^ m := mul_pow _ _ _
      _ = C_H0 ^ m * X ^ ((m : ℝ) * κ) := by
          rw [← Real.rpow_natCast (X ^ κ) m, ← Real.rpow_mul hX_pos.le, mul_comm κ]
  -- Combine `denomQ` and `heightH`
  have hexp : (m : ℝ) * κ + (m : ℝ) * κ = (1 : ℝ) / 4 := by
    have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h2m_ne : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
    have hd_R : (d : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hd_eq
    dsimp only [κ]
    rw [hd_R]
    calc (m : ℝ) * (1 / (4 * (2 * (m : ℝ)))) + (m : ℝ) * (1 / (4 * (2 * (m : ℝ))))
        = (1 * (2 * (m : ℝ))) / (4 * (2 * (m : ℝ))) := by ring
      _ = (1 : ℝ) / 4 := mul_div_mul_right 1 4 h2m_ne
  calc (denomQ K ω z : ℝ) * heightH K ω n z
      ≤ (((f₀ : ℝ) * C_u ^ d) ^ m * X ^ ((m : ℝ) * κ)) *
          (C_H0 ^ m * X ^ ((m : ℝ) * κ)) :=
        mul_le_mul hQ_le hH_le
          (Finset.prod_nonneg fun _ _ => pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
          (by positivity)
    _ = (((f₀ : ℝ) * C_u ^ d) ^ m * C_H0 ^ m) * (X ^ ((m : ℝ) * κ) * X ^ ((m : ℝ) * κ)) := by
        ring
    _ = C₄ * X ^ ((m : ℝ) * κ + (m : ℝ) * κ) := by
        rw [← mul_pow, ← Real.rpow_add hX_pos]
    _ = C₄ * X ^ ((1 : ℝ) / 4) := by rw [hexp]

/-! ### 5. Helper lemmas for `step4_dist_multiplicity_bound` -/

private lemma mem_primesLE_iff {L : Type*} [Field L] [NumberField L]
    {x : ℝ} (hx : 1 ≤ x) (p : HeightOneSpectrum (𝓞 L)) :
    p ∈ TauCeti.primesLE L x ↔ (Ideal.absNorm p.asIdeal : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hpos : 0 < Ideal.absNorm p.asIdeal :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have hgt1 : 1 < Ideal.absNorm p.asIdeal := by
    have hne1 : Ideal.absNorm p.asIdeal ≠ 1 := by
      intro h1
      rw [Ideal.absNorm_apply] at h1
      change Nat.card (𝓞 L ⧸ p.asIdeal) = 1 at h1
      have hfin : Finite (𝓞 L ⧸ p.asIdeal) := (Nat.card_pos_iff.mp (by omega)).2
      haveI := hfin
      haveI : Fintype (𝓞 L ⧸ p.asIdeal) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at h1
      have h01 : Ideal.Quotient.mk p.asIdeal (1 : 𝓞 L) = 0 :=
        Fintype.card_le_one_iff.mp h1.le _ _
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        ((Ideal.Quotient.eq_zero_iff_mem).mp h01) isUnit_one)
    omega
  have hfloor : Ideal.absNorm p.asIdeal ≤ ⌊x⌋₊ ↔ (Ideal.absNorm p.asIdeal : ℝ) ≤ x :=
    Nat.le_floor_iff hx0
  first
  | (simp [hx, hx0, hxpos, hfloor, hpos, hgt1, p.ne_bot, p.isPrime]; done)
  | simp [TauCeti.primesLE, hx, hx0, hxpos, hfloor, hpos, hgt1, p.ne_bot, p.isPrime]

private def primeBelow (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 (realSubfield K)) where
  asIdeal := P.asIdeal.comap (algebraMap (𝓞 (realSubfield K)) (𝓞 K))
  isPrime := Ideal.comap_isPrime (algebraMap (𝓞 (realSubfield K)) (𝓞 K)) P.asIdeal
  ne_bot := by
    intro hbot
    have hq_ne : Ideal.absNorm P.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot
    have hmem : (Ideal.absNorm P.asIdeal : 𝓞 (realSubfield K)) ∈
        P.asIdeal.comap (algebraMap (𝓞 (realSubfield K)) (𝓞 K)) := by
      change algebraMap (𝓞 (realSubfield K)) (𝓞 K) (Ideal.absNorm P.asIdeal : 𝓞 (realSubfield K)) ∈
        P.asIdeal
      rw [map_natCast]
      exact Ideal.absNorm_mem P.asIdeal
    rw [hbot, Submodule.mem_bot] at hmem
    exact hq_ne (Nat.cast_eq_zero.mp hmem)

private lemma absNorm_le_of_comap_eq (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) (P : HeightOneSpectrum (𝓞 K))
    (hcomap : P.asIdeal.comap (algebraMap (𝓞 (realSubfield K)) (𝓞 K)) = p.asIdeal) :
    Ideal.absNorm p.asIdeal ≤ Ideal.absNorm P.asIdeal := by
  let f : (𝓞 (realSubfield K) ⧸ p.asIdeal) →+* (𝓞 K ⧸ P.asIdeal) :=
    Ideal.Quotient.lift p.asIdeal
      ((Ideal.Quotient.mk P.asIdeal).comp (algebraMap (𝓞 (realSubfield K)) (𝓞 K)))
      (fun a ha => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        rw [← hcomap] at ha
        exact ha)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap]
    change algebraMap (𝓞 (realSubfield K)) (𝓞 K) a ∈ P.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hfa : f (Ideal.Quotient.mk p.asIdeal a) =
        Ideal.Quotient.mk P.asIdeal (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) :=
      Ideal.Quotient.lift_mk p.asIdeal _ _
    exact hfa.symm.trans hx
  have hPne : Ideal.absNorm P.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot
  simp only [Ideal.absNorm_apply] at hPne ⊢
  change Nat.card (𝓞 K ⧸ P.asIdeal) ≠ 0 at hPne
  change Nat.card (𝓞 (realSubfield K) ⧸ p.asIdeal) ≤ Nat.card (𝓞 K ⧸ P.asIdeal)
  haveI : Finite (𝓞 K ⧸ P.asIdeal) := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hPne)).2
  haveI : Fintype (𝓞 K ⧸ P.asIdeal) := Fintype.ofFinite _
  haveI : Finite (𝓞 (realSubfield K) ⧸ p.asIdeal) := Finite.of_injective f hf
  haveI : Fintype (𝓞 (realSubfield K) ⧸ p.asIdeal) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

private lemma mul_conjInt_mem_range (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (a : 𝓞 K) :
    ∃ n₀ : 𝓞 (realSubfield K),
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) n₀ = a * conjInt K hconj a := by
  let y : ℂ := ((a : K) : ℂ) * conj ((a : K) : ℂ)
  have hyK : y ∈ K := K.mul_mem a.1.2 (hconj a.1.1 a.1.2)
  have hyim : y.im = 0 := by simp [y]; ring
  let yF : realSubfield K := ⟨y, hyK, hyim⟩
  have hy_eq : algebraMap (realSubfield K) K yF = ((a * conjInt K hconj a : 𝓞 K) : K) := by
    apply Subtype.ext
    rfl
  have hy_int : IsIntegral ℤ yF := by
    rw [← isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := K), hy_eq]
    exact (a * conjInt K hconj a).2
  refine ⟨⟨yF, hy_int⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl

private lemma primeOver_eq_or_conjPrime (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K)
    {P Q : HeightOneSpectrum (𝓞 K)}
    (h : primeBelow K P = primeBelow K Q) :
    Q = P ∨ Q = conjPrime K hconj P := by
  by_contra hne
  push_neg at hne
  obtain ⟨hQP, hQcP⟩ := hne
  have hQ_not_le_P : ¬ Q.asIdeal ≤ P.asIdeal := fun hle =>
    hQP (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isMaximal.ne_top hle))
  have hQ_not_le_cP : ¬ Q.asIdeal ≤ (conjPrime K hconj P).asIdeal := fun hle =>
    hQcP (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le (conjPrime K hconj P).isMaximal.ne_top hle))
  have hex : ∃ a ∈ Q.asIdeal, a ∉ P.asIdeal ∧ a ∉ (conjPrime K hconj P).asIdeal := by
    obtain ⟨a, haQ, haP⟩ := SetLike.not_le_iff_exists.mp hQ_not_le_P
    by_cases hacP : a ∈ (conjPrime K hconj P).asIdeal
    · obtain ⟨b, hbQ, hbcP⟩ := SetLike.not_le_iff_exists.mp hQ_not_le_cP
      by_cases hbP : b ∈ P.asIdeal
      · refine ⟨a + b, Q.asIdeal.add_mem haQ hbQ, ?_, ?_⟩
        · intro hab
          have : a = (a + b) - b := by ring
          rw [this] at haP
          exact haP (P.asIdeal.sub_mem hab hbP)
        · intro hab
          have : b = (a + b) - a := by ring
          rw [this] at hbcP
          exact hbcP ((conjPrime K hconj P).asIdeal.sub_mem hab hacP)
      · exact ⟨b, hbQ, hbP, hbcP⟩
    · exact ⟨a, haQ, haP, hacP⟩
  obtain ⟨a, haQ, haP, hacP⟩ := hex
  obtain ⟨n₀, hn₀⟩ := mul_conjInt_mem_range K hconj a
  have hn₀_mem_Q : n₀ ∈ (primeBelow K Q).asIdeal := by
    change algebraMap (𝓞 (realSubfield K)) (𝓞 K) n₀ ∈ Q.asIdeal
    rw [hn₀]
    exact Q.asIdeal.mul_mem_right _ haQ
  rw [← h] at hn₀_mem_Q
  have hmul_P : a * conjInt K hconj a ∈ P.asIdeal := by
    rw [← hn₀]
    exact hn₀_mem_Q
  rcases P.isPrime.mem_or_mem hmul_P with h1 | h2
  · exact haP h1
  · exact hacP h2

private lemma primeBelow_conjPrime (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (P : HeightOneSpectrum (𝓞 K)) :
    primeBelow K (conjPrime K hconj P) = primeBelow K P := by
  apply HeightOneSpectrum.ext
  ext a
  change conjInt K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) a) ∈ P.asIdeal ↔
    algebraMap (𝓞 (realSubfield K)) (𝓞 K) a ∈ P.asIdeal
  rw [conjInt_algebraMap_realSubfield]

private lemma primeBelow_splitPrime₀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) :
    primeBelow K (splitPrime₀ K p) = p := by
  apply HeightOneSpectrum.ext
  exact (splitPrime₀_mem_primesOver K p).2.over.symm

private lemma primesOver_eq_pair (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K))) :
    Ideal.primesOver p.asIdeal (𝓞 K) =
      {(splitPrime₀ K p).asIdeal, (splitPrime₁ K hconj p).asIdeal} := by
  ext I
  constructor
  · rintro ⟨hIprime, hIover⟩
    have hIne : I ≠ ⊥ := by
      intro hbot
      apply p.ne_bot
      rw [hIover.over, hbot]
      rw [Submodule.eq_bot_iff]
      intro a ha
      change algebraMap (𝓞 (realSubfield K)) (𝓞 K) a = 0 at ha
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun v : 𝓞 K => ((v : K) : ℂ)) ha
    let Q : HeightOneSpectrum (𝓞 K) := ⟨I, hIprime, hIne⟩
    have hpb : primeBelow K (splitPrime₀ K p) = primeBelow K Q := by
      rw [primeBelow_splitPrime₀]
      apply HeightOneSpectrum.ext
      exact hIover.over
    rcases primeOver_eq_or_conjPrime K hconj hpb with h1 | h2
    · left; exact congrArg HeightOneSpectrum.asIdeal h1
    · right; exact congrArg HeightOneSpectrum.asIdeal h2
  · rintro (rfl | rfl)
    · exact splitPrime₀_mem_primesOver K p
    · refine ⟨(splitPrime₁ K hconj p).isPrime, ⟨?_⟩⟩
      have hpb : primeBelow K (splitPrime₁ K hconj p) = p := by
        dsimp only [splitPrime₁]
        rw [primeBelow_conjPrime, primeBelow_splitPrime₀]
      exact (congrArg HeightOneSpectrum.asIdeal hpb).symm

private lemma conjPrime_eq_self_of_not_isSplitPrime (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (P : HeightOneSpectrum (𝓞 K))
    (hns : ¬ IsSplitPrime (realSubfield K) K (primeBelow K P)) :
    conjPrime K hconj P = P := by
  set p := primeBelow K P
  have hmem0 : P = splitPrime₀ K p ∨ P = splitPrime₁ K hconj p :=
    primeOver_eq_or_conjPrime K hconj (primeBelow_splitPrime₀ K p)
  have h01 : splitPrime₀ K p = splitPrime₁ K hconj p := by
    by_contra hne
    apply hns
    unfold IsSplitPrime
    rw [primesOver_eq_pair K hconj p, Nat.card_coe_set_eq]
    exact Set.ncard_pair (fun h => hne (HeightOneSpectrum.ext h))
  rcases hmem0 with hP0 | hP1
  · rw [hP0]
    exact h01.symm
  · rw [hP1]
    dsimp only [splitPrime₁]
    rw [conjPrime_invol]
    exact h01

private lemma eq_splitPrime₀_or_splitPrime₁ (K : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ K] (hconj : ConjStable K) (P : HeightOneSpectrum (𝓞 K)) :
    P = splitPrime₀ K (primeBelow K P) ∨ P = splitPrime₁ K hconj (primeBelow K P) :=
  primeOver_eq_or_conjPrime K hconj (primeBelow_splitPrime₀ K (primeBelow K P))

private lemma ideal_sup_mul_eq_top {R : Type*} [CommRing R] {I J K : Ideal R}
    (hIJ : I ⊔ J = ⊤) (hIK : I ⊔ K = ⊤) : I ⊔ J * K = ⊤ := by
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ]; exact Submodule.mem_top
  have h2 : (1 : R) ∈ I ⊔ K := by rw [hIK]; exact Submodule.mem_top
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a₂, ha₂, b₂, hb₂, hab₂⟩ := Submodule.mem_sup.mp h2
  have hmem : (1 : R) ∈ I ⊔ J * K := by
    rw [Submodule.mem_sup]
    refine ⟨a₁ * a₂ + a₁ * b₂ + b₁ * a₂,
      I.add_mem (I.add_mem (I.mul_mem_right _ ha₁) (I.mul_mem_right _ ha₁))
        (I.mul_mem_left _ ha₂),
      b₁ * b₂, Ideal.mul_mem_mul hb₁ hb₂, ?_⟩
    calc a₁ * a₂ + a₁ * b₂ + b₁ * a₂ + b₁ * b₂
        = (a₁ + b₁) * (a₂ + b₂) := by ring
      _ = 1 * 1 := by rw [hab₁, hab₂]
      _ = 1 := one_mul 1
  exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one

private lemma ideal_sup_pow_eq_top {R : Type*} [CommRing R] {I J : Ideal R}
    (hIJ : I ⊔ J = ⊤) (n : ℕ) : I ⊔ J ^ n = ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact ideal_sup_mul_eq_top ih hIJ

private lemma ideal_inf_le_mul_of_sup_eq_top {R : Type*} [CommRing R] {I J : Ideal R}
    (hIJ : I ⊔ J = ⊤) : I ⊓ J ≤ I * J := by
  have h1 : (1 : R) ∈ I ⊔ J := by rw [hIJ]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  intro x hx
  have hxI : x ∈ I := hx.1
  have hxJ : x ∈ J := hx.2
  have hxeq : x = a * x + x * b := by
    calc x = (a + b) * x := by rw [hab, one_mul]
      _ = a * x + x * b := by ring
  rw [hxeq]
  exact (I * J).add_mem (Ideal.mul_mem_mul ha hxJ) (Ideal.mul_mem_mul hxI hb)

private lemma ideal_le_prod_pow {L : Type*} [Field L] [NumberField L]
    {I : Ideal (𝓞 L)} {S : Finset (HeightOneSpectrum (𝓞 L))}
    {e : HeightOneSpectrum (𝓞 L) → ℕ}
    (h : ∀ P ∈ S, I ≤ P.asIdeal ^ e P) :
    I ≤ ∏ P ∈ S, P.asIdeal ^ e P := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hPS ih =>
    rw [Finset.prod_insert hPS]
    have hP : I ≤ P.asIdeal ^ e P := h P (Finset.mem_insert_self P S)
    have hS : I ≤ ∏ Q ∈ S, Q.asIdeal ^ e Q := ih (fun Q hQ => h Q (Finset.mem_insert_of_mem hQ))
    have hsup_each : ∀ Q ∈ S, P.asIdeal ^ e P ⊔ Q.asIdeal ^ e Q = ⊤ := by
      intro Q hQ
      have hne : P ≠ Q := fun heq => hPS (heq ▸ hQ)
      have hPQ : P.asIdeal ⊔ Q.asIdeal = ⊤ := by
        by_contra hne_top
        have hle : Q.asIdeal ≤ P.asIdeal := by
          have hmax := P.isMaximal.eq_of_le hne_top le_sup_left
          exact le_sup_right.trans_eq hmax.symm
        exact hne (HeightOneSpectrum.ext (Q.isMaximal.eq_of_le P.isMaximal.ne_top hle).symm)
      have h1 : Q.asIdeal ⊔ P.asIdeal ^ e P = ⊤ :=
        ideal_sup_pow_eq_top (by rw [sup_comm]; exact hPQ) (e P)
      exact ideal_sup_pow_eq_top (by rw [sup_comm]; exact h1) (e Q)
    have hsup_prod : P.asIdeal ^ e P ⊔ (∏ Q ∈ S, Q.asIdeal ^ e Q) = ⊤ := by
      clear hP hS h ih hPS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert Q S' hQS' ihS =>
        rw [Finset.prod_insert hQS']
        exact ideal_sup_mul_eq_top
          (hsup_each Q (Finset.mem_insert_self Q S'))
          (ihS (fun R hR => hsup_each R (Finset.mem_insert_of_mem hR)))
    exact (le_inf hP hS).trans (ideal_inf_le_mul_of_sup_eq_top hsup_prod)

private lemma card_restrict_fiber_le_two (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (ρ : realSubfield K →+* ℂ) :
    (Finset.univ.filter (fun σ : K →+* ℂ => σ.comp (algebraMap (realSubfield K) K) = ρ)).card ≤
      2 := by
  set S := Finset.univ.filter (fun σ : K →+* ℂ => σ.comp (algebraMap (realSubfield K) K) = ρ)
  by_cases hne : S.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne
    have hσ₀_eq : σ₀.comp (algebraMap (realSubfield K) K) = ρ := (Finset.mem_filter.mp hσ₀).2
    have hσ₀_app : ∀ a : realSubfield K, σ₀ (algebraMap (realSubfield K) K a) = ρ a :=
      DFunLike.congr_fun hσ₀_eq
    let σ₁ : K →+* ℂ := σ₀.comp (conjEquiv K hconj).toRingHom
    have hsub : S ⊆ {σ₀, σ₁} := by
      intro σ hσ
      have hσ_eq : σ.comp (algebraMap (realSubfield K) K) = ρ := (Finset.mem_filter.mp hσ).2
      have hσ_app : ∀ a : realSubfield K, σ (algebraMap (realSubfield K) K a) = ρ a :=
        DFunLike.congr_fun hσ_eq
      let s : realSubfield K := ⟨ω + conj ω, K.add_mem hωK (hconj ω hωK), by simp⟩
      let p : realSubfield K := ⟨ω * conj ω, K.mul_mem hωK (hconj ω hωK), by simp; ring⟩
      have hsK : algebraMap (realSubfield K) K s = ⟨ω, hωK⟩ + conjEquiv K hconj ⟨ω, hωK⟩ := by
        apply Subtype.ext; rfl
      have hpK : algebraMap (realSubfield K) K p = ⟨ω, hωK⟩ * conjEquiv K hconj ⟨ω, hωK⟩ := by
        apply Subtype.ext; rfl
      have hquad : (⟨ω, hωK⟩ : K) * ⟨ω, hωK⟩ - algebraMap (realSubfield K) K s * ⟨ω, hωK⟩ +
          algebraMap (realSubfield K) K p = 0 := by
        rw [hsK, hpK]; ring
      have hσ_quad : (σ ⟨ω, hωK⟩ - σ₀ ⟨ω, hωK⟩) * (σ ⟨ω, hωK⟩ - σ₁ ⟨ω, hωK⟩) = 0 := by
        have h1 := congrArg σ hquad
        simp only [map_add, map_sub, map_mul, map_zero] at h1
        have hs1 : σ (algebraMap (realSubfield K) K s) = σ₀ ⟨ω, hωK⟩ + σ₁ ⟨ω, hωK⟩ := by
          calc σ (algebraMap (realSubfield K) K s)
              = ρ s := hσ_app s
            _ = σ₀ (algebraMap (realSubfield K) K s) := (hσ₀_app s).symm
            _ = σ₀ ⟨ω, hωK⟩ + σ₁ ⟨ω, hωK⟩ := by rw [hsK, map_add]; rfl
        have hp1 : σ (algebraMap (realSubfield K) K p) = σ₀ ⟨ω, hωK⟩ * σ₁ ⟨ω, hωK⟩ := by
          calc σ (algebraMap (realSubfield K) K p)
              = ρ p := hσ_app p
            _ = σ₀ (algebraMap (realSubfield K) K p) := (hσ₀_app p).symm
            _ = σ₀ ⟨ω, hωK⟩ * σ₁ ⟨ω, hωK⟩ := by rw [hpK, map_mul]; rfl
        rw [hs1, hp1] at h1
        linear_combination h1
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases mul_eq_zero.mp hσ_quad with hω0 | hω1
      · left
        ext v
        rw [phiCoords_decomp_K K hconj ω hωK hωim v, map_add, map_mul, map_add, map_mul,
          hσ_app, hσ_app, hσ₀_app, hσ₀_app, sub_eq_zero.mp hω0]
      · right
        ext v
        rw [phiCoords_decomp_K K hconj ω hωK hωim v, map_add, map_mul, map_add, map_mul]
        have heq1 : σ (algebraMap (realSubfield K) K (phiCoords K ω (v : ℂ)).1) =
            σ₁ (algebraMap (realSubfield K) K (phiCoords K ω (v : ℂ)).1) := by
          change _ = σ₀ (conjEquiv K hconj (algebraMap (realSubfield K) K _))
          rw [conjEquiv_algebraMap_realSubfield, hσ_app, hσ₀_app]
        have heq2 : σ (algebraMap (realSubfield K) K (phiCoords K ω (v : ℂ)).2) =
            σ₁ (algebraMap (realSubfield K) K (phiCoords K ω (v : ℂ)).2) := by
          change _ = σ₀ (conjEquiv K hconj (algebraMap (realSubfield K) K _))
          rw [conjEquiv_algebraMap_realSubfield, hσ_app, hσ₀_app]
        rw [heq1, heq2, sub_eq_zero.mp hω1]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (by simp only [Finset.card_singleton]; omega))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma prod_max_le_heightH_sq (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (ω : ℂ) (hωK : ω ∈ K) (hωim : ω.im ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hzK : z ∈ K) :
    let B := (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
    let M_ω := ∑ τ : K →+* ℂ, ‖τ ⟨ω, hωK⟩‖
    ∏ σ : K →+* ℂ, max B ‖σ ⟨z, hzK⟩‖ ≤
      ((1 + M_ω) * B) ^ Module.finrank ℚ K * heightH K ω n z ^ 2 := by
  intro B M_ω
  let F := realSubfield K
  have hB_pos : 0 < B := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  have hMω_nonneg : 0 ≤ M_ω := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let restr : (K →+* ℂ) → InfinitePlace F :=
    fun σ => InfinitePlace.mk (σ.comp (algebraMap F K))
  have hterm : ∀ σ : K →+* ℂ,
      max B ‖σ ⟨z, hzK⟩‖ ≤
        ((1 + M_ω) * B) * max 1 (placeNorm (restr σ) (phiCoords K ω z) / B) := by
    intro σ
    have hdec := phiCoords_decomp_K K hconj ω hωK hωim ⟨z, hzK⟩
    have hσω : ‖σ ⟨ω, hωK⟩‖ ≤ M_ω :=
      Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ ⟨ω, hωK⟩‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
    have hz_le : ‖σ ⟨z, hzK⟩‖ ≤ (1 + M_ω) * placeNorm (restr σ) (phiCoords K ω z) := by
      conv_lhs => rw [hdec]
      rw [map_add, map_mul]
      calc ‖σ (algebraMap F K (phiCoords K ω z).1) +
              σ (algebraMap F K (phiCoords K ω z).2) * σ ⟨ω, hωK⟩‖
          ≤ ‖σ (algebraMap F K (phiCoords K ω z).1)‖ +
              ‖σ (algebraMap F K (phiCoords K ω z).2) * σ ⟨ω, hωK⟩‖ := norm_add_le _ _
        _ = (restr σ) (phiCoords K ω z).1 +
              (restr σ) (phiCoords K ω z).2 * ‖σ ⟨ω, hωK⟩‖ := by rw [norm_mul]; rfl
        _ ≤ placeNorm (restr σ) (phiCoords K ω z) +
              placeNorm (restr σ) (phiCoords K ω z) * M_ω := by
            have hnn1 : 0 ≤ (restr σ) (phiCoords K ω z).1 := by
              change 0 ≤ ‖σ (algebraMap F K (phiCoords K ω z).1)‖
              exact norm_nonneg _
            refine add_le_add (le_max_left _ _) ?_
            exact mul_le_mul (le_max_right _ _) hσω (norm_nonneg _)
              (le_trans hnn1 (le_max_left _ _))
        _ = (1 + M_ω) * placeNorm (restr σ) (phiCoords K ω z) := by ring
    refine max_le ?_ ?_
    · calc B = 1 * B := by ring
        _ ≤ (1 + M_ω) * B := by nlinarith
        _ ≤ ((1 + M_ω) * B) * max 1 (placeNorm (restr σ) (phiCoords K ω z) / B) :=
          le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    · calc ‖σ ⟨z, hzK⟩‖
          ≤ (1 + M_ω) * placeNorm (restr σ) (phiCoords K ω z) := hz_le
        _ = ((1 + M_ω) * B) * (placeNorm (restr σ) (phiCoords K ω z) / B) := by
            rw [mul_assoc, mul_comm B, div_mul_cancel₀ _ hB_pos.ne']
        _ ≤ ((1 + M_ω) * B) * max 1 (placeNorm (restr σ) (phiCoords K ω z) / B) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have hfib_card : ∀ w : InfinitePlace F,
      (Finset.univ.filter (fun σ : K →+* ℂ => restr σ = w)).card ≤ 2 * w.mult := by
    intro w
    set fib := Finset.univ.filter (fun σ : K →+* ℂ => restr σ = w)
    set outer := Finset.univ.filter (fun ρ : F →+* ℂ => InfinitePlace.mk ρ = w)
    have hmaps : ∀ σ ∈ fib, σ.comp (algebraMap F K) ∈ outer := by
      intro σ hσ
      simp only [outer, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.mp hσ).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ ρ ∈ outer, (fib.filter (fun σ => σ.comp (algebraMap F K) = ρ)).card
        ≤ ∑ ρ ∈ outer,
            (Finset.univ.filter (fun σ : K →+* ℂ => σ.comp (algebraMap F K) = ρ)).card := by
          refine Finset.sum_le_sum fun ρ _ => Finset.card_le_card ?_
          intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          exact hσ.2
      _ ≤ ∑ _ρ ∈ outer, 2 :=
          Finset.sum_le_sum fun ρ _ => card_restrict_fiber_le_two K hconj ω hωK hωim ρ
      _ = outer.card * 2 := by simp
      _ = 2 * w.mult := by rw [card_fiber_infinitePlace, mul_comm]
  calc ∏ σ : K →+* ℂ, max B ‖σ ⟨z, hzK⟩‖
      ≤ ∏ σ : K →+* ℂ,
          (((1 + M_ω) * B) * max 1 (placeNorm (restr σ) (phiCoords K ω z) / B)) :=
        finset_prod_le_prod Finset.univ _ _
          (fun _ _ => le_trans hB_pos.le (le_max_left _ _)) (fun σ _ => hterm σ)
    _ = ((1 + M_ω) * B) ^ Module.finrank ℚ K *
          ∏ σ : K →+* ℂ, max 1 (placeNorm (restr σ) (phiCoords K ω z) / B) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          card_embeddings_eq_finrank]
    _ ≤ ((1 + M_ω) * B) ^ Module.finrank ℚ K * heightH K ω n z ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := restr) (f := fun σ => max 1 (placeNorm (restr σ) (phiCoords K ω z) / B))
          (fun _ _ => Finset.mem_univ _)]
        unfold heightH
        rw [sq, ← Finset.prod_mul_distrib]
        simp_rw [← sq]
        refine finset_prod_le_prod Finset.univ _ _
          (fun w _ => Finset.prod_nonneg fun _ _ =>
            le_trans zero_le_one (le_max_left _ _)) fun w _ => ?_
        have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => restr σ = w),
            max 1 (placeNorm (restr σ) (phiCoords K ω z) / B) =
              max 1 (placeNorm w (phiCoords K ω z) / B) := by
          intro σ hσ
          rw [(Finset.mem_filter.mp hσ).2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, ← pow_mul, mul_comm w.mult 2]
        exact pow_le_pow_right₀ (le_max_left _ _) (hfib_card w)

private lemma log_le_inv_mul_rpow {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    Real.log u ≤ α⁻¹ * u ^ α := by
  have h1 : Real.log (u ^ α) ≤ u ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)
  rw [Real.log_rpow hu] at h1
  have hcomm : α * Real.log u = Real.log u * α := mul_comm _ _
  have h2 : α * Real.log u ≤ u ^ α := by linarith
  calc Real.log u = α⁻¹ * (α * Real.log u) := by
        rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ ≤ α⁻¹ * u ^ α := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα.le)

private lemma nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-! ### 6. Proof of `step4_dist_multiplicity_bound` -/

theorem step4_dist_multiplicity_bound
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (ω : ℂ) (hωK : ω ∈ K) (hωint : IsIntegral ℤ ω) (hωim : ω.im ≠ 0)
    (M J η c_lo c_hi : ℝ) (hM : 1 ≤ M) (hJ : 1 ≤ J) (hη : 0 < η)
    (hclo : 0 < c_lo) (hchi : 1 ≤ c_hi) :
    ∃ (C_alloc : ℕ) (X₄ : ℝ) (n₄ : ℕ), 0 < C_alloc ∧ 2 ≤ X₄ ∧ 2 ≤ n₄ ∧
      ∀ (P : Finset ℂ), n₄ ≤ P.card →
      ∀ (X : ℝ), X₄ ≤ X → X ≤ J * Real.sqrt (Real.log (2 * P.card)) →
      ∀ (z : ℂ) (hzP : z ∈ P) (hzK : z ∈ K),
        X ≤ (denomQ K ω z : ℝ) * heightH K ω P.card z →
        (denomQ K ω z : ℝ) * heightH K ω P.card z < 2 * X →
      ∀ (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
        (side : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
        (𝒟 : Finset (HeightOneSpectrum (𝓞 K)))
        (S : Finset ℂ),
        (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
          (Ideal.absNorm p.asIdeal : ℝ) ≤ (P.card : ℝ) ^ η) →
        (∀ p ∈ TauCeti.primesLE (realSubfield K) ((P.card : ℝ) ^ η),
          IsSplitPrime (realSubfield K) K p → p ∉ T →
          splitPrime₀ K p ∈ 𝒟 ∧ splitPrime₁ K hconj p ∈ 𝒟) →
        S ⊆ P →
        (∀ x ∈ S, ∃ hxK : x ∈ K,
          x ∈ coreIntSet K ω M P ∧
          (let B := (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
           (∀ σ : K →+* ℂ,
             c_lo * max B ‖σ ⟨z, hzK⟩‖ ≤ ‖σ (⟨x, hxK⟩ - ⟨z, hzK⟩)‖ ∧
             ‖σ (⟨x, hxK⟩ - ⟨z, hzK⟩)‖ ≤ c_hi * max B ‖σ ⟨z, hzK⟩‖) ∧
           (∀ p ∈ T,
             ordP (splitPrimeSide K hconj p (side p)) (⟨x, hxK⟩ - ⟨z, hzK⟩) = 0) ∧
           (∑ Q ∈ 𝒟, (max (0 : ℤ) (ordP Q (⟨x, hxK⟩ - ⟨z, hzK⟩)) : ℝ) *
               Real.log (Ideal.absNorm Q.asIdeal : ℝ) ≤
             (1 / (4 * (Module.finrank ℚ K : ℝ))) * Real.log X))) →
        (S.card : ℝ) ≤ (C_alloc : ℝ) * (D P : ℝ) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hchi_pos : 0 < c_hi := lt_of_lt_of_le zero_lt_one hchi
  obtain ⟨C₄, hC₄_pos, hstep4⟩ :=
    step4_unique_pair_bound K hconj ω hωK hωint hωim M c_lo c_hi hM hclo hchi
  let F := realSubfield K
  let d := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_R_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  let K_max : ℕ := ⌊4 / η⌋₊
  let C_alloc : ℕ := 2 ^ K_max
  have hCalloc_pos : 0 < C_alloc := pow_pos (by norm_num) K_max
  let X₄ : ℝ := max 2 ((C₄ + 1) ^ ((4 : ℝ) / 3))
  have hX₄_ge : 2 ≤ X₄ := le_max_left _ _
  let M_ω : ℝ := ∑ τ : K →+* ℂ, ‖τ ⟨ω, hωK⟩‖
  have hMω_nonneg : 0 ≤ M_ω := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C_norm : ℝ := (c_hi * (1 + M_ω)) ^ d * 2 ^ (d + 2)
  have hCnorm_pos : 0 < C_norm := by positivity
  -- Explicit `n₄` ensuring `(2 * X)^d < n^η` and `C_norm * X^(d+2) ≤ n`
  let α₁ : ℝ := η / (d : ℝ)
  have hα₁_pos : 0 < α₁ := by positivity
  let A₁ : ℝ := (2 * J * Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁)) ^ d
  have hA₁_nonneg : 0 ≤ A₁ := by positivity
  let N₁ : ℕ := ⌈(A₁ + 1) ^ ((2 : ℝ) / η)⌉₊ + 2
  let α₂ : ℝ := (1 : ℝ) / ((d + 2 : ℕ) : ℝ)
  have hα₂_pos : 0 < α₂ := by positivity
  let A₂ : ℝ := C_norm * (J * Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂)) ^ (d + 2)
  have hA₂_nonneg : 0 ≤ A₂ := by positivity
  let N₂ : ℕ := ⌈A₂ ^ 2⌉₊ + 2
  let n₄ : ℕ := max 2 (max N₁ N₂)
  have hn₄_ge : 2 ≤ n₄ := le_max_left _ _
  refine ⟨C_alloc, X₄, n₄, hCalloc_pos, hX₄_ge, hn₄_ge, ?_⟩
  intro P hPcard X hXX₄ hXJ z hzP hzK hQH_lo hQH_hi T side 𝒟 S hT h𝒟 hSP hS
  have hn_ge2 : 2 ≤ P.card := le_trans hn₄_ge hPcard
  have hn_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hn_gt1 : (1 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 1 < P.card)
  have hX_ge2 : 2 ≤ X := le_trans hX₄_ge hXX₄
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  have hX_contra : C₄ * X ^ ((1 : ℝ) / 4) < X := by
    have h1 : (C₄ + 1) ^ ((4 : ℝ) / 3) ≤ X := le_trans (le_max_right _ _) hXX₄
    have h2 : C₄ + 1 ≤ X ^ ((3 : ℝ) / 4) := by
      calc C₄ + 1 = ((C₄ + 1) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by linarith),
              show (4 : ℝ) / 3 * ((3 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
        _ ≤ X ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : C₄ < X ^ ((3 : ℝ) / 4) := by linarith
    calc C₄ * X ^ ((1 : ℝ) / 4)
        < X ^ ((3 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) :=
          mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hX_pos _)
      _ = X ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4) := (Real.rpow_add hX_pos _ _).symm
      _ = X := by rw [show (3 : ℝ) / 4 + (1 : ℝ) / 4 = 1 by norm_num, Real.rpow_one]
  -- Bounds from `n₄ ≤ P.card`
  have h2n_pos : (0 : ℝ) < 2 * (P.card : ℝ) := by linarith
  have hlog2n_nonneg : 0 ≤ Real.log (2 * (P.card : ℝ)) :=
    Real.log_nonneg (by linarith)
  have h2X_lt_nη : (2 * X) ^ d < (P.card : ℝ) ^ η := by
    have hlog1 : Real.log (2 * (P.card : ℝ)) ≤
        (α₁⁻¹ * (2 : ℝ) ^ α₁) * (P.card : ℝ) ^ α₁ := by
      calc Real.log (2 * (P.card : ℝ))
          ≤ α₁⁻¹ * (2 * (P.card : ℝ)) ^ α₁ := log_le_inv_mul_rpow h2n_pos hα₁_pos
        _ = (α₁⁻¹ * (2 : ℝ) ^ α₁) * (P.card : ℝ) ^ α₁ := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
    have hsqrt1 : Real.sqrt (Real.log (2 * (P.card : ℝ))) ≤
        Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁) * (P.card : ℝ) ^ (α₁ / 2) := by
      calc Real.sqrt (Real.log (2 * (P.card : ℝ)))
          ≤ Real.sqrt ((α₁⁻¹ * (2 : ℝ) ^ α₁) * (P.card : ℝ) ^ α₁) := Real.sqrt_le_sqrt hlog1
        _ = Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁) * Real.sqrt ((P.card : ℝ) ^ α₁) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁) * (P.card : ℝ) ^ (α₁ / 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
            congr 1
            ring
    have h2X_le : 2 * X ≤ (2 * J * Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁)) * (P.card : ℝ) ^ (α₁ / 2) := by
      calc 2 * X ≤ 2 * (J * Real.sqrt (Real.log (2 * (P.card : ℝ)))) := by linarith
        _ ≤ 2 * (J * (Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁) * (P.card : ℝ) ^ (α₁ / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt1 hJ_pos.le) (by norm_num)
        _ = (2 * J * Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁)) * (P.card : ℝ) ^ (α₁ / 2) := by ring
    have hpow_le : (2 * X) ^ d ≤ A₁ * (P.card : ℝ) ^ (η / 2) := by
      calc (2 * X) ^ d
          ≤ ((2 * J * Real.sqrt (α₁⁻¹ * (2 : ℝ) ^ α₁)) * (P.card : ℝ) ^ (α₁ / 2)) ^ d :=
            pow_le_pow_left₀ (by linarith) h2X_le d
        _ = A₁ * ((P.card : ℝ) ^ (α₁ / 2)) ^ d := mul_pow _ _ _
        _ = A₁ * (P.card : ℝ) ^ (η / 2) := by
            rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hn_pos.le]
            apply congrArg (A₁ * (P.card : ℝ) ^ ·)
            dsimp only [α₁]
            calc η / (d : ℝ) / 2 * (d : ℝ) = (η / 2) * ((d : ℝ) / (d : ℝ)) := by ring
              _ = η / 2 := by rw [div_self hd_R_pos.ne', mul_one]
    have hN1_le : (N₁ : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hPcard)
    have hA1_lt : A₁ < (P.card : ℝ) ^ (η / 2) := by
      have hceil : (A₁ + 1) ^ ((2 : ℝ) / η) ≤ (P.card : ℝ) := by
        have hlt := Nat.le_ceil ((A₁ + 1) ^ ((2 : ℝ) / η))
        have : (⌈(A₁ + 1) ^ ((2 : ℝ) / η)⌉₊ : ℝ) ≤ (N₁ : ℝ) := by
          dsimp only [N₁]; push_cast; linarith
        linarith
      have hpow : A₁ + 1 ≤ (P.card : ℝ) ^ (η / 2) := by
        calc A₁ + 1 = ((A₁ + 1) ^ ((2 : ℝ) / η)) ^ (η / 2) := by
              rw [← Real.rpow_mul (by linarith)]
              have : (2 : ℝ) / η * (η / 2) = 1 := by
                calc (2 : ℝ) / η * (η / 2) = η / η := by ring
                  _ = 1 := div_self hη.ne'
              rw [this, Real.rpow_one]
          _ ≤ (P.card : ℝ) ^ (η / 2) :=
              Real.rpow_le_rpow (by positivity) hceil (by positivity)
      linarith
    calc (2 * X) ^ d ≤ A₁ * (P.card : ℝ) ^ (η / 2) := hpow_le
      _ < (P.card : ℝ) ^ (η / 2) * (P.card : ℝ) ^ (η / 2) :=
          mul_lt_mul_of_pos_right hA1_lt (Real.rpow_pos_of_pos hn_pos _)
      _ = (P.card : ℝ) ^ (η / 2 + η / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (P.card : ℝ) ^ η := by congr 1; ring
  have hCnorm_X_le : C_norm * X ^ (d + 2) ≤ (P.card : ℝ) := by
    have hlog2 : Real.log (2 * (P.card : ℝ)) ≤
        (α₂⁻¹ * (2 : ℝ) ^ α₂) * (P.card : ℝ) ^ α₂ := by
      calc Real.log (2 * (P.card : ℝ))
          ≤ α₂⁻¹ * (2 * (P.card : ℝ)) ^ α₂ := log_le_inv_mul_rpow h2n_pos hα₂_pos
        _ = (α₂⁻¹ * (2 : ℝ) ^ α₂) * (P.card : ℝ) ^ α₂ := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
    have hsqrt2 : Real.sqrt (Real.log (2 * (P.card : ℝ))) ≤
        Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂) * (P.card : ℝ) ^ (α₂ / 2) := by
      calc Real.sqrt (Real.log (2 * (P.card : ℝ)))
          ≤ Real.sqrt ((α₂⁻¹ * (2 : ℝ) ^ α₂) * (P.card : ℝ) ^ α₂) := Real.sqrt_le_sqrt hlog2
        _ = Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂) * Real.sqrt ((P.card : ℝ) ^ α₂) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂) * (P.card : ℝ) ^ (α₂ / 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
            congr 1
            ring
    have hX_le2 : X ≤ (J * Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂)) * (P.card : ℝ) ^ (α₂ / 2) := by
      calc X ≤ J * Real.sqrt (Real.log (2 * (P.card : ℝ))) := hXJ
        _ ≤ J * (Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂) * (P.card : ℝ) ^ (α₂ / 2)) :=
            mul_le_mul_of_nonneg_left hsqrt2 hJ_pos.le
        _ = (J * Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂)) * (P.card : ℝ) ^ (α₂ / 2) := by ring
    have hpow2 : C_norm * X ^ (d + 2) ≤ A₂ * (P.card : ℝ) ^ ((1 : ℝ) / 2) := by
      calc C_norm * X ^ (d + 2)
          ≤ C_norm * ((J * Real.sqrt (α₂⁻¹ * (2 : ℝ) ^ α₂)) * (P.card : ℝ) ^ (α₂ / 2)) ^ (d + 2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX_pos.le hX_le2 _) hCnorm_pos.le
        _ = A₂ * ((P.card : ℝ) ^ (α₂ / 2)) ^ (d + 2) := by dsimp only [A₂]; rw [mul_pow]; ring
        _ = A₂ * (P.card : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast _ (d + 2), ← Real.rpow_mul hn_pos.le]
            apply congrArg (A₂ * (P.card : ℝ) ^ ·)
            dsimp only [α₂]
            have hne : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            calc (1 : ℝ) / ((d + 2 : ℕ) : ℝ) / 2 * ((d + 2 : ℕ) : ℝ)
                = ((1 : ℝ) / 2) * (((d + 2 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) := by ring
              _ = (1 : ℝ) / 2 := by rw [div_self hne, mul_one]
    have hN2_le : (N₂ : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hPcard)
    have hA2_le : A₂ ≤ (P.card : ℝ) ^ ((1 : ℝ) / 2) := by
      have hceil : A₂ ^ 2 ≤ (P.card : ℝ) := by
        have hlt := Nat.le_ceil (A₂ ^ 2)
        have : (⌈A₂ ^ 2⌉₊ : ℝ) ≤ (N₂ : ℝ) := by dsimp only [N₂]; push_cast; linarith
        linarith
      calc A₂ = (A₂ ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA₂_nonneg,
              show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
        _ ≤ (P.card : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hceil (by positivity)
    calc C_norm * X ^ (d + 2)
        ≤ A₂ * (P.card : ℝ) ^ ((1 : ℝ) / 2) := hpow2
      _ ≤ (P.card : ℝ) ^ ((1 : ℝ) / 2) * (P.card : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hA2_le (Real.rpow_nonneg hn_pos.le _)
      _ = (P.card : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 2) := (Real.rpow_add hn_pos _ _).symm
      _ = (P.card : ℝ) := by rw [show (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  -- Properties of `Q₀ := denomQ K ω z` and `heightH K ω P.card z`
  let Q₀ : ℕ := denomQ K ω z
  have hH_ge1 : 1 ≤ heightH K ω P.card z := by
    unfold heightH
    calc (1 : ℝ) = ∏ _w : InfinitePlace F, (1 : ℝ) := by simp
      _ ≤ ∏ w : InfinitePlace F,
            max 1 (placeNorm w (phiCoords K ω z) / (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) ^
              w.mult :=
          finset_prod_le_prod Finset.univ _ _ (fun _ _ => zero_le_one)
            (fun _ _ => one_le_pow₀ (le_max_left _ _))
  have hQ₀_lt : (Q₀ : ℝ) < 2 * X := by
    have : (Q₀ : ℝ) * 1 ≤ (Q₀ : ℝ) * heightH K ω P.card z :=
      mul_le_mul_of_nonneg_left hH_ge1 (Nat.cast_nonneg _)
    linarith
  have hQ₀_pos : 0 < Q₀ := by
    by_contra h0
    push_neg at h0
    have hq0 : Q₀ = 0 := Nat.eq_zero_of_le_zero h0
    have : (Q₀ : ℝ) * heightH K ω P.card z = 0 := by simp [hq0]
    linarith
  have hQ₀_ge1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀_pos
  have hH_lt : heightH K ω P.card z < 2 * X := by
    have : 1 * heightH K ω P.card z ≤ (Q₀ : ℝ) * heightH K ω P.card z :=
      mul_le_mul_of_nonneg_right hQ₀_ge1 (by linarith)
    linarith
  have hQ₀d_lt : (Q₀ : ℝ) ^ d < (P.card : ℝ) ^ η := by
    calc (Q₀ : ℝ) ^ d < (2 * X) ^ d :=
          pow_lt_pow_left₀ hQ₀_lt (Nat.cast_nonneg _) hd_pos.ne'
      _ < (P.card : ℝ) ^ η := h2X_lt_nη
  have hQ₀z_int : IsIntegral ℤ ((Q₀ : K) * ⟨z, hzK⟩) := by
    have hmem : (Q₀ : 𝓞 F) ∈ denomIdealOf K ω z := Ideal.absNorm_mem (denomIdealOf K ω z)
    obtain ⟨h1, h2⟩ := hmem
    have hQ₀_coe : ((((Q₀ : 𝓞 F) : F) : ℂ)) = (Q₀ : ℂ) :=
      map_natCast (F.val.toRingHom.comp (algebraMap (𝓞 F) F)) Q₀
    rw [hQ₀_coe] at h1 h2
    obtain ⟨hφ1, hφ2⟩ := phiCoords_spec K hconj ω hωK hωim hzK
    rw [← isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℂ)]
    have heq : algebraMap K ℂ ((Q₀ : K) * ⟨z, hzK⟩) =
        ((Q₀ : ℂ) * ((phiCoords K ω z).1 : ℂ)) +
        ((Q₀ : ℂ) * ((phiCoords K ω z).2 : ℂ)) * ω := by
      have hd := coord_decomp ω z hωim
      have hQ₀K_coe : algebraMap K ℂ ((Q₀ : K) * ⟨z, hzK⟩) = (Q₀ : ℂ) * z := by
        rw [map_mul, map_natCast]
        rfl
      rw [hQ₀K_coe, hφ1, hφ2]
      linear_combination (Q₀ : ℂ) * hd
    rw [heq]
    exact h1.add (h2.mul hωint)
  -- Helper: `Q₀` is a unit modulo any prime `P'` with `N(P') > n^η`
  have hQ₀_ordP_zero : ∀ P' : HeightOneSpectrum (𝓞 K),
      (P.card : ℝ) ^ η < (Ideal.absNorm P'.asIdeal : ℝ) →
      ordP P' (Q₀ : K) = 0 := by
    intro P' hP'large
    have hnotmem : (Q₀ : 𝓞 K) ∉ P'.asIdeal := by
      intro hmem
      have hle : Ideal.span {(Q₀ : 𝓞 K)} ≤ P'.asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact hmem
      obtain ⟨C', hC'⟩ := Ideal.dvd_iff_le.mpr hle
      have hdvd : Ideal.absNorm P'.asIdeal ∣ Ideal.absNorm (Ideal.span {(Q₀ : 𝓞 K)}) := by
        rw [hC', map_mul]; exact dvd_mul_right _ _
      rw [absNorm_span_natCast] at hdvd
      have hle_nat : Ideal.absNorm P'.asIdeal ≤ Q₀ ^ d :=
        Nat.le_of_dvd (pow_pos hQ₀_pos d) hdvd
      have hle_R : (Ideal.absNorm P'.asIdeal : ℝ) ≤ (Q₀ : ℝ) ^ d := by exact_mod_cast hle_nat
      linarith
    have hQ₀K_ne : (Q₀ : K) ≠ 0 := by exact_mod_cast hQ₀_pos.ne'
    have hnonneg : 0 ≤ ordP P' (Q₀ : K) := by
      simpa using ordP_algebraMap_nonneg P' (Q₀ : 𝓞 K)
    have hlt1 : ¬ (1 : ℤ) ≤ ordP P' (Q₀ : K) := by
      intro h1
      have hv := (ordP_le_iff P' hQ₀K_ne 1).mp h1
      have hmem : (Q₀ : 𝓞 K) ∈ P'.asIdeal ^ 1 :=
        (mem_pow_iff_valuation_le P' (Q₀ : 𝓞 K) 1).mpr (by simpa using hv)
      rw [pow_one] at hmem
      exact hnotmem hmem
    omega
  -- Fiber bound: for each `r ∈ distSet P`, `(S.filter (dist · z = r)).card ≤ C_alloc`
  let B : ℝ := (P.card : ℝ) ^ ((1 : ℝ) / d)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hn_pos _
  have hBd : B ^ d = (P.card : ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hn_pos.le, one_div_mul_cancel hd_R_pos.ne',
      Real.rpow_one]
  have hfiber_bound : ∀ r ∈ distSet P, (S.filter (fun x => dist x z = r)).card ≤ C_alloc := by
    intro r _hr
    set S_r := S.filter (fun x => dist x z = r)
    by_cases hSr : S_r.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hSr
      have hx₀S : x₀ ∈ S := (Finset.mem_filter.mp hx₀).1
      have hx₀r : dist x₀ z = r := (Finset.mem_filter.mp hx₀).2
      obtain ⟨hx₀K, hx₀core, hx₀arch, _, _⟩ := hS x₀ hx₀S
      obtain ⟨_, ⟨_, hx₀int, _⟩, _⟩ := hx₀core
      have hxz₀_ne : (⟨x₀, hx₀K⟩ : K) - ⟨z, hzK⟩ ≠ 0 := by
        intro h0
        have hlow := (hx₀arch K.val.toRingHom).1
        rw [h0, map_zero, norm_zero] at hlow
        have hpos : 0 < c_lo * max B ‖K.val.toRingHom ⟨z, hzK⟩‖ :=
          mul_pos hclo (lt_of_lt_of_le hB_pos (le_max_left _ _))
        linarith
      let α₀ : K := (Q₀ : K) * (⟨x₀, hx₀K⟩ - ⟨z, hzK⟩)
      have hα₀_int : IsIntegral ℤ α₀ := by
        have heq : α₀ = (Q₀ : K) * ⟨x₀, hx₀K⟩ - (Q₀ : K) * ⟨z, hzK⟩ := by dsimp only [α₀]; ring
        rw [heq]
        exact ((isIntegral_natCast' Q₀).mul hx₀int).sub hQ₀z_int
      let N_el : 𝓞 K := ⟨α₀, hα₀_int⟩ * conjInt K hconj ⟨α₀, hα₀_int⟩
      have hQ₀K_ne : (Q₀ : K) ≠ 0 := by exact_mod_cast hQ₀_pos.ne'
      have hα₀_ne : α₀ ≠ 0 := mul_ne_zero hQ₀K_ne hxz₀_ne
      have hNel_ne : (N_el : K) ≠ 0 := by
        change α₀ * conjEquiv K hconj α₀ ≠ 0
        exact mul_ne_zero hα₀_ne fun h => hα₀_ne ((conjEquiv K hconj).injective (by simpa using h))
      have hNelO_ne : N_el ≠ 0 := fun h => hNel_ne (by simp [h])
      -- For every `x ∈ S_r`, `Q₀^2 (x - z) conj(x - z) = N_el`
      have hNel_eq : ∀ (x : ℂ) (hx : x ∈ S_r) (hxK : x ∈ K),
          (Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩) *
            conjEquiv K hconj ((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩)) = (N_el : K) := by
        intro x hx hxK
        have hxr : dist x z = r := (Finset.mem_filter.mp hx).2
        apply Subtype.ext
        have hcoe : ∀ (w : ℂ) (hwK : w ∈ K),
            (((Q₀ : K) * (⟨w, hwK⟩ - ⟨z, hzK⟩) : K) : ℂ) = (Q₀ : ℂ) * (w - z) := by
          intro w hwK
          change K.val.toRingHom ((Q₀ : K) * (⟨w, hwK⟩ - ⟨z, hzK⟩)) = (Q₀ : ℂ) * (w - z)
          rw [map_mul, map_natCast, map_sub]
          rfl
        have hLHS : ((((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩) *
            conjEquiv K hconj ((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩)) : K) : ℂ)) =
            ((Q₀ : ℂ) * (x - z)) * conj ((Q₀ : ℂ) * (x - z)) := by
          change (((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩) : K) : ℂ) *
              conj (((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩) : K) : ℂ) = _
          rw [hcoe x hxK]
        have hRHS : (((N_el : K) : ℂ)) = ((Q₀ : ℂ) * (x₀ - z)) * conj ((Q₀ : ℂ) * (x₀ - z)) := by
          change (α₀ : ℂ) * conj (α₀ : ℂ) = _
          rw [show (α₀ : ℂ) = (Q₀ : ℂ) * (x₀ - z) from hcoe x₀ hx₀K]
        rw [hLHS, hRHS]
        have h1 : ∀ w : ℂ, w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          intro w
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, h1, norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm, hxr, hx₀r]
      -- Norm bound `Ideal.absNorm (Ideal.span {N_el}) ≤ n^4`
      have hNel_norm : (Ideal.absNorm (Ideal.span {N_el}) : ℝ) ≤ (P.card : ℝ) ^ 4 := by
        have hα₀_norm : |(Algebra.norm ℚ α₀ : ℝ)| ≤ (P.card : ℝ) ^ 2 := by
          rw [← prod_embeddings_eq_abs_norm]
          have h1 : ∏ σ : K →+* ℂ, ‖σ α₀‖ ≤
              (Q₀ : ℝ) ^ d * c_hi ^ d * ∏ σ : K →+* ℂ, max B ‖σ ⟨z, hzK⟩‖ := by
            calc ∏ σ : K →+* ℂ, ‖σ α₀‖
                = ∏ σ : K →+* ℂ, ((Q₀ : ℝ) * ‖σ (⟨x₀, hx₀K⟩ - ⟨z, hzK⟩)‖) := by
                  refine Finset.prod_congr rfl fun σ _ => ?_
                  rw [show σ α₀ = (Q₀ : ℂ) * σ (⟨x₀, hx₀K⟩ - ⟨z, hzK⟩) by
                    dsimp only [α₀]; rw [map_mul, map_natCast], norm_mul]
                  congr 1
                  simp
              _ ≤ ∏ σ : K →+* ℂ, ((Q₀ : ℝ) * (c_hi * max B ‖σ ⟨z, hzK⟩‖)) :=
                  finset_prod_le_prod Finset.univ _ _ (fun _ _ => by positivity) fun σ _ =>
                    mul_le_mul_of_nonneg_left (hx₀arch σ).2 (Nat.cast_nonneg _)
              _ = (Q₀ : ℝ) ^ d * c_hi ^ d * ∏ σ : K →+* ℂ, max B ‖σ ⟨z, hzK⟩‖ := by
                  simp_rw [← mul_assoc]
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                    card_embeddings_eq_finrank, mul_pow]
          have h2 := prod_max_le_heightH_sq K hconj ω hωK hωim P.card (by omega) z hzK
          have hQH_prod : (Q₀ : ℝ) ^ d * heightH K ω P.card z ^ 2 ≤ (2 * X) ^ (d + 2) := by
            calc (Q₀ : ℝ) ^ d * heightH K ω P.card z ^ 2
                ≤ (2 * X) ^ d * (2 * X) ^ 2 :=
                  mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₀_lt.le _)
                    (pow_le_pow_left₀ (by linarith) hH_lt.le _) (by positivity) (by positivity)
              _ = (2 * X) ^ (d + 2) := (pow_add _ _ _).symm
          calc ∏ σ : K →+* ℂ, ‖σ α₀‖
              ≤ (Q₀ : ℝ) ^ d * c_hi ^ d * (((1 + M_ω) * B) ^ d * heightH K ω P.card z ^ 2) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ = (c_hi * (1 + M_ω)) ^ d * B ^ d * ((Q₀ : ℝ) ^ d * heightH K ω P.card z ^ 2) := by
                rw [mul_pow (1 + M_ω) B d, mul_pow c_hi (1 + M_ω) d]; ring
            _ ≤ (c_hi * (1 + M_ω)) ^ d * (P.card : ℝ) * (2 * X) ^ (d + 2) := by
                rw [hBd]
                exact mul_le_mul_of_nonneg_left hQH_prod (by positivity)
            _ = (P.card : ℝ) * (C_norm * X ^ (d + 2)) := by
                dsimp only [C_norm]; rw [mul_pow (2 : ℝ) X (d + 2)]; ring
            _ ≤ (P.card : ℝ) * (P.card : ℝ) :=
                mul_le_mul_of_nonneg_left hCnorm_X_le hn_pos.le
            _ = (P.card : ℝ) ^ 2 := by ring
        have hconj_norm : |(Algebra.norm ℚ (conjEquiv K hconj α₀) : ℝ)| =
            |(Algebra.norm ℚ α₀ : ℝ)| := by
          rw [← prod_embeddings_eq_abs_norm, ← prod_embeddings_eq_abs_norm]
          let eσ : (K →+* ℂ) ≃ (K →+* ℂ) :=
            { toFun := fun σ => σ.comp (conjEquiv K hconj).toRingHom
              invFun := fun σ => σ.comp (conjEquiv K hconj).toRingHom
              left_inv := fun σ => by ext v; exact congrArg σ (conjEquiv_invol K hconj v)
              right_inv := fun σ => by ext v; exact congrArg σ (conjEquiv_invol K hconj v) }
          exact Fintype.prod_equiv eσ (fun σ => ‖σ (conjEquiv K hconj α₀)‖) (fun σ => ‖σ α₀‖)
            (fun _ => rfl)
        have hN_eq : (Ideal.absNorm (Ideal.span {N_el}) : ℝ) =
            |(Algebra.norm ℚ (N_el : K) : ℝ)| := by
          rw [Ideal.absNorm_span_singleton, ← coe_algebraMap_norm N_el]
          exact natAbs_cast_eq_abs_ratCast (Algebra.norm ℤ N_el)
        rw [hN_eq]
        have hN_mul : |(Algebra.norm ℚ (N_el : K) : ℝ)| = |(Algebra.norm ℚ α₀ : ℝ)| ^ 2 := by
          change |(Algebra.norm ℚ (α₀ * conjEquiv K hconj α₀) : ℝ)| = _
          rw [map_mul, Rat.cast_mul, abs_mul, hconj_norm, sq]
        rw [hN_mul]
        calc |(Algebra.norm ℚ α₀ : ℝ)| ^ 2
            ≤ ((P.card : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα₀_norm 2
          _ = (P.card : ℝ) ^ 4 := by ring
      -- Finite set `ℒ` of large split primes dividing `N_el`
      let j : HeightOneSpectrum (𝓞 F) → ℕ :=
        fun p => (ordP (splitPrime₀ K p) (N_el : K)).toNat
      let ℒ : Finset (HeightOneSpectrum (𝓞 F)) :=
        (TauCeti.primesLE F (Ideal.absNorm (Ideal.span {N_el}) : ℝ)).filter
          (fun p => IsSplitPrime F K p ∧ (P.card : ℝ) ^ η < (Ideal.absNorm p.asIdeal : ℝ) ∧
            0 < ordP (splitPrime₀ K p) (N_el : K))
      -- Bound `∑ p ∈ ℒ, j p ≤ K_max`
      have hsum_j_le : ∑ p ∈ ℒ, j p ≤ K_max := by
        have hinj : Function.Injective (splitPrime₀ K) := by
          intro p₁ p₂ h12
          have := congrArg (primeBelow K) h12
          rwa [primeBelow_splitPrime₀, primeBelow_splitPrime₀] at this
        let eK : HeightOneSpectrum (𝓞 K) → ℕ :=
          fun P' => (ordP P' (N_el : K)).toNat
        have hle_prod : Ideal.span {N_el} ≤ ∏ P' ∈ ℒ.image (splitPrime₀ K), P'.asIdeal ^ eK P' := by
          refine ideal_le_prod_pow fun P' _ => ?_
          rw [Ideal.span_singleton_le_iff_mem, mem_pow_iff_valuation_le]
          exact (ordP_le_iff P' hNel_ne (eK P' : ℤ)).mp (by
            have hnn : 0 ≤ ordP P' (N_el : K) := ordP_algebraMap_nonneg P' N_el
            dsimp only [eK]
            rw [Int.toNat_of_nonneg hnn])
        obtain ⟨C_fac, hC_fac⟩ := Ideal.dvd_iff_le.mpr hle_prod
        have hdvd : Ideal.absNorm (∏ P' ∈ ℒ.image (splitPrime₀ K), P'.asIdeal ^ eK P') ∣
            Ideal.absNorm (Ideal.span {N_el}) := by
          rw [hC_fac, map_mul]; exact dvd_mul_right _ _
        have hNel_abs_pos : 0 < Ideal.absNorm (Ideal.span {N_el}) :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
            (mt Ideal.span_singleton_eq_bot.mp hNelO_ne))
        have hprod_le_nat :
            ∏ p ∈ ℒ, Ideal.absNorm (splitPrime₀ K p).asIdeal ^ j p ≤
              Ideal.absNorm (Ideal.span {N_el}) := by
          have hle_n := Nat.le_of_dvd hNel_abs_pos hdvd
          rw [map_prod, Finset.prod_image (fun p₁ _ p₂ _ h => hinj h)] at hle_n
          simpa only [map_pow, eK, j] using hle_n
        have hprod_le_R :
            ((P.card : ℝ) ^ η) ^ (∑ p ∈ ℒ, j p) ≤ (P.card : ℝ) ^ 4 := by
          rw [← Finset.prod_pow_eq_pow_sum]
          calc ∏ p ∈ ℒ, ((P.card : ℝ) ^ η) ^ j p
              ≤ ∏ p ∈ ℒ, (Ideal.absNorm (splitPrime₀ K p).asIdeal : ℝ) ^ j p := by
                refine finset_prod_le_prod ℒ _ _
                  (fun p _ => pow_nonneg (Real.rpow_nonneg hn_pos.le η) (j p)) fun p hp => ?_
                have hplarge : (P.card : ℝ) ^ η < (Ideal.absNorm p.asIdeal : ℝ) :=
                  (Finset.mem_filter.mp hp).2.2.1
                have hp_le : (Ideal.absNorm p.asIdeal : ℝ) ≤
                    (Ideal.absNorm (splitPrime₀ K p).asIdeal : ℝ) := by
                  exact_mod_cast absNorm_le_of_comap_eq K p (splitPrime₀ K p)
                    (congrArg HeightOneSpectrum.asIdeal (primeBelow_splitPrime₀ K p))
                exact pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le η) (hplarge.le.trans hp_le) _
            _ ≤ (Ideal.absNorm (Ideal.span {N_el}) : ℝ) := by exact_mod_cast hprod_le_nat
            _ ≤ (P.card : ℝ) ^ 4 := hNel_norm
        have hpow_cmp : (P.card : ℝ) ^ (η * ((∑ p ∈ ℒ, j p : ℕ) : ℝ)) ≤ (P.card : ℝ) ^ (4 : ℝ) := by
          rw [Real.rpow_mul hn_pos.le, Real.rpow_natCast,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact hprod_le_R
        have hexp_le : η * ((∑ p ∈ ℒ, j p : ℕ) : ℝ) ≤ 4 :=
          (Real.rpow_le_rpow_left_iff hn_gt1).mp hpow_cmp
        have hdiv_le : ((∑ p ∈ ℒ, j p : ℕ) : ℝ) ≤ 4 / η := by
          rw [le_div_iff₀ hη, mul_comm]
          exact hexp_le
        exact Nat.le_floor hdiv_le
      -- Allocation map `allocFn : ℂ → (p : ℒ) → ℕ`
      let allocFn : ℂ → (p : ℒ) → ℕ := fun x p =>
        if hx : x ∈ K then (ordP (splitPrime₀ K ↑p) (⟨x, hx⟩ - ⟨z, hzK⟩)).toNat else 0
      let box : Finset ((p : ℒ) → ℕ) :=
        Fintype.piFinset (fun p : ℒ => Finset.range (j ↑p + 1))
      have hbox_card : box.card ≤ C_alloc := by
        rw [Fintype.card_piFinset]
        simp only [Finset.card_range]
        rw [Finset.prod_coe_sort ℒ (fun p => j p + 1)]
        calc ∏ p ∈ ℒ, (j p + 1)
            ≤ ∏ p ∈ ℒ, 2 ^ j p :=
              finset_prod_le_prod_nat ℒ _ _ fun p _ => nat_add_one_le_two_pow (j p)
          _ = 2 ^ (∑ p ∈ ℒ, j p) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ 2 ^ K_max := Nat.pow_le_pow_right (by norm_num) hsum_j_le
      -- For every `x ∈ S_r`, `allocFn x ∈ box`
      have hmaps : S_r.image allocFn ⊆ box := by
        intro v hv
        obtain ⟨x, hxSr, rfl⟩ := Finset.mem_image.mp hv
        have hxS : x ∈ S := (Finset.mem_filter.mp hxSr).1
        obtain ⟨hxK, hxcore, hxarch, _, _⟩ := hS x hxS
        obtain ⟨_, ⟨_, hxint, _⟩, _⟩ := hxcore
        have hxz_ne : (⟨x, hxK⟩ : K) - ⟨z, hzK⟩ ≠ 0 := by
          intro h0
          have hlow := (hxarch K.val.toRingHom).1
          rw [h0, map_zero, norm_zero] at hlow
          have hpos : 0 < c_lo * max B ‖K.val.toRingHom ⟨z, hzK⟩‖ :=
            mul_pos hclo (lt_of_lt_of_le hB_pos (le_max_left _ _))
          linarith
        rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_range]
        simp only [allocFn, dif_pos hxK]
        have hplarge : (P.card : ℝ) ^ η < (Ideal.absNorm p.1.asIdeal : ℝ) :=
          (Finset.mem_filter.mp p.2).2.2.1
        have hP0_large : (P.card : ℝ) ^ η < (Ideal.absNorm (splitPrime₀ K p.1).asIdeal : ℝ) :=
          lt_of_lt_of_le hplarge (by
            exact_mod_cast absNorm_le_of_comap_eq K p.1 (splitPrime₀ K p.1)
              (congrArg HeightOneSpectrum.asIdeal (primeBelow_splitPrime₀ K p.1)))
        have hP1_large : (P.card : ℝ) ^ η < (Ideal.absNorm (splitPrime₁ K hconj p.1).asIdeal : ℝ) := by
          have hpb1 : primeBelow K (splitPrime₁ K hconj p.1) = p.1 := by
            dsimp only [splitPrime₁]; rw [primeBelow_conjPrime, primeBelow_splitPrime₀]
          exact lt_of_lt_of_le hplarge (by
            exact_mod_cast absNorm_le_of_comap_eq K p.1 (splitPrime₁ K hconj p.1)
              (congrArg HeightOneSpectrum.asIdeal hpb1))
        have hQx_int : IsIntegral ℤ ((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩)) := by
          have heq : (Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩) = (Q₀ : K) * ⟨x, hxK⟩ - (Q₀ : K) * ⟨z, hzK⟩ := by
            ring
          rw [heq]
          exact ((isIntegral_natCast' Q₀).mul hxint).sub hQ₀z_int
        have h0_le : 0 ≤ ordP (splitPrime₀ K p.1) (⟨x, hxK⟩ - ⟨z, hzK⟩) := by
          have hmul := ordP_mul (splitPrime₀ K p.1) hQ₀K_ne hxz_ne
          rw [hQ₀_ordP_zero _ hP0_large, zero_add] at hmul
          rw [← hmul]
          exact ordP_algebraMap_nonneg (splitPrime₀ K p.1) ⟨_, hQx_int⟩
        have h1_le : 0 ≤ ordP (splitPrime₁ K hconj p.1) (⟨x, hxK⟩ - ⟨z, hzK⟩) := by
          have hmul := ordP_mul (splitPrime₁ K hconj p.1) hQ₀K_ne hxz_ne
          rw [hQ₀_ordP_zero _ hP1_large, zero_add] at hmul
          rw [← hmul]
          exact ordP_algebraMap_nonneg (splitPrime₁ K hconj p.1) ⟨_, hQx_int⟩
        have hsum_eq : ordP (splitPrime₀ K p.1) (⟨x, hxK⟩ - ⟨z, hzK⟩) +
            ordP (splitPrime₁ K hconj p.1) (⟨x, hxK⟩ - ⟨z, hzK⟩) =
            ordP (splitPrime₀ K p.1) (N_el : K) := by
          have hNeq := hNel_eq x hxSr hxK
          have hcx_ne : conjEquiv K hconj ((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩)) ≠ 0 := by
            intro h
            exact mul_ne_zero hQ₀K_ne hxz_ne ((conjEquiv K hconj).injective (by simpa using h))
          rw [← hNeq, ordP_mul (splitPrime₀ K p.1) (mul_ne_zero hQ₀K_ne hxz_ne) hcx_ne,
            ordP_conjEquiv,
            show conjPrime K hconj (splitPrime₀ K p.1) = splitPrime₁ K hconj p.1 from rfl,
            ordP_mul _ hQ₀K_ne hxz_ne, ordP_mul _ hQ₀K_ne hxz_ne,
            hQ₀_ordP_zero _ hP0_large, hQ₀_ordP_zero _ hP1_large, zero_add, zero_add]
        dsimp only [j]
        have h0_tn := Int.toNat_of_nonneg h0_le
        have hN_tn := Int.toNat_of_nonneg (show 0 ≤ ordP (splitPrime₀ K p.1) (N_el : K) by omega)
        omega
      -- Injectivity of `allocFn` on `S_r` via `step4_unique_pair_bound`
      have hinj_Sr : Set.InjOn allocFn (S_r : Set ℂ) := by
        intro x hxSr y hySr heq_alloc
        by_contra hxy
        have hxSr' : x ∈ S_r := Finset.mem_coe.mp hxSr
        have hySr' : y ∈ S_r := Finset.mem_coe.mp hySr
        have hxS : x ∈ S := (Finset.mem_filter.mp hxSr').1
        have hyS : y ∈ S := (Finset.mem_filter.mp hySr').1
        obtain ⟨hxK, hxcore, hxarch, hxT, hxsmall⟩ := hS x hxS
        obtain ⟨hyK, hycore, hyarch, hyT, _⟩ := hS y hyS
        obtain ⟨_, ⟨_, hxint, hxbox⟩, _⟩ := hxcore
        obtain ⟨_, ⟨_, hyint, hybox⟩, _⟩ := hycore
        have hxz_ne : (⟨x, hxK⟩ : K) - ⟨z, hzK⟩ ≠ 0 := by
          intro h0
          have hlow := (hxarch K.val.toRingHom).1
          rw [h0, map_zero, norm_zero] at hlow
          have hpos : 0 < c_lo * max B ‖K.val.toRingHom ⟨z, hzK⟩‖ :=
            mul_pos hclo (lt_of_lt_of_le hB_pos (le_max_left _ _))
          linarith
        have hyz_ne : (⟨y, hyK⟩ : K) - ⟨z, hzK⟩ ≠ 0 := by
          intro h0
          have hlow := (hyarch K.val.toRingHom).1
          rw [h0, map_zero, norm_zero] at hlow
          have hpos : 0 < c_lo * max B ‖K.val.toRingHom ⟨z, hzK⟩‖ :=
            mul_pos hclo (lt_of_lt_of_le hB_pos (le_max_left _ _))
          linarith
        have hnorm_eq : (⟨x, hxK⟩ - ⟨z, hzK⟩) * conjEquiv K hconj (⟨x, hxK⟩ - ⟨z, hzK⟩) =
            (⟨y, hyK⟩ - ⟨z, hzK⟩) * conjEquiv K hconj (⟨y, hyK⟩ - ⟨z, hzK⟩) := by
          have h1 := hNel_eq x hxSr' hxK
          have h2 := hNel_eq y hySr' hyK
          have hq2_ne : (Q₀ : K) * (Q₀ : K) ≠ 0 := mul_ne_zero hQ₀K_ne hQ₀K_ne
          have h12 : (Q₀ : K) * (Q₀ : K) *
              ((⟨x, hxK⟩ - ⟨z, hzK⟩) * conjEquiv K hconj (⟨x, hxK⟩ - ⟨z, hzK⟩)) =
              (Q₀ : K) * (Q₀ : K) *
              ((⟨y, hyK⟩ - ⟨z, hzK⟩) * conjEquiv K hconj (⟨y, hyK⟩ - ⟨z, hzK⟩)) := by
            have hconjQ : conjEquiv K hconj (Q₀ : K) = (Q₀ : K) := map_natCast _ Q₀
            have lhs_eq : (Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩) *
                conjEquiv K hconj ((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩)) =
                (Q₀ : K) * (Q₀ : K) *
                ((⟨x, hxK⟩ - ⟨z, hzK⟩) * conjEquiv K hconj (⟨x, hxK⟩ - ⟨z, hzK⟩)) := by
              rw [map_mul, hconjQ]; ring
            have rhs_eq : (Q₀ : K) * (⟨y, hyK⟩ - ⟨z, hzK⟩) *
                conjEquiv K hconj ((Q₀ : K) * (⟨y, hyK⟩ - ⟨z, hzK⟩)) =
                (Q₀ : K) * (Q₀ : K) *
                ((⟨y, hyK⟩ - ⟨z, hzK⟩) * conjEquiv K hconj (⟨y, hyK⟩ - ⟨z, hzK⟩)) := by
              rw [map_mul, hconjQ]; ring
            rw [← lhs_eq, ← rhs_eq, h1, h2]
          exact mul_left_cancel₀ hq2_ne h12
        have hsum_ord : ∀ P' : HeightOneSpectrum (𝓞 K),
            ordP P' (⟨x, hxK⟩ - ⟨z, hzK⟩) + ordP (conjPrime K hconj P') (⟨x, hxK⟩ - ⟨z, hzK⟩) =
            ordP P' (⟨y, hyK⟩ - ⟨z, hzK⟩) + ordP (conjPrime K hconj P') (⟨y, hyK⟩ - ⟨z, hzK⟩) := by
          intro P'
          have hcx : conjEquiv K hconj (⟨x, hxK⟩ - ⟨z, hzK⟩) ≠ 0 := fun h =>
            hxz_ne ((conjEquiv K hconj).injective (by simpa using h))
          have hcy : conjEquiv K hconj (⟨y, hyK⟩ - ⟨z, hzK⟩) ≠ 0 := fun h =>
            hyz_ne ((conjEquiv K hconj).injective (by simpa using h))
          have h := congrArg (ordP P') hnorm_eq
          rw [ordP_mul P' hxz_ne hcx, ordP_mul P' hyz_ne hcy, ordP_conjEquiv, ordP_conjEquiv] at h
          exact h
        have hord_outside : ∀ P' : HeightOneSpectrum (𝓞 K), P' ∉ 𝒟 →
            ordP P' (⟨y, hyK⟩ - ⟨z, hzK⟩) = ordP P' (⟨x, hxK⟩ - ⟨z, hzK⟩) := by
          intro P' hP'𝒟
          set p := primeBelow K P'
          have hP'_or : P' = splitPrime₀ K p ∨ P' = splitPrime₁ K hconj p :=
            eq_splitPrime₀_or_splitPrime₁ K hconj P'
          by_cases hsp : IsSplitPrime F K p
          · by_cases hpT : p ∈ T
            · have hside_x := hxT p hpT
              have hside_y := hyT p hpT
              have hsum0 := hsum_ord (splitPrime₀ K p)
              change ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩) +
                  ordP (splitPrime₁ K hconj p) (⟨x, hxK⟩ - ⟨z, hzK⟩) =
                  ordP (splitPrime₀ K p) (⟨y, hyK⟩ - ⟨z, hzK⟩) +
                  ordP (splitPrime₁ K hconj p) (⟨y, hyK⟩ - ⟨z, hzK⟩) at hsum0
              cases hsb : side p
              · simp only [splitPrimeSide, hsb, Bool.false_eq_true, ↓reduceIte] at hside_x hside_y
                rcases hP'_or with hP0 | hP1
                · rw [hP0, hside_x, hside_y]
                · rw [hP1]
                  rw [hside_x, hside_y] at hsum0
                  omega
              · simp only [splitPrimeSide, hsb, ↓reduceIte] at hside_x hside_y
                rcases hP'_or with hP0 | hP1
                · rw [hP0]
                  rw [hside_x, hside_y] at hsum0
                  omega
                · rw [hP1, hside_x, hside_y]
            · -- `IsSplitPrime F K p` and `p ∉ T` and `P' ∉ 𝒟` => `N(p) > n^η`
              have hplarge : (P.card : ℝ) ^ η < (Ideal.absNorm p.asIdeal : ℝ) := by
                by_contra hle
                push_neg at hle
                have hmem_le : p ∈ TauCeti.primesLE F ((P.card : ℝ) ^ η) :=
                  (mem_primesLE_iff (Real.one_le_rpow hn_gt1.le hη.le) p).mpr hle
                obtain ⟨h0𝒟, h1𝒟⟩ := h𝒟 p hmem_le hsp hpT
                rcases hP'_or with hP0 | hP1
                · exact hP'𝒟 (by rw [hP0]; exact h0𝒟)
                · exact hP'𝒟 (by rw [hP1]; exact h1𝒟)
              have hP0_large : (P.card : ℝ) ^ η <
                  (Ideal.absNorm (splitPrime₀ K p).asIdeal : ℝ) :=
                lt_of_lt_of_le hplarge (by
                  exact_mod_cast absNorm_le_of_comap_eq K p (splitPrime₀ K p)
                    (congrArg HeightOneSpectrum.asIdeal (primeBelow_splitPrime₀ K p)))
              have hP1_large : (P.card : ℝ) ^ η <
                  (Ideal.absNorm (splitPrime₁ K hconj p).asIdeal : ℝ) := by
                have hpb1 : primeBelow K (splitPrime₁ K hconj p) = p := by
                  dsimp only [splitPrime₁]; rw [primeBelow_conjPrime, primeBelow_splitPrime₀]
                exact lt_of_lt_of_le hplarge (by
                  exact_mod_cast absNorm_le_of_comap_eq K p (splitPrime₁ K hconj p)
                    (congrArg HeightOneSpectrum.asIdeal hpb1))
              have hQx_int : IsIntegral ℤ ((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩)) := by
                have heq : (Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩) =
                    (Q₀ : K) * ⟨x, hxK⟩ - (Q₀ : K) * ⟨z, hzK⟩ := by ring
                rw [heq]; exact ((isIntegral_natCast' Q₀).mul hxint).sub hQ₀z_int
              have hQy_int : IsIntegral ℤ ((Q₀ : K) * (⟨y, hyK⟩ - ⟨z, hzK⟩)) := by
                have heq : (Q₀ : K) * (⟨y, hyK⟩ - ⟨z, hzK⟩) =
                    (Q₀ : K) * ⟨y, hyK⟩ - (Q₀ : K) * ⟨z, hzK⟩ := by ring
                rw [heq]; exact ((isIntegral_natCast' Q₀).mul hyint).sub hQ₀z_int
              have hx0_nn : 0 ≤ ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩) := by
                have hmul := ordP_mul (splitPrime₀ K p) hQ₀K_ne hxz_ne
                rw [hQ₀_ordP_zero _ hP0_large, zero_add] at hmul
                rw [← hmul]; exact ordP_algebraMap_nonneg _ ⟨_, hQx_int⟩
              have hx1_nn : 0 ≤ ordP (splitPrime₁ K hconj p) (⟨x, hxK⟩ - ⟨z, hzK⟩) := by
                have hmul := ordP_mul (splitPrime₁ K hconj p) hQ₀K_ne hxz_ne
                rw [hQ₀_ordP_zero _ hP1_large, zero_add] at hmul
                rw [← hmul]; exact ordP_algebraMap_nonneg _ ⟨_, hQx_int⟩
              have hy0_nn : 0 ≤ ordP (splitPrime₀ K p) (⟨y, hyK⟩ - ⟨z, hzK⟩) := by
                have hmul := ordP_mul (splitPrime₀ K p) hQ₀K_ne hyz_ne
                rw [hQ₀_ordP_zero _ hP0_large, zero_add] at hmul
                rw [← hmul]; exact ordP_algebraMap_nonneg _ ⟨_, hQy_int⟩
              have hy1_nn : 0 ≤ ordP (splitPrime₁ K hconj p) (⟨y, hyK⟩ - ⟨z, hzK⟩) := by
                have hmul := ordP_mul (splitPrime₁ K hconj p) hQ₀K_ne hyz_ne
                rw [hQ₀_ordP_zero _ hP1_large, zero_add] at hmul
                rw [← hmul]; exact ordP_algebraMap_nonneg _ ⟨_, hQy_int⟩
              have hsum_x : ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩) +
                  ordP (splitPrime₁ K hconj p) (⟨x, hxK⟩ - ⟨z, hzK⟩) =
                  ordP (splitPrime₀ K p) (N_el : K) := by
                have hNeq := hNel_eq x hxSr' hxK
                have hcx_ne : conjEquiv K hconj ((Q₀ : K) * (⟨x, hxK⟩ - ⟨z, hzK⟩)) ≠ 0 := fun h =>
                  mul_ne_zero hQ₀K_ne hxz_ne ((conjEquiv K hconj).injective (by simpa using h))
                rw [← hNeq, ordP_mul (splitPrime₀ K p) (mul_ne_zero hQ₀K_ne hxz_ne) hcx_ne,
                  ordP_conjEquiv,
                  show conjPrime K hconj (splitPrime₀ K p) = splitPrime₁ K hconj p from rfl,
                  ordP_mul _ hQ₀K_ne hxz_ne, ordP_mul _ hQ₀K_ne hxz_ne,
                  hQ₀_ordP_zero _ hP0_large, hQ₀_ordP_zero _ hP1_large, zero_add, zero_add]
              have hsum_xy := hsum_ord (splitPrime₀ K p)
              change ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩) +
                  ordP (splitPrime₁ K hconj p) (⟨x, hxK⟩ - ⟨z, hzK⟩) =
                  ordP (splitPrime₀ K p) (⟨y, hyK⟩ - ⟨z, hzK⟩) +
                  ordP (splitPrime₁ K hconj p) (⟨y, hyK⟩ - ⟨z, hzK⟩) at hsum_xy
              have heq0 : ordP (splitPrime₀ K p) (⟨y, hyK⟩ - ⟨z, hzK⟩) =
                  ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩) := by
                by_cases hposN : 0 < ordP (splitPrime₀ K p) (N_el : K)
                · have hpℒ : p ∈ ℒ := by
                    rw [Finset.mem_filter]
                    refine ⟨?_, hsp, hplarge, hposN⟩
                    have hNel_pos : 0 < Ideal.absNorm (Ideal.span {N_el}) :=
                      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
                        (mt Ideal.span_singleton_eq_bot.mp hNelO_ne))
                    rw [mem_primesLE_iff (by exact_mod_cast hNel_pos)]
                    have hNmem : N_el ∈ (splitPrime₀ K p).asIdeal := by
                      have h1 : N_el ∈ (splitPrime₀ K p).asIdeal ^ 1 := by
                        rw [mem_pow_iff_valuation_le]
                        simpa using (ordP_le_iff (splitPrime₀ K p) hNel_ne 1).mp (by omega)
                      simpa using h1
                    have hleI : Ideal.span {N_el} ≤ (splitPrime₀ K p).asIdeal := by
                      rw [Ideal.span_singleton_le_iff_mem]
                      exact hNmem
                    obtain ⟨C', hC'⟩ := Ideal.dvd_iff_le.mpr hleI
                    have hdvd : Ideal.absNorm (splitPrime₀ K p).asIdeal ∣
                        Ideal.absNorm (Ideal.span {N_el}) := by
                      rw [hC', map_mul]; exact dvd_mul_right _ _
                    have h1 : Ideal.absNorm p.asIdeal ≤ Ideal.absNorm (splitPrime₀ K p).asIdeal :=
                      absNorm_le_of_comap_eq K p (splitPrime₀ K p)
                        (congrArg HeightOneSpectrum.asIdeal (primeBelow_splitPrime₀ K p))
                    exact_mod_cast le_trans h1 (Nat.le_of_dvd hNel_pos hdvd)
                  have heq_p : (ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩)).toNat =
                      (ordP (splitPrime₀ K p) (⟨y, hyK⟩ - ⟨z, hzK⟩)).toNat := by
                    have h := congrFun heq_alloc ⟨p, hpℒ⟩
                    simpa only [allocFn, dif_pos hxK, dif_pos hyK] using h
                  calc ordP (splitPrime₀ K p) (⟨y, hyK⟩ - ⟨z, hzK⟩)
                      = ((ordP (splitPrime₀ K p) (⟨y, hyK⟩ - ⟨z, hzK⟩)).toNat : ℤ) :=
                        (Int.toNat_of_nonneg hy0_nn).symm
                    _ = ((ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩)).toNat : ℤ) :=
                        congrArg (Nat.cast : ℕ → ℤ) heq_p.symm
                    _ = ordP (splitPrime₀ K p) (⟨x, hxK⟩ - ⟨z, hzK⟩) :=
                        Int.toNat_of_nonneg hx0_nn
                · omega
              rcases hP'_or with hP0 | hP1
              · rw [hP0]; exact heq0
              · rw [hP1]; omega
          · have hcP := conjPrime_eq_self_of_not_isSplitPrime K hconj P' hsp
            have hsumP := hsum_ord P'
            rw [hcP] at hsumP
            omega
        have hbound := hstep4 P.card (by omega) X hX_ge1 z hzK 𝒟 x y hxK hyK hxy hxint hyint
          ⟨fun σ => ⟨hxbox σ, hybox σ⟩,
           fun σ => ⟨(hxarch σ).1, (hxarch σ).2, (hyarch σ).1, (hyarch σ).2⟩,
           hxsmall, hord_outside⟩
        linarith
      calc S_r.card = (S_r.image allocFn).card := (Finset.card_image_of_injOn hinj_Sr).symm
        _ ≤ box.card := Finset.card_le_card hmaps
        _ ≤ C_alloc := hbox_card
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSr, Finset.card_empty]
      exact Nat.zero_le _
  -- Sum over all distances `r ∈ distSet P`
  have hmaps_dist : ∀ x ∈ S, dist x z ∈ distSet P := by
    intro x hxS
    obtain ⟨hxK, _, hxarch, _, _⟩ := hS x hxS
    have hxz_ne : x ≠ z := by
      intro heq
      have hlow := (hxarch K.val.toRingHom).1
      have hsub : (⟨x, hxK⟩ : K) - ⟨z, hzK⟩ = 0 := Subtype.ext (sub_eq_zero.mpr heq)
      rw [hsub, map_zero, norm_zero] at hlow
      have hpos : 0 < c_lo * max B ‖K.val.toRingHom ⟨z, hzK⟩‖ :=
        mul_pos hclo (lt_of_lt_of_le hB_pos (le_max_left _ _))
      linarith
    exact h8_dist_mem_distSet (hSP hxS) hzP hxz_ne
  have hS_card : S.card ≤ C_alloc * D P := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_dist]
    calc ∑ r ∈ distSet P, (S.filter (fun x => dist x z = r)).card
        ≤ ∑ _r ∈ distSet P, C_alloc := Finset.sum_le_sum hfiber_bound
      _ = (distSet P).card * C_alloc := by simp
      _ = C_alloc * D P := by rw [mul_comm]; rfl
  exact_mod_cast hS_card

end

end PlanarDistinctDistances
