-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.NumberTheory.NumberField.House

/-!
# Counting parallel lines in an arithmetic box

Use the sum and difference of a rotated point and its conjugate. Each lies in
an integral eigenspace of rank at most half the field degree. Reduction modulo
an integer just larger than the diameter is injective on each bounded slice.
This replaces Euclidean packing and avoids the loss of a square root of the degree.
-/

open NumberField Module
open scoped ComplexConjugate

namespace PlanarDistinctDistances

noncomputable section

section Arithmetic

variable {F : Type} [Field F] [NumberField F]

/-- Algebraic integers on which the endomorphism acts by a fixed scalar. -/
private def slice (τ : F →+* F) (c : F) : Submodule ℤ (𝓞 F) where
  carrier := {x | τ (x : F) = c * (x : F)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change τ (x : F) = c * (x : F) at hx
    change τ (y : F) = c * (y : F) at hy
    change τ (algebraMap (𝓞 F) F (x + y)) = c * algebraMap (𝓞 F) F (x + y)
    rw [map_add, map_add, hx, hy, mul_add]
  smul_mem' := by
    intro n x hx
    change τ (x : F) = c * (x : F) at hx
    change τ (algebraMap (𝓞 F) F (n • x)) = c * algebraMap (𝓞 F) F (n • x)
    rw [map_zsmul, map_zsmul, hx, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]

/-- If `w` is moved by `τ`, the map `(x,y) ↦ x + w y` embeds two copies
of the same eigenspace in the ring of integers. -/
private theorem slice_rank (τ : F →+* F) (hτ : τ ≠ RingHom.id F) (c : F) (hc : c ≠ 0) :
    finrank ℤ (slice τ c) + finrank ℤ (slice τ c) ≤ finrank ℚ F := by
  obtain ⟨w, hw⟩ : ∃ w : 𝓞 F, τ (w : F) ≠ (w : F) := by
    by_contra! h
    exact hτ (IsFractionRing.ringHom_ext (A := 𝓞 F) h)
  let S := slice τ c
  let f : S × S →ₗ[ℤ] 𝓞 F :=
    (S.subtype.comp (LinearMap.fst ℤ S S)) +
    (LinearMap.mulLeft ℤ w).comp (S.subtype.comp (LinearMap.snd ℤ S S))
  have h_inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ h
    change x.val + w * y.val = 0 at h
    have e := congrArg (algebraMap (𝓞 F) F) h
    rw [map_add, map_mul, map_zero] at e
    have hx : τ (x.val : F) = c * (x.val : F) := x.prop
    have hy : τ (y.val : F) = c * (y.val : F) := y.prop
    have e' := congrArg τ e
    rw [map_add, map_mul, map_zero, hx, hy] at e'
    have he : c * (τ (w : F) - (w : F)) * (y.val : F) = 0 := by
      linear_combination e' - c * e
    have hy0 : y = 0 := by
      apply Subtype.ext
      apply RingOfIntegers.coe_injective
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hc (sub_ne_zero.mpr hw))
    subst y
    have hx0 : x = 0 := Subtype.ext (by simpa using h)
    exact Prod.ext hx0 rfl
  have h := LinearMap.finrank_le_finrank_of_injective h_inj
  rw [finrank_prod, RingOfIntegers.rank] at h
  exact h

/-- Distinct algebraic integers of house at most `R` remain distinct modulo
`n` in any submodule containing them if `2R < n`. -/
private theorem mod_inj (S : Submodule ℤ (𝓞 F)) (R : ℝ) (n : ℕ) (hn : 2 * R < n)
    (x y : S) (hx : ∀ σ : F →+* ℂ, ‖σ (x.val : F)‖ ≤ R)
    (hy : ∀ σ : F →+* ℂ, ‖σ (y.val : F)‖ ≤ R)
    (he : ModN.mkQ n x = ModN.mkQ n y) : x = y := by
  obtain ⟨u, hu⟩ := (Submodule.Quotient.eq (LinearMap.range (LinearMap.lsmul ℤ S n))).mp he
  rw [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul] at hu
  by_contra hxy
  have hu0 : u.val ≠ 0 := by
    intro hz
    have : u = 0 := Subtype.ext hz
    rw [this, smul_zero] at hu
    exact hxy (sub_eq_zero.mp hu.symm)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hu0
  let g := (σ.comp (algebraMap (𝓞 F) F)).toAddMonoidHom.comp S.subtype.toAddMonoidHom
  have heq := congrArg g hu
  rw [map_nsmul, map_sub] at heq
  change 1 ≤ ‖g u‖ at hσ
  have hbig : (n : ℝ) ≤ ‖n • g u‖ := by
    rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
    exact le_mul_of_one_le_right (by positivity) hσ
  rw [heq] at hbig
  exact hn.not_ge (hbig.trans ((norm_sub_le _ _).trans
    ((add_le_add (hx σ) (hy σ)).trans (by rw [two_mul]))))

/-- A set of algebraic integers bounded at all embeddings injects into the
finite quotient of any containing integral submodule by an integer above its diameter. -/
public theorem bounded_integer_count {α : Type} (S : Submodule ℤ (𝓞 F)) (R : ℝ) (hR : 0 ≤ R)
    (f : α → S) (hf : Function.Injective f)
    (hb : ∀ x, ∀ σ : F →+* ℂ, ‖σ ((f x).val : F)‖ ≤ R) :
    Finite α ∧ (Nat.card α : ℝ) ≤ (1 + 2 * R) ^ finrank ℤ S := by
  let n := ⌊2 * R⌋₊ + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hn : 2 * R < n := by simpa [n] using Nat.lt_floor_add_one (2 * R)
  have hn' : (n : ℝ) ≤ 1 + 2 * R := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * R by positivity)]
  have hj : Function.Injective (ModN.mkQ n ∘ f) :=
    fun x y he => hf (mod_inj _ R n hn _ _ (hb x) (hb y) he)
  have hcard := Nat.card_le_card_of_injective _ hj
  rw [ModN.natCard_eq] at hcard
  refine ⟨Finite.of_injective _ hj, ?_⟩
  calc
    (Nat.card α : ℝ) ≤ (n : ℝ) ^ finrank ℤ S := by exact_mod_cast hcard
    _ ≤ (1 + 2 * R) ^ finrank ℤ S := by gcongr

private theorem card_slice {α : Type} (τ : F →+* F) (hτ : τ ≠ RingHom.id F)
    (c : F) (hc : c ≠ 0) (R : ℝ) (hR : 0 ≤ R)
    (f : α → slice τ c) (hf : Function.Injective f)
    (hb : ∀ x, ∀ σ : F →+* ℂ, ‖σ ((f x).val : F)‖ ≤ R) :
    (Nat.card α : ℝ) ≤ (1 + 2 * R) ^ ((finrank ℚ F : ℝ) / 2) := by
  have hr : (finrank ℤ (slice τ c) : ℝ) + finrank ℤ (slice τ c) ≤ finrank ℚ F := by
    exact_mod_cast slice_rank τ hτ c hc
  calc
    (Nat.card α : ℝ) ≤ (1 + 2 * R) ^ finrank ℤ (slice τ c) :=
      (bounded_integer_count _ R hR f hf hb).2
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end Arithmetic

variable {K : IntermediateField ℚ ℂ}

private def restrictConj (h : ConjStable K) : K →+* K where
  toFun x := ⟨conj (x : ℂ), h _ x.prop⟩
  map_one' := Subtype.ext (map_one (conj : ℂ →+* ℂ))
  map_zero' := Subtype.ext (map_zero (conj : ℂ →+* ℂ))
  map_add' x y := Subtype.ext (map_add (conj : ℂ →+* ℂ) (x : ℂ) (y : ℂ))
  map_mul' x y := Subtype.ext (map_mul (conj : ℂ →+* ℂ) (x : ℂ) (y : ℂ))

private theorem restrictConj_ne (h : ConjStable K) (hnr : Nonreal K) :
    restrictConj h ≠ RingHom.id K := by
  obtain ⟨z, hz, him⟩ := hnr
  intro e
  have he : conj z = z :=
    congrArg (fun x : K => (x : ℂ)) (DFunLike.congr_fun e (⟨z, hz⟩ : K))
  exact him (Complex.conj_eq_iff_im.mp he)

private theorem box_conj {R : ℝ} {z : ℂ} (h : ConjStable K) (hz : BoxPt K R z) :
    BoxPt K R (conj z) := by
  obtain ⟨hz, hi, hb⟩ := hz
  exact ⟨h _ hz, map_isIntegral_int (restrictConj h) hi,
    fun σ => hb (σ.comp (restrictConj h))⟩

private theorem box_mul {r s : ℝ} {z w : ℂ} (hz : BoxPt K r z) (hw : BoxPt K s w) :
    BoxPt K (r * s) (z * w) := by
  obtain ⟨hz, hi, hb⟩ := hz
  obtain ⟨hw, hj, he⟩ := hw
  refine ⟨K.mul_mem hz hw, hi.mul hj, fun σ => ?_⟩
  change ‖σ ((⟨z, hz⟩ : K) * ⟨w, hw⟩)‖ ≤ _
  rw [map_mul, norm_mul]
  exact mul_le_mul (hb σ) (he σ) (norm_nonneg _) ((norm_nonneg _).trans (hb σ))

public theorem box_sub_double {r : ℝ} {z w : ℂ} (hz : BoxPt K r z) (hw : BoxPt K r w) :
    BoxPt K (2 * r) (z - w) := by
  obtain ⟨hz, hi, hb⟩ := hz
  obtain ⟨hw, hj, he⟩ := hw
  refine ⟨K.sub_mem hz hw, hi.sub hj, fun σ => ?_⟩
  change ‖σ ((⟨z, hz⟩ : K) - ⟨w, hw⟩)‖ ≤ _
  rw [map_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb σ) (he σ))

private theorem box_add {r : ℝ} {z w : ℂ} (hz : BoxPt K r z) (hw : BoxPt K r w) :
    BoxPt K (2 * r) (z + w) := by
  obtain ⟨hz, hi, hb⟩ := hz
  obtain ⟨hw, hj, he⟩ := hw
  refine ⟨K.add_mem hz hw, hi.add hj, fun σ => ?_⟩
  change ‖σ ((⟨z, hz⟩ : K) + ⟨w, hw⟩)‖ ≤ _
  rw [map_add, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb σ) (he σ))

private theorem box_nonneg {R : ℝ} {z : ℂ} (hz : BoxPt K R z) : 0 ≤ R := by
  obtain ⟨_, _, hb⟩ := hz
  exact (norm_nonneg _).trans (hb K.val.toRingHom)

public theorem card_axis [FiniteDimensional ℚ K] {α : Type}
    (h : ConjStable K) (hnr : Nonreal K) (c : K) (hc : c ≠ 0)
    (s R : ℝ) (hs : 0 ≤ s) (hR : 0 ≤ R)
    (f : α → ℂ) (hf : Function.Injective f)
    (he : ∀ x, conj (f x) = (c : ℂ) * f x)
    (hb : ∀ x, BoxPt K (2 * (s * R)) (f x)) :
    (Nat.card α : ℝ) ≤ (1 + 4 * Real.sqrt (finrank ℚ K) * s * R) ^ ((finrank ℚ K : ℝ) / 2) := by
  let : NumberField K := @NumberField.mk _ _ inferInstance inferInstance
  choose hm hi hb' using hb
  let g : α → slice (restrictConj h) c := fun x =>
    ⟨⟨⟨f x, hm x⟩, hi x⟩, show restrictConj h ⟨f x, hm x⟩ = c * ⟨f x, hm x⟩ from
      Subtype.ext (he x)⟩
  have hg : Function.Injective g := by
    intro x y e
    exact hf (congrArg (fun z : slice (restrictConj h) c => ((z.val : K) : ℂ)) e)
  refine (card_slice _ (restrictConj_ne h hnr) c hc (2 * (s * R)) (by positivity)
    g hg hb').trans ?_
  have hd : 1 ≤ Real.sqrt (finrank ℚ K) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (finrank_pos (R := ℚ) (M := K))
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [show 2 * (2 * (s * R)) = 4 * 1 * s * R by ring]
  gcongr

/-- Level sets of the skew part are precisely the parallel lines. -/
private theorem line_test (a z θ : ℂ) (hθ : θ ≠ 0) :
    z ∈ line a θ ↔ z * conj θ - conj (z * conj θ) = a * conj θ - conj (a * conj θ) := by
  have hc : conj θ ≠ 0 := by simpa using hθ
  constructor
  · rintro ⟨t, rfl⟩
    simp only [map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  · intro e
    have hr : conj ((z - a) / θ) = (z - a) / θ := by
      rw [map_div₀, div_eq_div_iff hc hθ, map_sub]
      simp only [map_mul, Complex.conj_conj] at e
      linear_combination -e
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.mp hr
    exact ⟨t, by rw [← ht, div_mul_cancel₀ _ hθ]; ring⟩

/-- Bound the number of lines by counting distinct skew parts. -/
public theorem lem_4_9_count_proof (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K) (θ : ℂ) (Rθ : ℝ) (hθ0 : θ ≠ 0) (hθ : BoxPt K Rθ θ)
    (s : ℝ) (hs : 1 ≤ s) (V : Finset ℂ) (hV : ∀ z ∈ V, BoxPt K s z) :
    ({ℓ : Set ℂ | ∃ a ∈ V, ℓ = line a θ}.ncard : ℝ) ≤
      (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2) := by
  let L := {ℓ : Set ℂ | ∃ a ∈ V, ℓ = line a θ}
  have hr : ∀ ℓ : L, ∃ a ∈ V, ℓ.val = line a θ := fun ℓ => ℓ.prop
  choose rep hm he using hr
  let f : L → ℂ := fun ℓ => rep ℓ * conj θ - conj (rep ℓ * conj θ)
  have hf : Function.Injective f := by
    intro j k e
    apply Subtype.ext
    rw [he j, he k]
    ext z
    rw [line_test _ _ _ hθ0, line_test _ _ _ hθ0]
    exact eq_iff_eq_cancel_left.mpr e
  rw [← Nat.card_coe_set_eq]
  refine card_axis hconj hnr (-1) (by simp) s Rθ (by linarith) (box_nonneg hθ) f hf ?_ ?_
  · intro x
    simp only [f, map_sub, Complex.conj_conj, IntermediateField.coe_neg,
      IntermediateField.coe_one, neg_one_mul, neg_sub]
  · intro x
    have hb := box_mul (hV _ (hm x)) (box_conj hconj hθ)
    exact box_sub_double hb (box_conj hconj hb)

/-- Bound the points on a line by counting distinct symmetric parts. -/
public theorem lem_4_9_line_proof (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K) (θ : ℂ) (Rθ : ℝ) (hθ0 : θ ≠ 0) (hθ : BoxPt K Rθ θ)
    (s : ℝ) (hs : 1 ≤ s) (V : Finset ℂ) (hV : ∀ z ∈ V, BoxPt K s z) (a : ℂ) (_ha : a ∈ V) :
    (({z | z ∈ V ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤
      (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2) := by
  let U := {z : ℂ | z ∈ V ∧ z ∈ line a θ}
  let f : U → ℂ := fun z => z.val * conj θ + conj (z.val * conj θ)
  have hf : Function.Injective f := by
    intro z w e
    have h₁ := (line_test _ _ _ hθ0).mp z.prop.2
    have h₂ := (line_test _ _ _ hθ0).mp w.prop.2
    have hc : conj θ ≠ 0 := by simpa using hθ0
    apply Subtype.ext
    apply mul_right_cancel₀ hc
    dsimp only [f] at e
    linear_combination (e + h₁ - h₂) / 2
  rw [← Nat.card_coe_set_eq]
  refine card_axis hconj hnr 1 one_ne_zero s Rθ (by linarith) (box_nonneg hθ) f hf ?_ ?_
  · intro x
    simp only [f, map_add, Complex.conj_conj, IntermediateField.coe_one, one_mul, add_comm]
  · intro x
    have hb := box_mul (hV _ x.prop.1) (box_conj hconj hθ)
    exact box_add hb (box_conj hconj hb)

/-- Specialization to horizontal lines. -/
public theorem lem_4_9_line_one_proof (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K)
    (s : ℝ) (hs : 1 ≤ s) (V : Finset ℂ) (hV : ∀ z ∈ V, BoxPt K s z) (a : ℂ) (ha : a ∈ V) :
    (({z | z ∈ V ∧ z ∈ line a 1} : Set ℂ).ncard : ℝ) ≤
      (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s) ^ ((Module.finrank ℚ K : ℝ) / 2) := by
  have h1 : BoxPt K 1 1 := by
    refine ⟨K.one_mem, isIntegral_one, fun σ => ?_⟩
    change ‖σ 1‖ ≤ 1
    simp
  simpa only [mul_one] using
    lem_4_9_line_proof K hconj hnr 1 1 one_ne_zero h1 s hs V hV a ha

end

end PlanarDistinctDistances
