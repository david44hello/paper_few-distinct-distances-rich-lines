-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Box
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

/-!
# Arithmetic boxes: the field `ℚ(ζ₅)` and the lower bound on box sizes

* `ex_7_5_field_proof`: `ℚ(ζ₅) ⊂ ℂ` is stable under complex conjugation, is not contained in `ℝ`,
  and has degree `φ(5) = 4` over `ℚ`.
* `thm_7_1_card_lower_proof`: for a number field `K ⊂ ℂ` of degree `d` and `M ≥ 1`, the box
  `𝓑_K(N, M)` has at least `c N` points for `N ≥ 2`. The integer combinations `∑ aᵢ ωᵢ` of an
  integral basis `ω` with `|aᵢ| ≤ ⌊N^{1/d} / A⌋` all lie in the box, where `A` bounds every
  `∑ᵢ |σ ωᵢ|`; there are `(2⌊N^{1/d}/A⌋ + 1)^d ≥ N / A^d` of them.
-/

@[expose] public section

open scoped ComplexConjugate NumberField

namespace PlanarDistinctDistances

/-! ## The field `ℚ(ζ₅)` -/

/-- `ζ₅ = e^{2πi/5}` is a primitive fifth root of unity. -/
theorem h6_zeta5_isPrimitiveRoot : IsPrimitiveRoot zeta5 5 := by
  have h := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  simpa [zeta5] using h

theorem h6_zeta5_mem : zeta5 ∈ K5 := IntermediateField.mem_adjoin_simple_self ℚ zeta5

/-- `conj ζ₅ = ζ₅⁻¹`. -/
theorem h6_conj_zeta5 : conj zeta5 = zeta5⁻¹ := by
  unfold zeta5
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_div₀, Complex.conj_ofReal, map_ofNat]
  ring

/-- Complex conjugation maps `ℚ(ζ₅)` to itself: it fixes `ℚ` and sends `ζ₅` to `ζ₅⁻¹`. -/
theorem h6_conjStable : ConjStable K5 := by
  intro z hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx, h6_conj_zeta5]
    exact inv_mem h6_zeta5_mem
  | algebraMap q =>
    rw [show conj (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q by simp]
    exact IntermediateField.algebraMap_mem _ q
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- `Im ζ₅ = sin(2π/5) ≠ 0`. -/
theorem h6_nonreal : Nonreal K5 := by
  refine ⟨zeta5, h6_zeta5_mem, ?_⟩
  have him : zeta5.im = Real.sin (2 * Real.pi / 5) := by
    simp [zeta5, Complex.exp_im]
  rw [him]
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

/-- `[ℚ(ζ₅) : ℚ] = deg Φ₅ = φ(5) = 4`. -/
theorem h6_finrank : Module.finrank ℚ K5 = 4 := by
  have hprim := h6_zeta5_isPrimitiveRoot
  have hint : IsIntegral ℚ zeta5 := (hprim.isIntegral (by norm_num)).tower_top
  unfold K5
  rw [IntermediateField.adjoin.finrank hint, ← Polynomial.cyclotomic_eq_minpoly_rat hprim (by norm_num),
    Polynomial.natDegree_cyclotomic, Nat.totient_prime Nat.prime_five]

theorem ex_7_5_field_proof : ConjStable K5 ∧ Nonreal K5 ∧ Module.finrank ℚ K5 = 4 :=
  ⟨h6_conjStable, h6_nonreal, h6_finrank⟩

/-! ## Lower bound on the size of a box -/

/-- A box is finite: algebraic integers with all conjugates bounded form a finite set. -/
theorem h6_boxSet_finite (K : IntermediateField ℚ ℂ) [NumberField K] (N M : ℝ) :
    (boxSet K N M).Finite := by
  refine ((NumberField.Embeddings.finite_of_norm_le K ℂ
    (M * N ^ ((1 : ℝ) / Module.finrank ℚ K))).image (fun x : K => (x : ℂ))).subset ?_
  rintro z ⟨hz, hint, hb⟩
  exact ⟨⟨z, hz⟩, ⟨hint, hb⟩, rfl⟩

/-- An element of `𝒪_K` all of whose conjugates are small lies in the box. -/
theorem h6_mem_boxSet (K : IntermediateField ℚ ℂ) [NumberField K] (N M : ℝ) (y : 𝓞 K)
    (hy : ∀ σ : K →+* ℂ, ‖σ (algebraMap (𝓞 K) K y)‖ ≤ M * N ^ ((1 : ℝ) / Module.finrank ℚ K)) :
    ((algebraMap (𝓞 K) K y : K) : ℂ) ∈ boxSet K N M :=
  ⟨(algebraMap (𝓞 K) K y).2, NumberField.RingOfIntegers.isIntegral_coe y, hy⟩

/-- `|∑ aᵢ vᵢ| ≤ m ∑ |vᵢ|` when all `|aᵢ| ≤ m`. -/
theorem h6_norm_le {ι : Type*} [Fintype ι] (a : ι → ℤ) (v : ι → ℂ) (m : ℕ)
    (ha : ∀ i, |a i| ≤ m) : ‖∑ i, (a i : ℂ) * v i‖ ≤ m * ∑ i, ‖v i‖ := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  gcongr
  exact_mod_cast ha i

/-- The conjugate of an integer combination of the integral basis. -/
theorem h6_expand (K : IntermediateField ℚ ℂ) [NumberField K] (σ : K →+* ℂ)
    (a : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) :
    σ (algebraMap (𝓞 K) K ((NumberField.RingOfIntegers.basis K).equivFun.symm a)) =
      ∑ i, (a i : ℂ) * σ (algebraMap (𝓞 K) K (NumberField.RingOfIntegers.basis K i)) := by
  simp [Module.Basis.equivFun_symm_apply, map_sum, zsmul_eq_mul]

theorem thm_7_1_card_lower_proof (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (M : ℝ)
    (hM : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, 2 ≤ N → c * N ≤ ((boxSet K N M).ncard : ℝ) := by
  classical
  have : NumberField K := @NumberField.mk _ _ inferInstance ‹_›
  have hdpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  let B := NumberField.RingOfIntegers.basis K
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis B, NumberField.RingOfIntegers.rank]
  let A : ℝ := 1 + ∑ σ : K →+* ℂ, ∑ i, ‖σ (algebraMap (𝓞 K) K (B i))‖
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hApos : 0 < A := by linarith
  have hAσ : ∀ σ : K →+* ℂ, ∑ i, ‖σ (algebraMap (𝓞 K) K (B i))‖ ≤ A := fun σ => by
    have := Finset.single_le_sum (f := fun σ : K →+* ℂ => ∑ i, ‖σ (algebraMap (𝓞 K) K (B i))‖)
      (fun _ _ => by positivity) (Finset.mem_univ σ)
    linarith
  refine ⟨(A ^ Module.finrank ℚ K)⁻¹, by positivity, fun N hN => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = N ^ ((1 : ℝ) / Module.finrank ℚ K) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ Real.rpow_nonneg (by linarith) _
  have hyd : y ^ Module.finrank ℚ K = N := by
    rw [hy, one_div, Real.rpow_inv_natCast_pow (by linarith) hdpos.ne']
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊y / A⌋₊ := ⟨_, rfl⟩
  have hmA : (m : ℝ) * A ≤ M * y := by
    have h1 : (m : ℝ) ≤ y / A := hm ▸ Nat.floor_le (by positivity)
    have h2 : (m : ℝ) * A ≤ y := by rwa [le_div_iff₀ hApos] at h1
    nlinarith
  have hlt : y / A ≤ 2 * m + 1 := by
    have := Nat.lt_floor_add_one (y / A)
    rw [← hm] at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  let T : Finset (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m
  let g : (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) → ℂ :=
    fun a => ((algebraMap (𝓞 K) K (B.equivFun.symm a) : K) : ℂ)
  have hg : Function.Injective g := fun a b hab =>
    B.equivFun.symm.injective (NumberField.RingOfIntegers.coe_injective (Subtype.val_injective hab))
  have hsub : (T.image g : Set ℂ) ⊆ boxSet K N M := by
    intro z hz
    rw [Finset.coe_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    have hai : ∀ i, |a i| ≤ m := fun i =>
      abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp ha) i))
    refine h6_mem_boxSet K N M _ (fun σ => ?_)
    rw [h6_expand, ← hy]
    calc _ ≤ m * ∑ i, ‖σ (algebraMap (𝓞 K) K (B i))‖ := h6_norm_le _ _ m hai
      _ ≤ m * A := by gcongr; exact hAσ σ
      _ ≤ M * y := hmA
  have hTcard : T.card = (2 * m + 1) ^ Module.finrank ℚ K := by
    have h2m : ((m : ℤ) + 1 + (m : ℤ)).toNat = 2 * m + 1 := by omega
    simp [T, Fintype.card_piFinset, Int.card_Icc, h2m, hcard]
  have hle : (T.image g).card ≤ (boxSet K N M).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (h6_boxSet_finite K N M)
  rw [Finset.card_image_of_injective _ hg, hTcard] at hle
  calc (A ^ Module.finrank ℚ K)⁻¹ * N = (y / A) ^ Module.finrank ℚ K := by
        rw [div_pow, hyd, div_eq_inv_mul]
    _ ≤ (2 * m + 1 : ℝ) ^ Module.finrank ℚ K := pow_le_pow_left₀ (by positivity) hlt _
    _ ≤ _ := by exact_mod_cast hle

end PlanarDistinctDistances
