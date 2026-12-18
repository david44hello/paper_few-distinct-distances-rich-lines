-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import Mathlib.Data.Set.Card

/-!
# Elementary facts about collinear sets and skew coordinates

* Points on one line determine at least `|P| - 1` distinct distances: parametrize the line as
  `a + tθ`, take the point with the smallest parameter `t₀`; the distances `|t - t₀| ‖θ‖` to the
  other points are pairwise distinct.
* Writing `z = s + tω` with `s, t` real and `ω` nonreal, `P` is covered by the horizontal lines
  through the points `tω` and by the lines of direction `ω` through the real points `s`.
-/

@[expose] public section

namespace PlanarDistinctDistances

/-! ### Collinear sets -/

/-- A point of `line a θ` (`θ ≠ 0`) is `a + tθ` with `t = Re ((z - a)/θ)`. -/
theorem h1_line_param {a θ z : ℂ} (hθ : θ ≠ 0) (hz : z ∈ line a θ) :
    z = a + (((z - a) / θ).re : ℂ) * θ := by
  obtain ⟨t, rfl⟩ := hz
  have h : (a + (t : ℂ) * θ - a) / θ = t := by
    field_simp
    ring
  rw [h, Complex.ofReal_re]

/-- Membership in the distance set. -/
theorem h1_dist_mem_distSet {P : Finset ℂ} {z w : ℂ} (hz : z ∈ P) (hw : w ∈ P) (hzw : z ≠ w) :
    dist z w ∈ distSet P := by
  classical
  simp only [distSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨(z, w), ⟨⟨hz, hw⟩, hzw⟩, rfl⟩

theorem thm_4_10_collinear_proof (P : Finset ℂ) (a θ : ℂ) (hθ : θ ≠ 0)
    (hP : ∀ z ∈ P, z ∈ line a θ) :
    P.card - 1 ≤ D P := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simp
  set f : ℂ → ℝ := fun z => ((z - a) / θ).re with hf
  obtain ⟨z₀, hz₀, hmin⟩ := P.exists_min_image f hne
  have hparam : ∀ z ∈ P, z = a + (f z : ℂ) * θ := fun z hz => h1_line_param hθ (hP z hz)
  have hdist : ∀ z ∈ P, dist z z₀ = (f z - f z₀) * ‖θ‖ := by
    intro z hz
    have hsub : z - z₀ = ((f z - f z₀ : ℝ) : ℂ) * θ := by
      have h1 := hparam z hz
      have h2 := hparam z₀ hz₀
      calc z - z₀ = (a + (f z : ℂ) * θ) - (a + (f z₀ : ℂ) * θ) := by
            conv_lhs => rw [h1, h2]
        _ = ((f z - f z₀ : ℝ) : ℂ) * θ := by push_cast; ring
    rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hmin z hz))]
  have hθn : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hmaps : Set.MapsTo (fun z => dist z z₀) (P.erase z₀ : Set ℂ) (distSet P : Set ℝ) := by
    intro z hz
    have hz' := Finset.mem_erase.mp (Finset.mem_coe.mp hz)
    exact Finset.mem_coe.mpr (h1_dist_mem_distSet hz'.2 hz₀ hz'.1)
  have hinj : Set.InjOn (fun z => dist z z₀) (P.erase z₀ : Set ℂ) := by
    intro z hz w hw hzw
    have hz' := (Finset.mem_erase.mp (Finset.mem_coe.mp hz)).2
    have hw' := (Finset.mem_erase.mp (Finset.mem_coe.mp hw)).2
    simp only at hzw
    rw [hdist z hz', hdist w hw'] at hzw
    have hfe : f z = f w := by
      have := mul_right_cancel₀ hθn.ne' hzw
      linarith
    rw [hparam z hz', hparam w hw', hfe]
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_erase_of_mem hz₀] at hcard
  exact hcard

/-! ### Skew coordinates -/

/-- The `t`-coordinate of `z = s + tω`. -/
noncomputable def h1_tc (ω z : ℂ) : ℝ := z.im / ω.im

/-- The `s`-coordinate of `z = s + tω`. -/
noncomputable def h1_sc (ω z : ℂ) : ℝ := z.re - h1_tc ω z * ω.re

theorem h1_decomp {ω : ℂ} (hω : ω.im ≠ 0) (z : ℂ) :
    z = (h1_sc ω z : ℂ) + (h1_tc ω z : ℂ) * ω := by
  apply Complex.ext
  · simp [h1_sc, h1_tc]
  · simp [h1_sc, h1_tc]
    field_simp

theorem h1_coord_unique {ω z : ℂ} (hω : ω.im ≠ 0) {s t : ℝ} (h : z = s + t * ω) :
    t = h1_tc ω z ∧ s = h1_sc ω z := by
  have him : z.im = t * ω.im := by rw [h]; simp
  have hre : z.re = s + t * ω.re := by rw [h]; simp
  have ht : t = h1_tc ω z := by
    rw [h1_tc, him]
    field_simp
  refine ⟨ht, ?_⟩
  rw [h1_sc, ← ht, hre]
  ring

theorem h1_tset_eq (P : Finset ℂ) {ω : ℂ} (hω : ω.im ≠ 0) :
    ({t : ℝ | ∃ z ∈ P, ∃ s : ℝ, z = s + t * ω} : Set ℝ) = ↑(P.image (h1_tc ω)) := by
  classical
  ext t
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, s, h⟩
    exact ⟨z, hz, (h1_coord_unique hω h).1.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, h1_sc ω z, h1_decomp hω z⟩

theorem h1_sset_eq (P : Finset ℂ) {ω : ℂ} (hω : ω.im ≠ 0) :
    ({s : ℝ | ∃ z ∈ P, ∃ t : ℝ, z = s + t * ω} : Set ℝ) = ↑(P.image (h1_sc ω)) := by
  classical
  ext s
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, t, h⟩
    exact ⟨z, hz, (h1_coord_unique hω h).2.symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, h1_tc ω z, h1_decomp hω z⟩

theorem cor_5_7_proof (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) (A : ℝ)
    (h₁ : ({s : ℝ | ∃ z ∈ P, ∃ t : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A)
    (h₂ : ({t : ℝ | ∃ z ∈ P, ∃ s : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A) :
    (∃ S : Finset ℂ, (S.card : ℝ) ≤ A ∧ ∀ z ∈ P, ∃ a ∈ S, z ∈ line a 1) ∧
    (∃ S : Finset ℂ, (S.card : ℝ) ≤ A ∧ ∀ z ∈ P, ∃ a ∈ S, z ∈ line a ω) := by
  classical
  rw [h1_sset_eq P hω, Set.ncard_coe_finset] at h₁
  rw [h1_tset_eq P hω, Set.ncard_coe_finset] at h₂
  refine ⟨⟨(P.image (h1_tc ω)).image (fun t : ℝ => (t : ℂ) * ω), ?_, ?_⟩,
    ⟨(P.image (h1_sc ω)).image (fun s : ℝ => (s : ℂ)), ?_, ?_⟩⟩
  · exact le_trans (by exact_mod_cast Finset.card_image_le) h₂
  · intro z hz
    refine ⟨(h1_tc ω z : ℂ) * ω,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hz), h1_sc ω z, ?_⟩
    conv_lhs => rw [h1_decomp hω z]
    ring
  · exact le_trans (by exact_mod_cast Finset.card_image_le) h₁
  · intro z hz
    exact ⟨(h1_sc ω z : ℂ), Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hz),
      h1_tc ω z, h1_decomp hω z⟩

end PlanarDistinctDistances
