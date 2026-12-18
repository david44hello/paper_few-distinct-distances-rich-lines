-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.BigOperators

/-!
# Zeros of a real polynomial on a two-coordinate grid

Write `z ∈ ℂ` as `z = s + t ω` with `s, t ∈ ℝ`, where `ω` is nonreal. If the points of a finite set
`P` have at most `A` distinct `s`-coordinates and at most `A` distinct `t`-coordinates, then a
nonzero real polynomial `p(x, y)` of total degree at most `k` vanishes at no more than `2 k A` points
`z = x + i y` of `P`.

Proof: the substitution `(s, t) ↦ (s + t Re ω, t Im ω)` is an invertible real linear change of
variables, so `q(s, t) = p(s + t Re ω, t Im ω)` is nonzero of total degree at most `k`. The zeros of
`p` in `P` correspond injectively to zeros of `q` on the grid `S × S`, where `S` is the union of the
two coordinate sets (so `|S| ≤ 2A`), and the Schwartz–Zippel bound gives at most `k |S|` of them.
-/

@[expose] public section

namespace PlanarDistinctDistances

open MvPolynomial

/-- The real coordinate `s` of `z = s + t ω`. -/
noncomputable def h3_sCoord (ω z : ℂ) : ℝ := z.re - z.im / ω.im * ω.re

/-- The real coordinate `t` of `z = s + t ω`. -/
noncomputable def h3_tCoord (ω z : ℂ) : ℝ := z.im / ω.im

theorem h3_decomp (ω z : ℂ) (hω : ω.im ≠ 0) :
    z = (h3_sCoord ω z : ℂ) + (h3_tCoord ω z : ℂ) * ω := by
  apply Complex.ext <;> simp [h3_sCoord, h3_tCoord]
  field_simp

theorem h3_coords_eq (ω z : ℂ) (hω : ω.im ≠ 0) (s t : ℝ) (h : z = (s : ℂ) + (t : ℂ) * ω) :
    h3_sCoord ω z = s ∧ h3_tCoord ω z = t := by
  have him : z.im = t * ω.im := by rw [h]; simp
  have hre : z.re = s + t * ω.re := by rw [h]; simp
  have ht : z.im / ω.im = t := by rw [him]; field_simp
  refine ⟨?_, ht⟩
  unfold h3_sCoord
  rw [ht, hre]
  ring

theorem h3_sSet_eq (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) :
    ({s : ℝ | ∃ z ∈ P, ∃ t : ℝ, z = s + t * ω} : Set ℝ) = ↑(P.image (h3_sCoord ω)) := by
  ext s
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, t, rfl⟩
    exact ⟨_, hz, (h3_coords_eq ω _ hω s t rfl).1⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, h3_tCoord ω z, h3_decomp ω z hω⟩

theorem h3_tSet_eq (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) :
    ({t : ℝ | ∃ z ∈ P, ∃ s : ℝ, z = s + t * ω} : Set ℝ) = ↑(P.image (h3_tCoord ω)) := by
  ext t
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨z, hz, s, rfl⟩
    exact ⟨_, hz, (h3_coords_eq ω _ hω s t rfl).2⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, h3_sCoord ω z, h3_decomp ω z hω⟩

theorem h3_vec_eq (ω z : ℂ) (hω : ω.im ≠ 0) :
    (![h3_sCoord ω z + ω.re * h3_tCoord ω z, ω.im * h3_tCoord ω z] : Fin 2 → ℝ) =
      ![z.re, z.im] := by
  funext i
  fin_cases i
  · simp only [h3_sCoord, h3_tCoord]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · simp only [h3_tCoord]
    simp
    field_simp

/-- The linear substitution `(x₀, x₁) ↦ (x₀ + (Re ω) x₁, (Im ω) x₁)`. -/
noncomputable def h3_subst (ω : ℂ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 + C ω.re * X 1, C ω.im * X 1]

theorem h3_totalDegree_C_mul_X_le (a : ℝ) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by simp)

theorem h3_subst_totalDegree (ω : ℂ) : ∀ i, (h3_subst ω i).totalDegree ≤ 1 := by
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · show (X 0 + C ω.re * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
    exact (totalDegree_add _ _).trans (max_le (by simp) (h3_totalDegree_C_mul_X_le _ _))
  · show (C ω.im * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1
    exact h3_totalDegree_C_mul_X_le _ _

/-- Substituting polynomials of total degree at most one does not increase the total degree. -/
theorem h3_totalDegree_bind₁_le {σ τ R : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (bind₁ f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc (f i ^ m i).totalDegree ≤ m i * (f i).totalDegree := totalDegree_pow _ _
    _ ≤ m i * 1 := Nat.mul_le_mul_left (m i) (hf i)
    _ = m i := mul_one _

theorem h3_eval_bind₁ (ω : ℂ) (p : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    eval x (bind₁ (h3_subst ω) p) = eval ![x 0 + ω.re * x 1, ω.im * x 1] p := by
  have hg : (fun i => eval₂Hom (RingHom.id ℝ) x (h3_subst ω i)) =
      ![x 0 + ω.re * x 1, ω.im * x 1] := by
    funext i
    fin_cases i <;> simp [h3_subst]
  show eval₂Hom (RingHom.id ℝ) x (bind₁ (h3_subst ω) p) =
    eval₂Hom (RingHom.id ℝ) ![x 0 + ω.re * x 1, ω.im * x 1] p
  rw [eval₂Hom_bind₁, hg]

theorem h3_bind₁_ne_zero (ω : ℂ) (hω : ω.im ≠ 0) (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) :
    bind₁ (h3_subst ω) p ≠ 0 := by
  intro h
  apply hp
  apply MvPolynomial.funext
  intro y
  have hy := congrArg (eval ![y 0 - ω.re * (y 1 / ω.im), y 1 / ω.im]) h
  rw [h3_eval_bind₁, map_zero] at hy
  have hv : (![(![y 0 - ω.re * (y 1 / ω.im), y 1 / ω.im] : Fin 2 → ℝ) 0 +
      ω.re * (![y 0 - ω.re * (y 1 / ω.im), y 1 / ω.im] : Fin 2 → ℝ) 1,
      ω.im * (![y 0 - ω.re * (y 1 / ω.im), y 1 / ω.im] : Fin 2 → ℝ) 1] : Fin 2 → ℝ) = y := by
    funext i
    fin_cases i <;> simp
    field_simp
  rw [hv] at hy
  rw [hy, map_zero]

/-- Schwartz–Zippel on the square grid `S × S`: at most `k |S|` zeros. -/
theorem h3_grid_bound (q : MvPolynomial (Fin 2) ℝ) (hq : q ≠ 0) (k : ℕ) (hqk : q.totalDegree ≤ k)
    (S : Finset ℝ) :
    ((Fintype.piFinset (fun _ : Fin 2 => S)).filter (fun x => eval x q = 0)).card ≤ k * S.card := by
  set N := ((Fintype.piFinset (fun _ : Fin 2 => S)).filter (fun x => eval x q = 0)).card with hN
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hle : N ≤ S.card ^ 2 :=
      (Finset.card_filter_le _ _).trans (Fintype.card_piFinset_const S 2).le
    rw [h0] at hle
    rw [h0]
    simpa using hle
  · have hsz := schwartz_zippel_totalDegree hq S
    have hSpos : (0 : ℚ≥0) < S.card := by exact_mod_cast hpos
    rw [div_le_div_iff₀ (by positivity) hSpos] at hsz
    have hmul : (N : ℚ≥0) * S.card ≤ ((k : ℚ≥0) * S.card) * S.card := by
      calc (N : ℚ≥0) * S.card ≤ q.totalDegree * (S.card : ℚ≥0) ^ 2 := hsz
        _ ≤ k * (S.card : ℚ≥0) ^ 2 := by gcongr
        _ = ((k : ℚ≥0) * S.card) * S.card := by ring
    have hN' : (N : ℚ≥0) ≤ k * S.card := le_of_mul_le_mul_right hmul hSpos
    exact_mod_cast hN'

theorem thm_5_8_proof (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) (A : ℝ)
    (h₁ : ({s : ℝ | ∃ z ∈ P, ∃ t : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A)
    (h₂ : ({t : ℝ | ∃ z ∈ P, ∃ s : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A)
    (k : ℕ) (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) (hk : p.totalDegree ≤ k) :
    (({z | z ∈ P ∧ MvPolynomial.eval ![z.re, z.im] p = 0} : Set ℂ).ncard : ℝ) ≤ 2 * k * A := by
  rw [h3_sSet_eq P ω hω, Set.ncard_coe_finset] at h₁
  rw [h3_tSet_eq P ω hω, Set.ncard_coe_finset] at h₂
  set q := bind₁ (h3_subst ω) p with hq
  have hq0 : q ≠ 0 := h3_bind₁_ne_zero ω hω p hp
  have hqk : q.totalDegree ≤ k :=
    (h3_totalDegree_bind₁_le _ (h3_subst_totalDegree ω) p).trans hk
  set S := P.image (h3_sCoord ω) ∪ P.image (h3_tCoord ω) with hS
  have hset : ({z | z ∈ P ∧ MvPolynomial.eval ![z.re, z.im] p = 0} : Set ℂ) =
      ↑(P.filter (fun z => MvPolynomial.eval ![z.re, z.im] p = 0)) := by
    ext z; simp
  have hZ : (P.filter (fun z => MvPolynomial.eval ![z.re, z.im] p = 0)).card ≤
      ((Fintype.piFinset (fun _ : Fin 2 => S)).filter (fun x => eval x q = 0)).card := by
    refine Finset.card_le_card_of_injOn (fun z => ![h3_sCoord ω z, h3_tCoord ω z]) ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      refine ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
      · fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz.1)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz.1)
      · rw [hq, h3_eval_bind₁]
        beta_reduce
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h3_vec_eq ω z hω]
        exact hz.2
    · intro z _ w _ hzw
      have h0 := congrFun hzw 0
      have h1 := congrFun hzw 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      rw [h3_decomp ω z hω, h3_decomp ω w hω, h0, h1]
  have hScard : (S.card : ℝ) ≤ (P.image (h3_sCoord ω)).card + (P.image (h3_tCoord ω)).card := by
    exact_mod_cast Finset.card_union_le _ _
  have hmain : ((P.filter (fun z => MvPolynomial.eval ![z.re, z.im] p = 0)).card : ℝ) ≤
      (k : ℝ) * S.card := by
    exact_mod_cast hZ.trans (h3_grid_bound q hq0 k hqk S)
  rw [hset, Set.ncard_coe_finset]
  calc _ ≤ (k : ℝ) * S.card := hmain
    _ ≤ k * (A + A) := by gcongr; exact hScard.trans (add_le_add h₁ h₂)
    _ = 2 * k * A := by ring

end PlanarDistinctDistances
