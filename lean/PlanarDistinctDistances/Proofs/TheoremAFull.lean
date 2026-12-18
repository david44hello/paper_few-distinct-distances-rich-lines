-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import PlanarDistinctDistances.Defs.PriceBox
public import PlanarDistinctDistances.Proofs.Hermite
public import PlanarDistinctDistances.Proofs.Elementary
public import PlanarDistinctDistances.Proofs.TheoremA
public import PlanarDistinctDistances.Proofs.Lines
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The structure theorem (all parts) from the bounded-box proposition

Assume the conclusion of the bounded-box proposition (parameter `T_*`, proportion `c_*`, threshold
`n_*`) and the normalisation lemma: a set `V`, `|V| ≥ 2`, that has a box of parameter `T`
with field `K` lies, after a direct similarity, in the box of algebraic integers of `K` of radius
`M |V|^{1/d}`.

* The finite list `𝒦` consists of the nonreal conjugation-stable number fields with
  `log |disc K| ≤ T_*` (finitely many by Hermite's theorem), together with `ℚ(i)`.
* Large `n`: the bounded-box proposition gives `P_* ⊆ P` with `|P_*| ≥ c_* n` and a box with field `K`; the
  normalisation puts `P_*` into the box of `𝒪_K` of radius `M n^{1/d}`. The field `K` is nonreal:
  otherwise `P_*` is collinear, so `D(P) ≥ D(P_*) ≥ |P_*| - 1 ≥ c_* n - 1`, which exceeds
  `C n/√(log 2n)` for large `n`. Hence `K ∈ 𝒦`.
* Small `n`: with `c₁ ≤ 1/n₀` one point suffices; translate it to `0 ∈ 𝒪_{ℚ(i)}`.
* Parts (2), (3) follow from part (1) via the line estimates; the constant is the minimum of the two.
-/

@[expose] public section

open scoped ComplexConjugate

namespace PlanarDistinctDistances

/-! ### The field `ℚ(i)` -/

/-- The field `ℚ(i) ⊂ ℂ`. -/
noncomputable def h12_Qi : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {Complex.I}

theorem h12_I_mem : Complex.I ∈ h12_Qi := IntermediateField.mem_adjoin_simple_self ℚ _

/-- `ℚ(i)` is a number field: `i` is a root of `X² + 1`. -/
theorem h12_Qi_finiteDimensional : FiniteDimensional ℚ h12_Qi := by
  refine IntermediateField.adjoin.finiteDimensional ?_
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  rw [Complex.I_sq]
  exact isIntegral_one.neg

/-- `ℚ(i)` is stable under complex conjugation, since `conj i = -i ∈ ℚ(i)`. -/
theorem h12_Qi_conjStable : ConjStable h12_Qi := by
  have hle : h12_Qi ≤ h12_Qi.comap (starRingEnd ℂ).toRatAlgHom := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ rfl
    change conj Complex.I ∈ h12_Qi
    rw [Complex.conj_I]
    exact neg_mem h12_I_mem
  intro z hz
  exact hle hz

theorem h12_Qi_nonreal : Nonreal h12_Qi := ⟨Complex.I, h12_I_mem, by simp⟩

/-- `0` lies in every box of nonnegative radius. -/
theorem h12_boxPt_zero (K : IntermediateField ℚ ℂ) {R : ℝ} (hR : 0 ≤ R) : BoxPt K R 0 := by
  refine ⟨K.zero_mem, isIntegral_zero, fun σ => ?_⟩
  have h0 : σ (⟨0, K.zero_mem⟩ : K) = 0 := map_zero σ
  rw [h0, norm_zero]
  exact hR

/-- A point `p ∈ P`, translated to `0`, is a box point of any nonnegative radius. -/
theorem h12_one_le_ncard (P : Finset ℂ) (K : IntermediateField ℚ ℂ) {R : ℝ} (hR : 0 ≤ R)
    {p : ℂ} (hp : p ∈ P) :
    1 ≤ ({z | z ∈ P ∧ BoxPt K R (simil 1 (-p) z)} : Set ℂ).ncard := by
  have hfin : ({z | z ∈ P ∧ BoxPt K R (simil 1 (-p) z)} : Set ℂ).Finite :=
    P.finite_toSet.subset (fun z hz => hz.1)
  have hmem : p ∈ ({z | z ∈ P ∧ BoxPt K R (simil 1 (-p) z)} : Set ℂ) := by
    refine ⟨hp, ?_⟩
    have h0 : simil 1 (-p) p = 0 := by simp [simil]
    rw [h0]
    exact h12_boxPt_zero K hR
  exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).2 ⟨p, hmem⟩)

/-! ### The finite list of fields -/

/-- The finite list `𝒦`: the nonreal conjugation-stable number fields of `log |disc| ≤ T`, and
`ℚ(i)`. Every field of a box of parameter `T` that is nonreal belongs to it. -/
theorem h12_fields (T : ℝ) : ∃ 𝒦 : Finset (IntermediateField ℚ ℂ),
    (∀ K ∈ 𝒦, FiniteDimensional ℚ K ∧ ConjStable K ∧ Nonreal K) ∧ h12_Qi ∈ 𝒦 ∧
    ∀ (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ),
      PriceBoxIn V T K γ β → Nonreal K → K ∈ 𝒦 := by
  refine ⟨((((lem_4_8_finite_proof T).inter_of_left {K | Nonreal K.1}).image
    Subtype.val).insert h12_Qi).toFinset, ?_, ?_, ?_⟩
  · intro K hK
    rw [Set.Finite.mem_toFinset] at hK
    rcases hK with rfl | ⟨⟨K', hK'⟩, ⟨⟨hconj, -⟩, hnr⟩, rfl⟩
    · exact ⟨h12_Qi_finiteDimensional, h12_Qi_conjStable, h12_Qi_nonreal⟩
    · exact ⟨hK', hconj, hnr⟩
  · rw [Set.Finite.mem_toFinset]
    exact Set.mem_insert _ _
  · intro V K γ β hbox hnr
    obtain ⟨hK, -, hconj, hlog, -⟩ := hbox
    rw [Set.Finite.mem_toFinset]
    exact Or.inr ⟨⟨K, hK⟩, ⟨⟨hconj, hlog⟩, hnr⟩, rfl⟩

/-! ### Distinct distances -/

/-- The distance set is monotone under inclusion. -/
theorem h12_distSet_mono {P Q : Finset ℂ} (h : Q ⊆ P) : distSet Q ⊆ distSet P := by
  classical
  intro r hr
  simp only [distSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hr ⊢
  obtain ⟨pq, ⟨⟨h1, h2⟩, hne⟩, rfl⟩ := hr
  exact ⟨pq, ⟨⟨h h1, h h2⟩, hne⟩, rfl⟩

/-- `D` is monotone under inclusion. -/
theorem h12_D_mono {P Q : Finset ℂ} (h : Q ⊆ P) : D Q ≤ D P :=
  Finset.card_le_card (h12_distSet_mono h)

/-- If a direct similarity maps `V` into a real field `K`, then `V` is collinear, so
`D(V) ≥ |V| - 1`. Contrapositively, `D(V) + 1 < |V|` forces `K ⊄ ℝ`. -/
theorem h12_nonreal (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ) (hγ : γ ≠ 0)
    (hV : ∀ z ∈ V, simil γ β z ∈ K) (hD : D V + 1 < V.card) : Nonreal K := by
  by_contra hnr
  have hreal : ∀ w ∈ K, w.im = 0 := fun w hw => by
    by_contra h
    exact hnr ⟨w, hw, h⟩
  have hline : ∀ z ∈ V, z ∈ line (-β / γ) (1 / γ) := by
    intro z hz
    have hw : simil γ β z = ((simil γ β z).re : ℂ) :=
      Complex.ext (by simp) (by simp [hreal _ (hV z hz)])
    refine ⟨(simil γ β z).re, ?_⟩
    rw [← hw]
    simp only [simil]
    field_simp
    ring
  have hcol := thm_4_10_collinear_proof V (-β / γ) (1 / γ) (one_div_ne_zero hγ) hline
  omega

/-- For `n ≥ exp((2C/c_*)²)`, the distance bound gives `D(P) ≤ c_* n / 2`. -/
theorem h12_D_le_half (C cstar : ℝ) (hC : 0 < C) (hcstar : 0 < cstar) (P : Finset ℂ)
    (hDB : DistBound C P) (hn : Real.exp ((2 * C / cstar) ^ 2) ≤ P.card) :
    (D P : ℝ) ≤ cstar * P.card / 2 := by
  have hA : 0 < 2 * C / cstar := by positivity
  have hnpos : (0 : ℝ) < P.card := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlog : (2 * C / cstar) ^ 2 ≤ Real.log (2 * P.card) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hsqrt : 2 * C / cstar ≤ Real.sqrt (Real.log (2 * P.card)) :=
    (Real.le_sqrt hA.le ((sq_nonneg _).trans hlog)).2 hlog
  calc (D P : ℝ) ≤ C * P.card / Real.sqrt (Real.log (2 * P.card)) := hDB
    _ ≤ C * P.card / (2 * C / cstar) := div_le_div_of_nonneg_left (by positivity) hA hsqrt
    _ = cstar * P.card / 2 := by field_simp

/-! ### Part (1) for large `n` -/

/-- Large `n`: the subset `P_*` of the bounded-box proposition, normalised, lies in the box of a field of the
list, of radius `max M 0 · n^{1/d}`. -/
theorem h12_large (Tstar cstar M0 C : ℝ) (hC : 0 < C) (hcstar : 0 < cstar)
    (hM0 : ∀ (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ), 2 ≤ V.card →
      PriceBoxIn V Tstar K γ β →
      ∃ γ' β' : ℂ, γ' ≠ 0 ∧ ∀ z ∈ V,
        BoxPt K (M0 * (V.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ' β' z))
    (𝒦 : Finset (IntermediateField ℚ ℂ))
    (hmem : ∀ (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ),
      PriceBoxIn V Tstar K γ β → Nonreal K → K ∈ 𝒦)
    (P Pstar : Finset ℂ) (hDB : DistBound C P)
    (hn1 : Real.exp ((2 * C / cstar) ^ 2) ≤ P.card) (hn2 : 2 < cstar * P.card)
    (hsub : Pstar ⊆ P) (hcard : cstar * P.card ≤ Pstar.card)
    (K : IntermediateField ℚ ℂ) (γ β : ℂ) (hbox : PriceBoxIn Pstar Tstar K γ β) :
    ∃ K ∈ 𝒦, ∃ γ β : ℂ, γ ≠ 0 ∧ cstar * P.card ≤ ({z | z ∈ P ∧
      BoxPt K (max M0 0 * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} :
        Set ℂ).ncard := by
  have h2 : 2 ≤ Pstar.card := by
    have h2r : (2 : ℝ) < Pstar.card := lt_of_lt_of_le hn2 hcard
    exact_mod_cast h2r.le
  obtain ⟨γ', β', hγ', hpts⟩ := hM0 Pstar K γ β h2 hbox
  have hDle := h12_D_le_half C cstar hC hcstar P hDB hn1
  have hDstar : D Pstar + 1 < Pstar.card := by
    have h1 : (D Pstar : ℝ) ≤ D P := by exact_mod_cast h12_D_mono hsub
    have h3 : ((D Pstar + 1 : ℕ) : ℝ) < Pstar.card := by push_cast; linarith
    exact_mod_cast h3
  have hinK : ∀ z ∈ Pstar, simil γ' β' z ∈ K := fun z hz => by
    obtain ⟨h, -⟩ := hpts z hz
    exact h
  have hnr : Nonreal K := h12_nonreal Pstar K γ' β' hγ' hinK hDstar
  refine ⟨K, hmem Pstar K γ β hbox hnr, γ', β', hγ', hcard.trans ?_⟩
  have hle : (Pstar.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hsub
  have hR : M0 * (Pstar.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤
      max M0 0 * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
    calc M0 * (Pstar.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)
        ≤ max M0 0 * (Pstar.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max M0 0 * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle (by positivity))
            (le_max_right _ _)
  have hsubset : (↑Pstar : Set ℂ) ⊆ {z | z ∈ P ∧
      BoxPt K (max M0 0 * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ' β' z)} :=
    fun z hz => ⟨hsub hz, h5_boxPt_mono (hpts z hz) hR⟩
  have hfin : ({z | z ∈ P ∧
      BoxPt K (max M0 0 * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ' β' z)} :
        Set ℂ).Finite :=
    P.finite_toSet.subset (fun z hz => hz.1)
  have hnc := Set.ncard_le_ncard hsubset hfin
  rw [Set.ncard_coe_finset] at hnc
  exact_mod_cast hnc

/-! ### The structure theorem -/

/-- Part (1) is monotone in the constant `c₁`. -/
theorem h12_thmA1_mono {C c₁ c₁' M : ℝ} {𝒦 : Finset (IntermediateField ℚ ℂ)} (hc : c₁' ≤ c₁)
    (h : ThmA1 C c₁ M 𝒦) : ThmA1 C c₁' M 𝒦 := by
  obtain ⟨hK, hP⟩ := h
  refine ⟨hK, fun P hDB => ?_⟩
  obtain ⟨K, hK𝒦, γ, β, hγ, hcnt⟩ := hP P hDB
  exact ⟨K, hK𝒦, γ, β, hγ, (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans hcnt⟩

/-- Part (1) from the bounded-box proposition and the normalisation lemma. -/
theorem h12_part1
    (hnorm : ∀ T : ℝ, ∃ M : ℝ, ∀ (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ), 2 ≤ V.card →
      PriceBoxIn V T K γ β →
      ∃ γ' β' : ℂ, γ' ≠ 0 ∧ ∀ z ∈ V,
        BoxPt K (M * (V.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ' β' z))
    (C : ℝ) (hC : 1 ≤ C) (h47 : Prop47 C) :
    ∃ c₁ M : ℝ, 0 < c₁ ∧ ∃ 𝒦 : Finset (IntermediateField ℚ ℂ), ThmA1 C c₁ M 𝒦 := by
  obtain ⟨Tstar, cstar, hcstar, nstar, hP47⟩ := h47
  obtain ⟨M0, hM0⟩ := hnorm Tstar
  obtain ⟨𝒦, h𝒦, hQi, hmem⟩ := h12_fields Tstar
  have hCpos : 0 < C := by linarith
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ,
      n₀ = nstar + ⌈Real.exp ((2 * C / cstar) ^ 2)⌉₊ + ⌈2 / cstar⌉₊ + 1 := ⟨_, rfl⟩
  have hn₀pos : (0 : ℝ) < n₀ := by
    have h : 0 < n₀ := by omega
    exact_mod_cast h
  have hc₁pos : 0 < min cstar (1 / (n₀ : ℝ)) := lt_min hcstar (by positivity)
  refine ⟨min cstar (1 / (n₀ : ℝ)), max M0 0, hc₁pos, 𝒦, h𝒦, fun P hDB => ?_⟩
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨h12_Qi, hQi, 1, 0, one_ne_zero, by simp⟩
  by_cases hn : n₀ ≤ P.card
  · have hnstar : nstar ≤ P.card := by omega
    obtain ⟨Pstar, hsub, hcard, K, γ, β, hbox, -⟩ := hP47 P hnstar hDB
    have hn1 : Real.exp ((2 * C / cstar) ^ 2) ≤ P.card := by
      have h3 := Nat.le_ceil (Real.exp ((2 * C / cstar) ^ 2))
      have h4 : ((⌈Real.exp ((2 * C / cstar) ^ 2)⌉₊ : ℕ) : ℝ) ≤ P.card := by
        have h5 : ⌈Real.exp ((2 * C / cstar) ^ 2)⌉₊ ≤ P.card := by omega
        exact_mod_cast h5
      linarith
    have hn2 : 2 < cstar * P.card := by
      have h3 := Nat.le_ceil (2 / cstar)
      have h4 : ((⌈2 / cstar⌉₊ : ℕ) : ℝ) + 1 ≤ P.card := by
        have h5 : ⌈2 / cstar⌉₊ + 1 ≤ P.card := by omega
        exact_mod_cast h5
      have h6 : 2 / cstar < P.card := by linarith
      rw [div_lt_iff₀ hcstar] at h6
      linarith
    obtain ⟨K', hK', γ', β', hγ', hcnt⟩ :=
      h12_large Tstar cstar M0 C hCpos hcstar hM0 𝒦 hmem P Pstar hDB hn1 hn2 hsub hcard K γ β hbox
    exact ⟨K', hK', γ', β', hγ',
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hcnt⟩
  · refine ⟨h12_Qi, hQi, 1, -p, one_ne_zero, ?_⟩
    have hlt : (P.card : ℝ) ≤ n₀ := by
      have h : P.card ≤ n₀ := by omega
      exact_mod_cast h
    have hle : min cstar (1 / (n₀ : ℝ)) * P.card ≤ 1 :=
      calc min cstar (1 / (n₀ : ℝ)) * P.card ≤ (1 / (n₀ : ℝ)) * P.card :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
        _ = P.card / n₀ := by ring
        _ ≤ 1 := (div_le_one hn₀pos).2 hlt
    have hR : 0 ≤ max M0 0 * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ h12_Qi) :=
      mul_nonneg (le_max_right _ _) (by positivity)
    have hone := h12_one_le_ncard P h12_Qi hR hp
    exact hle.trans (by exact_mod_cast hone)

/-- The structure theorem, all three parts, given the bounded-box proposition and the normalisation
lemma. -/
theorem thm_4_10_of_prop_4_7_of_norm
    (hnorm : ∀ T : ℝ, ∃ M : ℝ, ∀ (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ), 2 ≤ V.card →
      PriceBoxIn V T K γ β →
      ∃ γ' β' : ℂ, γ' ≠ 0 ∧ ∀ z ∈ V,
        BoxPt K (M * (V.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ' β' z))
    (C : ℝ) (hC : 1 ≤ C) (h47 : Prop47 C) :
    ∃ c₁ M : ℝ, 0 < c₁ ∧ ∃ 𝒦 : Finset (IntermediateField ℚ ℂ),
      ThmA1 C c₁ M 𝒦 ∧ ∀ P : Finset ℂ, DistBound C P → ThmA23 c₁ P := by
  obtain ⟨c₁, M, hc₁, 𝒦, h1⟩ := h12_part1 hnorm C hC h47
  obtain ⟨c, hc, h23⟩ := thm_4_10_parts23_of_lines (fun K _ => lem_4_9_count_proof K)
    (fun K _ => lem_4_9_line_proof K) C c₁ M hc₁ 𝒦 h1
  exact ⟨min c₁ c, M, lt_min hc₁ hc, 𝒦, h12_thmA1_mono (min_le_left _ _) h1,
    fun P hP => h5_thmA23_mono (min_le_right _ _) (h23 P hP)⟩

end PlanarDistinctDistances
