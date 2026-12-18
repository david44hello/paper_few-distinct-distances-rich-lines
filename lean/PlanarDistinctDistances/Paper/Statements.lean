-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Defs.Basic
public import PlanarDistinctDistances.Defs.Structure
public import PlanarDistinctDistances.Defs.Box
public import PlanarDistinctDistances.Proofs.BoundedBox
public import PlanarDistinctDistances.Proofs.TheoremAFull
public import PlanarDistinctDistances.Proofs.Normalize
public import PlanarDistinctDistances.Proofs.Counting
public import PlanarDistinctDistances.Proofs.Units
public import PlanarDistinctDistances.Proofs.AlmostAll
public import PlanarDistinctDistances.Proofs.BoxLines
public import PlanarDistinctDistances.Defs.Lattice
public import PlanarDistinctDistances.Defs.PriceBox
public import PlanarDistinctDistances.Defs.Assertions
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import PlanarDistinctDistances.Proofs.FieldMembership
public import PlanarDistinctDistances.Proofs.Pieces
public import PlanarDistinctDistances.Proofs.Lines
public import PlanarDistinctDistances.Proofs.TheoremA
public import PlanarDistinctDistances.Proofs.Box
public import PlanarDistinctDistances.Proofs.Curves
public import PlanarDistinctDistances.Proofs.Zeta5
public import PlanarDistinctDistances.Proofs.Hermite
public import PlanarDistinctDistances.Proofs.Elementary
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The paper's claims

One theorem per formalized claim, named by the paper's numbering.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors
open NumberField

namespace PlanarDistinctDistances

/-! ## Section 4 -/

/-- Lemma 4.8 (1) (Hermite–Minkowski): for every `T`, the conjugation-stable number fields
`K ⊂ ℂ` with `log |disc K| ≤ T` form a finite set. -/
theorem lem_4_8_finite (T : ℝ) :
    {K : {F : IntermediateField ℚ ℂ // FiniteDimensional ℚ F} |
      haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
      ConjStable K.1 ∧ Real.log |(NumberField.discr K : ℝ)| ≤ T}.Finite :=
  lem_4_8_finite_proof T

/-- Lemma 4.8 (2): for every `T` there is `M = M(T)` such that whenever `V ⊂ ℂ`, `|V| = m ≥ 2`, admits a box of
parameter `T` (Price's Definition 1.2) with field `K`, some direct similarity `φ` maps `V` into `𝒪_K` with
`|σ φ(z)| ≤ M m^{1/d}` for every `z ∈ V` and every embedding `σ`, `d = [K : ℚ]`. -/
theorem lem_4_8_norm (T : ℝ) :
    ∃ M : ℝ, ∀ (V : Finset ℂ) (K : IntermediateField ℚ ℂ) (γ β : ℂ), 2 ≤ V.card →
      PriceBoxIn V T K γ β →
      ∃ γ' β' : ℂ, γ' ≠ 0 ∧ ∀ z ∈ V,
        BoxPt K (M * (V.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ' β' z) :=
  lem_4_8_norm_proof T

/-- Lemma 4.9 (1): `K ⊂ ℂ` conjugation-stable, `K ⊄ ℝ`, of degree `d`; `θ ∈ 𝒪_K ∖ {0}` with
all conjugates of modulus at most `Rθ` (so `Rθ ≥ |θ|_K`); `s ≥ 1`; `V ⊆ 𝒪_K` with all conjugates of
modulus at most `s`. The lines parallel to `θ` meeting `V` number at most
`(1 + 4 √d s Rθ)^{d/2}`. -/
theorem lem_4_9_count (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K) (θ : ℂ) (Rθ : ℝ) (hθ0 : θ ≠ 0) (hθ : BoxPt K Rθ θ)
    (s : ℝ) (hs : 1 ≤ s) (V : Finset ℂ) (hV : ∀ z ∈ V, BoxPt K s z) :
    ({ℓ : Set ℂ | ∃ a ∈ V, ℓ = line a θ}.ncard : ℝ) ≤
      (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2) :=
  lem_4_9_count_proof K hconj hnr θ Rθ hθ0 hθ s hs V hV

/-- Lemma 4.9 (2), general `θ`: each line parallel to `θ` through a point of `V` contains at most
`(1 + 4 √d s Rθ)^{d/2}` points of `V`. -/
theorem lem_4_9_line (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K) (θ : ℂ) (Rθ : ℝ) (hθ0 : θ ≠ 0) (hθ : BoxPt K Rθ θ)
    (s : ℝ) (hs : 1 ≤ s) (V : Finset ℂ) (hV : ∀ z ∈ V, BoxPt K s z) (a : ℂ) (ha : a ∈ V) :
    (({z | z ∈ V ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤
      (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s * Rθ) ^ ((Module.finrank ℚ K : ℝ) / 2) :=
  lem_4_9_line_proof K hconj hnr θ Rθ hθ0 hθ s hs V hV a ha

/-- Lemma 4.9 (2), `θ = 1`: each line parallel to the real axis through a point of `V` contains at
most `(1 + 4 √d s)^{d/2}` points of `V`. -/
theorem lem_4_9_line_one (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K)
    (s : ℝ) (hs : 1 ≤ s) (V : Finset ℂ) (hV : ∀ z ∈ V, BoxPt K s z) (a : ℂ) (ha : a ∈ V) :
    (({z | z ∈ V ∧ z ∈ line a 1} : Set ℂ).ncard : ℝ) ≤
      (1 + 4 * Real.sqrt (Module.finrank ℚ K) * s) ^ ((Module.finrank ℚ K : ℝ) / 2) :=
  lem_4_9_line_one_proof K hconj hnr s hs V hV a ha

/-- Proof of Theorem 4.10, "the field is nonreal": points on one line determine at least
`|P| - 1` distinct distances. -/
theorem thm_4_10_collinear (P : Finset ℂ) (a θ : ℂ) (hθ : θ ≠ 0) (hP : ∀ z ∈ P, z ∈ line a θ) :
    P.card - 1 ≤ D P :=
  thm_4_10_collinear_proof P a θ hθ hP

/-- Theorem 4.10 (2) and (3), given Theorem 4.10 (1): if the conclusion of part (1) holds for the
distance constant `C` with constants `c₁ > 0`, `M` and a finite list `𝒦`, then there is `c > 0`
such that every `P` with `D(P) ≤ C n/√(log 2n)` satisfies parts (2) and (3) with constant `c`. -/
theorem thm_4_10_parts23 (C c₁ M : ℝ) (hc₁ : 0 < c₁) (𝒦 : Finset (IntermediateField ℚ ℂ))
    (h1 : ThmA1 C c₁ M 𝒦) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, DistBound C P → ThmA23 c P :=
  thm_4_10_parts23_of_lines (fun K _ => lem_4_9_count K) (fun K _ => lem_4_9_line K) C c₁ M hc₁ 𝒦 h1

/-- Proposition 4.7 (Bounded box), given Propositions 3.9 and 4.5: for `C ≥ 1`, if Proposition 3.9 holds for `C`
and every `0 < δ < 0.01`, and Proposition 4.5 holds for the constant `10 C`, then the conclusion of
Proposition 4.7 holds for `C`. -/
theorem prop_4_7_of_props (C : ℝ) (hC : 1 ≤ C)
    (h39 : ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → Prop39 C δ) (h45 : Prop45 (10 * C)) : Prop47 C :=
  prop_4_7_of_props_proof C hC h39 h45

/-- Theorem 4.10 (Theorem A), all three parts, given Proposition 4.7: if the conclusion of Proposition 4.7
(Bounded box) holds for `C ≥ 1`, then there are `c₁ > 0`, `M` and a finite list `𝒦` of nonreal
conjugation-stable number fields such that every `P` with `D(P) ≤ C n/√(log 2n)` satisfies parts (1), (2) and
(3) with these constants. -/
theorem thm_4_10_of_prop_4_7 (C : ℝ) (hC : 1 ≤ C) (h47 : Prop47 C) :
    ∃ c₁ M : ℝ, 0 < c₁ ∧ ∃ 𝒦 : Finset (IntermediateField ℚ ℂ),
      ThmA1 C c₁ M 𝒦 ∧ ∀ P : Finset ℂ, DistBound C P → ThmA23 c₁ P :=
  thm_4_10_of_prop_4_7_of_norm lem_4_8_norm C hC h47

/-- Theorem 4.10 (Theorem A), all three parts, given Propositions 3.9 and 4.5 (the fixed-constant forms of
Price's Assertions B and C). -/
theorem thm_4_10_of_props (C : ℝ) (hC : 1 ≤ C)
    (h39 : ∀ δ : ℝ, 0 < δ → δ < 1 / 100 → Prop39 C δ) (h45 : Prop45 (10 * C)) :
    ∃ c₁ M : ℝ, 0 < c₁ ∧ ∃ 𝒦 : Finset (IntermediateField ℚ ℂ),
      ThmA1 C c₁ M 𝒦 ∧ ∀ P : Finset ℂ, DistBound C P → ThmA23 c₁ P :=
  thm_4_10_of_prop_4_7 C hC (prop_4_7_of_props C hC h39 h45)

/-- Proof of Theorem 4.10, parts (2) and (3), from the arithmetic core alone (no distance
hypothesis): for a nonreal conjugation-stable number field `K ⊂ ℂ` and constants `c₁ > 0`, `M`, there is
`c > 0` such that every finite `P` of which, after a direct similarity, at least `c₁ |P|` points lie in
`𝒪_K` with all conjugates of modulus at most `M |P|^{1/d}`, satisfies parts (2) and (3) with constant `c`. -/
theorem thm_4_10_rich_lines (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (hnr : Nonreal K) (c₁ M : ℝ) (hc₁ : 0 < c₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ,
      (∃ γ β : ℂ, γ ≠ 0 ∧ c₁ * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard) →
      ThmA23 c P :=
  thm_4_10_rich_lines_of_lines (fun K _ => lem_4_9_count K) (fun K _ => lem_4_9_line K) K hconj hnr c₁ M hc₁

/-! ## Section 5 -/

/-- Theorem 5.2, Steps 1–2 (every point lies in `K`), finite form: if `K ⊂ ℂ` is conjugation-stable
and more than `2 D(P)` points of `P` lie in `K`, then every point of `P` lies in `K`. -/
theorem thm_5_2_field (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) (P U : Finset ℂ)
    (hUP : U ⊆ P) (hUK : ∀ x ∈ U, x ∈ K) (hU : 2 * D P < U.card) : ∀ z ∈ P, z ∈ K :=
  thm_5_2_field_proof K hconj P U hUP hUK hU

/-- Theorem 5.2, first assertion ("every `z ∈ P` lies in `K`"), given Theorem 4.10 (1): for large `n`,
the direct similarity and field of part (1) put every point of `P` into `K`. -/
theorem thm_5_2_field_of_thmA1 (C c₁ M : ℝ) (hc₁ : 0 < c₁) (𝒦 : Finset (IntermediateField ℚ ℂ))
    (h1 : ThmA1 C c₁ M 𝒦) :
    ∃ n₁ : ℕ, ∀ P : Finset ℂ, n₁ ≤ P.card → DistBound C P →
      ∃ K ∈ 𝒦, ∃ γ β : ℂ, γ ≠ 0 ∧
        c₁ * P.card ≤ ({z | z ∈ P ∧
          BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (simil γ β z)} : Set ℂ).ncard ∧
        ∀ z ∈ P, simil γ β z ∈ K :=
  thm_5_2_field_of_thmA1_proof C c₁ M hc₁ 𝒦 h1

/-- Lemma 5.3 (Counting in a box), for any number field `F`: there is `c_F` such that for every
fractional ideal `𝔞 ⊇ 𝒪_F` and all `s_w ≥ 1`, the elements `λ ∈ 𝔞` with `|ρ λ| ≤ s_w` at every infinite
place form a finite set of at most `c_F (N𝔞)⁻¹ ∏_w s_w^{e_w}` elements. -/
theorem lem_5_3 (F : Type*) [Field F] [NumberField F] :
    ∃ c : ℝ, ∀ 𝔞 : FractionalIdeal (𝓞 F)⁰ F, 1 ≤ 𝔞 →
      ∀ s : InfinitePlace F → ℝ, (∀ w, 1 ≤ s w) →
        ({x : F | x ∈ 𝔞 ∧ ∀ w, w x ≤ s w} : Set F).Finite ∧
        (({x : F | x ∈ 𝔞 ∧ ∀ w, w x ≤ s w} : Set F).ncard : ℝ) ≤
          c * ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ)⁻¹ * ∏ w, s w ^ w.mult :=
  lem_5_3_proof F

/-- Lemma 5.4 (Balancing by units), for any number field `F`: there is `κ_F ≥ 1` such that for every
nonzero `v ∈ F²` some unit `η ∈ 𝒪_F^×` satisfies `κ_F⁻¹ R(v) ≤ ‖ρ(η v)‖ ≤ κ_F R(v)` at every infinite
place. -/
theorem lem_5_4 (F : Type*) [Field F] [NumberField F] :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ v : F × F, v ≠ 0 → ∃ η : (𝓞 F)ˣ, ∀ w : InfinitePlace F,
      κ⁻¹ * sizeR F v ≤ placeNorm w (((η : 𝓞 F) : F) * v.1, ((η : 𝓞 F) : F) * v.2) ∧
      placeNorm w (((η : 𝓞 F) : F) * v.1, ((η : 𝓞 F) : F) * v.2) ≤ κ * sizeR F v :=
  lem_5_4_proof F

/-- Corollary 5.7, given the projection bounds of Theorem 5.6: write `z = s + t ω` (`s, t ∈ ℝ`,
`ω ∉ ℝ`). If each coordinate takes at most `A` values on `P`, then `P` is covered by at most `A`
lines parallel to the real axis, and by at most `A` lines parallel to `ω`. -/
theorem cor_5_7 (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) (A : ℝ)
    (h₁ : ({s : ℝ | ∃ z ∈ P, ∃ t : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A)
    (h₂ : ({t : ℝ | ∃ z ∈ P, ∃ s : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A) :
    (∃ S : Finset ℂ, (S.card : ℝ) ≤ A ∧ ∀ z ∈ P, ∃ a ∈ S, z ∈ line a 1) ∧
    (∃ S : Finset ℂ, (S.card : ℝ) ≤ A ∧ ∀ z ∈ P, ∃ a ∈ S, z ∈ line a ω) :=
  cor_5_7_proof P ω hω A h₁ h₂

/-- Theorem 5.8, given the projection bounds of Theorem 5.6: write `z = s + t ω` (`s, t ∈ ℝ`,
`ω ∉ ℝ`). If each coordinate takes at most `A` values on `P`, then every nonzero real polynomial of
degree at most `k` in the plane coordinates `(Re z, Im z)` vanishes at at most `2 k A` points
of `P`. -/
theorem thm_5_8 (P : Finset ℂ) (ω : ℂ) (hω : ω.im ≠ 0) (A : ℝ)
    (h₁ : ({s : ℝ | ∃ z ∈ P, ∃ t : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A)
    (h₂ : ({t : ℝ | ∃ z ∈ P, ∃ s : ℝ, z = s + t * ω} : Set ℝ).ncard ≤ A)
    (k : ℕ) (p : MvPolynomial (Fin 2) ℝ) (hp : p ≠ 0) (hk : p.totalDegree ≤ k) :
    (({z | z ∈ P ∧ MvPolynomial.eval ![z.re, z.im] p = 0} : Set ℂ).ncard : ℝ) ≤ 2 * k * A :=
  thm_5_8_proof P ω hω A h₁ h₂ k p hp hk

/-! ## Section 6 -/

/-- Remark 6.2 (Theorem 5.6 gives Theorem 6.1), with the weight `W(z)` in place of `Q(z) H(z)`: suppose a point
`z ∈ P` is determined by its two coordinates `s z, t z`; every `z ∈ P` has a positive integer `q ≤ W(z)` with
`q z ∈ 𝒪_K` and all conjugates of `q z` at most `q B W(z) n^{1/d}`; and for every `X ≥ X₀` the points with
`X ≤ W(z) < 2X` have at most `√n / X²` values of each coordinate (the tail bound in Theorem 5.6). Then for each
`ε > 0` there are a positive integer `m` and `M`, depending only on `X₀`, `B` and `ε`, such that at least
`(1 - ε) n` points `z` of `P` have `m z ∈ 𝒪_K` with all conjugates at most `M n^{1/d}`. -/
theorem rem_6_2 (X₀ B ε : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ M : ℝ, ∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
      (P : Finset ℂ) (s t W : ℂ → ℝ),
      Set.InjOn (fun z => (s z, t z)) (↑P : Set ℂ) →
      (∀ z ∈ P, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ W z ∧
        BoxPt K (q * B * W z * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (q * z)) →
      (∀ X : ℝ, X₀ ≤ X →
        (((P.filter (fun z => X ≤ W z ∧ W z < 2 * X)).image s).card : ℝ) ≤ Real.sqrt P.card / X ^ 2 ∧
        (((P.filter (fun z => X ≤ W z ∧ W z < 2 * X)).image t).card : ℝ) ≤ Real.sqrt P.card / X ^ 2) →
      (1 - ε) * P.card ≤ ({z | z ∈ P ∧
        BoxPt K (M * (P.card : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K)) (m * z)} : Set ℂ).ncard :=
  thm_6_1_of_projections_proof X₀ B ε hB hε

/-! ## Section 7 -/

/-- Theorem 7.1, size of the box, upper half of `|𝓑_K(N, M)| ≍_{K,M} N`: the box is finite and has
`O_{K,M}(N)` points (for every number field `K ⊂ ℂ`, in particular the nonreal conjugation-stable ones). -/
theorem thm_7_1_card_upper (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (M : ℝ) (hM : 1 ≤ M) :
    ∃ c : ℝ, ∀ N : ℝ, 2 ≤ N → (boxSet K N M).Finite ∧ ((boxSet K N M).ncard : ℝ) ≤ c * N :=
  thm_7_1_card_upper_proof K M hM

/-- Theorem 7.1, size of the box, lower half of `|𝓑_K(N, M)| ≍_{K,M} N`. -/
theorem thm_7_1_card_lower (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (M : ℝ) (hM : 1 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, 2 ≤ N → c * N ≤ ((boxSet K N M).ncard : ℝ) :=
  thm_7_1_card_lower_proof K M hM

/-- Example 7.5, first sentence: `K = ℚ(ζ₅)` is conjugation-stable, nonreal, of degree 4. -/
theorem ex_7_5_field : ConjStable K5 ∧ Nonreal K5 ∧ Module.finrank ℚ K5 = 4 :=
  ex_7_5_field_proof

/-- Example 7.5: for `K = ℚ(ζ₅)`, `ζ₅ = e^{2πi/5}`, multiplication by `ζ₅` maps the box
`𝓑_K(N, 1)` (algebraic integers of `K` with all conjugates of modulus at most `N^{1/4}`) to itself. -/
theorem ex_7_5_rotation (N : ℝ) (z : ℂ) (hz : BoxPt K5 (N ^ ((1 : ℝ) / 4)) z) :
    BoxPt K5 (N ^ ((1 : ℝ) / 4)) (zeta5 * z) :=
  ex_7_5_rotation_proof N z hz

/-- Example 7.5 (a): every affine `ℚ`-subspace `x₀ + U` of `K = ℚ(ζ₅)` of dimension `k` meets
`𝓑 = 𝓑_K(N, 1)` in `O(N^{k/4})` points, uniformly in the subspace. -/
theorem ex_7_5_a : ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ (U : Submodule ℚ K5) (x₀ : K5),
    (({z | z ∈ boxSet K5 N 1 ∧ ∃ h : z ∈ K5, (⟨z, h⟩ : K5) - x₀ ∈ U} : Set ℂ).ncard : ℝ) ≤
      c * N ^ ((Module.finrank ℚ U : ℝ) / 4) :=
  ex_7_5_a_proof

/-- Example 7.5 (b): every translate `t + Γ` of a subgroup `Γ ⊂ ℂ` of rank at most two meets
`𝓑 = 𝓑_{ℚ(ζ₅)}(N, 1)` in `O(√N)` points. -/
theorem ex_7_5_b : ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ (Γ : AddSubgroup ℂ), Module.rank ℤ Γ ≤ 2 → ∀ t : ℂ,
    (({z | z ∈ boxSet K5 N 1 ∧ z - t ∈ Γ} : Set ℂ).ncard : ℝ) ≤ c * Real.sqrt N :=
  ex_7_5_b_proof

/-- Example 7.5 (c): every line meets `𝓑 = 𝓑_{ℚ(ζ₅)}(N, 1)` in `O(√N)` points. -/
theorem ex_7_5_c : ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ a θ : ℂ, θ ≠ 0 →
    (({z | z ∈ boxSet K5 N 1 ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤ c * Real.sqrt N :=
  ex_7_5_c_proof

/-- Example 7.5, after (c): `𝓑 = 𝓑_{ℚ(ζ₅)}(N, 1)` is not a union of fewer than `c √N` translates
`t + Γ` of subgroups `Γ ⊂ ℂ` of rank at most two (in particular of planar lattices). -/
theorem ex_7_5_pieces : ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, 2 ≤ N →
    ∀ F : Finset (AddSubgroup ℂ × ℂ), (∀ p ∈ F, Module.rank ℤ p.1 ≤ 2) →
      (∀ z ∈ boxSet K5 N 1, ∃ p ∈ F, z - p.2 ∈ p.1) → c * Real.sqrt N ≤ F.card :=
  ex_7_5_pieces_of ex_7_5_b (@thm_7_1_card_lower K5 (Module.finite_of_finrank_pos (by rw [ex_7_5_field.2.2]; norm_num)) 1 le_rfl)

/-- Remark 7.6: for a nonreal conjugation-stable number field `K ⊂ ℂ` and `M ≥ 1`, every line contains
`O_{K,M}(√N)` points of `𝓑_K(N, M)`. -/
theorem rem_7_6 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (hnr : Nonreal K) (M : ℝ) (hM : 1 ≤ M) :
    ∃ c : ℝ, ∀ N : ℝ, 1 ≤ N → ∀ a θ : ℂ, θ ≠ 0 →
      (({z | z ∈ boxSet K N M ∧ z ∈ line a θ} : Set ℂ).ncard : ℝ) ≤ c * Real.sqrt N :=
  rem_7_6_proof K hconj hnr M hM

end PlanarDistinctDistances
