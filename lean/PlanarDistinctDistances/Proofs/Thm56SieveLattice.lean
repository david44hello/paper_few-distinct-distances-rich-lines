-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Proofs.Thm56Setup
public import PlanarDistinctDistances.Proofs.Thm56BlockSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Theorem 5.6 Step 2 — CRT Lattice Density, Block Sieve on `𝒪_K`, Cauchy–Schwarz, & Slab Cover

Proves the four lattice-sieve and geometric ingredients of Steps 2–3 of Theorem 5.6:
1. `crt_periodic_density_OK`: exact CRT periodicity and local density on `intBox 0 Q_prod`
   for avoiding 1 or 2 residue classes at finitely many split primes `p ∈ S` plus an optional
   extra congruence modulo a coprime ideal `I_extra`.
2. `block_sieve_intBox_OK`: combining `crt_periodic_density_OK` with `Thm56BlockSieve` gives
   `(1 ± ε) * vol * (N I_extra)⁻¹ * Ω_*` survivors in any large axis-aligned `intBox` of `𝒪_K`.
3. `cauchy_schwarz_survivors`: from first and second moment bounds on `f(x)` over `𝒜`,
   deduces `∑_{x ∈ U} f(x) ≥ |U| * Ω / 2`.
4. `archimedean_slab_subbox_cover`: covers any Archimedean slab `|σ(x) - z| < r B` inside a
   box `[-C_A B, C_A B]^d` by axis-aligned subboxes of side `≍ r B` and total volume `O(r B^d)`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors Classical
open NumberField IsDedekindDomain

namespace PlanarDistinctDistances

noncomputable section

/-- Local bad event at a split prime `p` for two (possibly equal) chosen side-residue pairs
`(side₁, r₁)` and `(side₂, r₂)`: `x ∈ 𝒪_K` hits at least one of the two forbidden residues. -/
def localBadAt (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (side₁ side₂ : Bool) (r₁ r₂ x : 𝓞 K) : Prop :=
  (x - r₁) ∈ (splitPrimeSide K hconj p side₁).asIdeal ∨
  (x - r₂) ∈ (splitPrimeSide K hconj p side₂).asIdeal

/-- Exact local excluded proportion `u_p ∈ {1/q, 2/q, 2/q - 1/q²}` of `localBadAt` at a split prime `p`. -/
def localBadProb (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (side₁ side₂ : Bool) (r₁ r₂ : 𝓞 K) : ℝ :=
  let q : ℝ := (Ideal.absNorm p.asIdeal : ℝ)
  if side₁ = side₂ then
    if (r₁ - r₂) ∈ (splitPrimeSide K hconj p side₁).asIdeal then q⁻¹ else 2 * q⁻¹
  else
    2 * q⁻¹ - q⁻¹ ^ 2

/-! ### Helper lemmas for `crt_periodic_density_OK` -/

private lemma natCard_quot_eq_absNorm {F : Type*} [Field F] [NumberField F]
    (I : Ideal (𝓞 F)) :
    Nat.card (𝓞 F ⧸ I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply]
  rfl

private lemma absNorm_pos_of_ne_bot {F : Type*} [Field F] [NumberField F]
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    0 < Ideal.absNorm I :=
  Nat.pos_of_ne_zero (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private lemma conjInt_algebraMap_OF (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (x : 𝓞 (realSubfield K)) :
    conjInt K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) x) =
      algebraMap (𝓞 (realSubfield K)) (𝓞 K) x := by
  apply Subtype.ext
  apply Subtype.ext
  change conj ((x : realSubfield K) : ℂ) = ((x : realSubfield K) : ℂ)
  exact Complex.conj_eq_iff_im.mpr x.1.2.2

private lemma exists_algebraMap_OF_of_im_eq_zero (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (y : 𝓞 K) (him : ((y : K) : ℂ).im = 0) :
    ∃ yF : 𝓞 (realSubfield K), algebraMap (𝓞 (realSubfield K)) (𝓞 K) yF = y := by
  have hyF : ((y : K) : ℂ) ∈ realSubfield K := ⟨(y : K).2, him⟩
  let yF_K : realSubfield K := ⟨((y : K) : ℂ), hyF⟩
  have hmap : algebraMap (realSubfield K) K yF_K = (y : K) := Subtype.ext rfl
  have hyF_int : IsIntegral ℤ yF_K :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := realSubfield K) (B := K)).mp (by rw [hmap]; exact y.2)
  exact ⟨⟨yF_K, hyF_int⟩, Subtype.ext hmap⟩

private lemma splitPrime₁_mem_primesOver (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K))) :
    (splitPrime₁ K hconj p).asIdeal ∈ Ideal.primesOver p.asIdeal (𝓞 K) := by
  have h0 := splitPrime₀_mem_primesOver K p
  refine ⟨(splitPrime₁ K hconj p).isPrime, ⟨?_⟩⟩
  ext x
  change x ∈ p.asIdeal ↔ conjInt K hconj (algebraMap (𝓞 (realSubfield K)) (𝓞 K) x) ∈
    (splitPrime₀ K p).asIdeal
  rw [conjInt_algebraMap_OF]
  have hover := h0.2.over
  rw [hover]
  rfl

private lemma splitPrime_primesOver_eq_pair (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K))) :
    Ideal.primesOver p.asIdeal (𝓞 K) =
      {(splitPrime₀ K p).asIdeal, (splitPrime₁ K hconj p).asIdeal} := by
  have h0 := splitPrime₀_mem_primesOver K p
  have h1 := splitPrime₁_mem_primesOver K hconj p
  ext Q
  constructor
  · intro hQ
    have hmem_or : ∀ x ∈ Q,
        x ∈ (splitPrime₀ K p).asIdeal ∨ x ∈ (splitPrime₁ K hconj p).asIdeal := by
      intro x hx
      let y : 𝓞 K := x * conjInt K hconj x
      have hy_im : ((y : K) : ℂ).im = 0 := by
        change (((x : K) : ℂ) * conj ((x : K) : ℂ)).im = 0
        simp [Complex.mul_im]
        ring
      rcases exists_algebraMap_OF_of_im_eq_zero K y hy_im with ⟨yF, hyF⟩
      have hyQ : y ∈ Q := Ideal.mul_mem_right _ Q hx
      have hyF_p : yF ∈ p.asIdeal := by
        rw [hQ.2.over]
        change algebraMap (𝓞 (realSubfield K)) (𝓞 K) yF ∈ Q
        rw [hyF]
        exact hyQ
      have hyP0 : y ∈ (splitPrime₀ K p).asIdeal := by
        rw [← hyF]
        have hover := h0.2.over
        rw [hover] at hyF_p
        exact hyF_p
      exact (splitPrime₀ K p).isPrime.mem_or_mem hyP0
    have hQ0 : Q ≠ ⊥ := by
      intro hbot
      apply p.ne_bot
      rw [hQ.2.over, hbot]
      ext a
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      constructor
      · intro ha
        have h := congrArg (fun t : 𝓞 K => ((t : K) : ℂ)) ha
        simpa using h
      · intro ha
        rw [ha, map_zero]
    have hQmax : Q.IsMaximal := hQ.1.isMaximal hQ0
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have hnot0 : ¬ Q ≤ (splitPrime₀ K p).asIdeal := fun hle =>
      hne.1 (hQmax.eq_of_le (splitPrime₀ K p).isPrime.ne_top hle)
    have hnot1 : ¬ Q ≤ (splitPrime₁ K hconj p).asIdeal := fun hle =>
      hne.2 (hQmax.eq_of_le (splitPrime₁ K hconj p).isPrime.ne_top hle)
    rw [SetLike.not_le_iff_exists] at hnot0 hnot1
    rcases hnot0 with ⟨a, haQ, ha0⟩
    rcases hnot1 with ⟨b, hbQ, hb1⟩
    have ha1 : a ∈ (splitPrime₁ K hconj p).asIdeal := (hmem_or a haQ).resolve_left ha0
    have hb0 : b ∈ (splitPrime₀ K p).asIdeal := (hmem_or b hbQ).resolve_right hb1
    rcases hmem_or (a + b) (Q.add_mem haQ hbQ) with hab0 | hab1
    · exact ha0 (by simpa using (splitPrime₀ K p).asIdeal.sub_mem hab0 hb0)
    · exact hb1 (by simpa using (splitPrime₁ K hconj p).asIdeal.sub_mem hab1 ha1)
  · rintro (rfl | rfl)
    · exact h0
    · exact h1

private lemma splitPrime₀_ne_splitPrime₁ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (hp : IsSplitPrime (realSubfield K) K p) :
    (splitPrime₀ K p).asIdeal ≠ (splitPrime₁ K hconj p).asIdeal := by
  intro heq
  unfold IsSplitPrime at hp
  rw [splitPrime_primesOver_eq_pair K hconj p, heq, Set.pair_eq_singleton] at hp
  simp at hp

private lemma ideal_sup_eq_top_of_isCoprime {R : Type*} [CommRing R] {I J : Ideal R}
    (h : IsCoprime I J) : I ⊔ J = ⊤ := by
  rcases h with ⟨a, b, hab⟩
  rw [eq_top_iff, ← Ideal.one_eq_top, ← hab, Submodule.add_eq_sup]
  exact sup_le (le_sup_of_le_left Ideal.mul_le_right) (le_sup_of_le_right Ideal.mul_le_right)

private lemma ideal_isCoprime_of_sup_eq_top {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I ⊔ J = ⊤) : IsCoprime I J := by
  refine ⟨1, 1, ?_⟩
  rw [one_mul, one_mul, Submodule.add_eq_sup, h, Ideal.one_eq_top]

private lemma ideal_isCoprime_of_le_right {R : Type*} [CommRing R] {I A B : Ideal R}
    (h : IsCoprime I A) (hAB : A ≤ B) : IsCoprime I B := by
  apply ideal_isCoprime_of_sup_eq_top
  rw [eq_top_iff, ← ideal_sup_eq_top_of_isCoprime h]
  exact sup_le le_sup_left (le_sup_of_le_right hAB)

private lemma ideal_isCoprime_max_ne {R : Type*} [CommRing R] {M₁ M₂ : Ideal R}
    (h₁ : M₁.IsMaximal) (h₂ : M₂.IsMaximal) (hne : M₁ ≠ M₂) : IsCoprime M₁ M₂ := by
  apply ideal_isCoprime_of_sup_eq_top
  by_contra htop
  have h1 : M₁ = M₁ ⊔ M₂ := h₁.eq_of_le htop le_sup_left
  have hle : M₂ ≤ M₁ := h1 ▸ le_sup_right
  exact hne (h₂.eq_of_le h₁.ne_top hle).symm

private lemma splitPrime_absNorm (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (hp : IsSplitPrime (realSubfield K) K p) :
    Ideal.absNorm (splitPrime₀ K p).asIdeal = Ideal.absNorm p.asIdeal ∧
    Ideal.absNorm (splitPrime₁ K hconj p).asIdeal = Ideal.absNorm p.asIdeal := by
  set P₀ := (splitPrime₀ K p).asIdeal
  set P₁ := (splitPrime₁ K hconj p).asIdeal
  have h0 := splitPrime₀_mem_primesOver K p
  have hne : P₀ ≠ P₁ := splitPrime₀_ne_splitPrime₁ K hconj p hp
  have hcop : IsCoprime P₀ P₁ :=
    ideal_isCoprime_max_ne
      ((splitPrime₀ K p).isPrime.isMaximal (splitPrime₀ K p).ne_bot)
      ((splitPrime₁ K hconj p).isPrime.isMaximal (splitPrime₁ K hconj p).ne_bot) hne
  have hsup : P₀ ⊔ P₁ = ⊤ := ideal_sup_eq_top_of_isCoprime hcop
  have h1mem : (1 : 𝓞 K) ∈ P₀ ⊔ P₁ := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp h1mem with ⟨a, ha0, b, hb1, hab⟩
  -- Bijection 𝓞 F ⧸ p ≃ 𝓞 K ⧸ P₀
  let ι : 𝓞 (realSubfield K) ⧸ p.asIdeal →+* 𝓞 K ⧸ P₀ :=
    Ideal.Quotient.lift p.asIdeal
      ((Ideal.Quotient.mk P₀).comp (algebraMap (𝓞 (realSubfield K)) (𝓞 K)))
      (fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        have hover := h0.2.over
        rw [hover] at hx
        exact hx)
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hq
    rcases Ideal.Quotient.mk_surjective q₁ with ⟨x₁, rfl⟩
    rcases Ideal.Quotient.mk_surjective q₂ with ⟨x₂, rfl⟩
    simp only [ι, Ideal.Quotient.lift_mk, RingHom.comp_apply] at hq
    rw [Ideal.Quotient.eq] at hq ⊢
    rw [h0.2.over]
    change algebraMap (𝓞 (realSubfield K)) (𝓞 K) (x₁ - x₂) ∈ P₀
    rwa [map_sub]
  have hι_surj : Function.Surjective ι := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    let w : 𝓞 K := b * x
    let s : 𝓞 K := w + conjInt K hconj w
    have hs_im : ((s : K) : ℂ).im = 0 := by
      change (((w : K) : ℂ) + conj ((w : K) : ℂ)).im = 0
      simp
    rcases exists_algebraMap_OF_of_im_eq_zero K s hs_im with ⟨yF, hyF⟩
    refine ⟨Ideal.Quotient.mk p.asIdeal yF, ?_⟩
    simp only [ι, Ideal.Quotient.lift_mk, RingHom.comp_apply, hyF]
    rw [Ideal.Quotient.eq]
    have hw1 : w ∈ P₁ := Ideal.mul_mem_right x P₁ hb1
    have hcw0 : conjInt K hconj w ∈ P₀ := hw1
    have hwx : w - x ∈ P₀ := by
      have hsub : w - x = -(a * x) := by
        have hba : b - 1 = -a := by rw [← hab]; ring
        calc w - x = (b - 1) * x := by ring
          _ = (-a) * x := by rw [hba]
          _ = -(a * x) := by ring
      rw [hsub]
      exact P₀.neg_mem (Ideal.mul_mem_right x P₀ ha0)
    have hdecomp : s - x = (w - x) + conjInt K hconj w := by
      change (w + conjInt K hconj w) - x = (w - x) + conjInt K hconj w
      ring
    rw [hdecomp]
    exact P₀.add_mem hwx hcw0
  have hcard0 : Ideal.absNorm P₀ = Ideal.absNorm p.asIdeal := by
    rw [← natCard_quot_eq_absNorm, ← natCard_quot_eq_absNorm]
    exact (Nat.card_congr (Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩)).symm
  -- Bijection 𝓞 K ⧸ P₀ ≃ 𝓞 K ⧸ P₁ via conjInt
  let τ : 𝓞 K ⧸ P₀ →+* 𝓞 K ⧸ P₁ :=
    Ideal.Quotient.lift P₀ ((Ideal.Quotient.mk P₁).comp (conjInt K hconj).toRingHom)
      (fun x hx => by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        change conjInt K hconj (conjInt K hconj x) ∈ P₀
        rw [conjInt_invol]
        exact hx)
  have hτ_inj : Function.Injective τ := by
    intro q₁ q₂ hq
    rcases Ideal.Quotient.mk_surjective q₁ with ⟨x₁, rfl⟩
    rcases Ideal.Quotient.mk_surjective q₂ with ⟨x₂, rfl⟩
    simp only [τ, Ideal.Quotient.lift_mk, RingHom.comp_apply] at hq
    rw [Ideal.Quotient.eq] at hq ⊢
    change conjInt K hconj (conjInt K hconj x₁ - conjInt K hconj x₂) ∈ P₀ at hq
    rwa [map_sub, conjInt_invol, conjInt_invol] at hq
  have hτ_surj : Function.Surjective τ := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
    refine ⟨Ideal.Quotient.mk P₀ (conjInt K hconj x), ?_⟩
    simp [τ, conjInt_invol]
  have hcard1 : Ideal.absNorm P₁ = Ideal.absNorm P₀ := by
    rw [← natCard_quot_eq_absNorm, ← natCard_quot_eq_absNorm]
    exact (Nat.card_congr (Equiv.ofBijective τ ⟨hτ_inj, hτ_surj⟩)).symm
  exact ⟨hcard0, hcard1.trans hcard0⟩

private lemma boxElemOK_zero (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    boxElemOK K 0 = 0 := by
  unfold boxElemOK
  exact map_zero _

private lemma boxElemOK_add (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (v w : Fin (Module.finrank ℚ K) → ℤ) :
    boxElemOK K (v + w) = boxElemOK K v + boxElemOK K w := by
  unfold boxElemOK
  exact map_add _ v w

private lemma boxElemOK_add_mul (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (q : ℕ) (v w : Fin (Module.finrank ℚ K) → ℤ) :
    boxElemOK K (fun i => v i + (q : ℤ) * w i) =
      boxElemOK K v + (q : 𝓞 K) * boxElemOK K w := by
  unfold boxElemOK
  have h1 : (fun i => v i + (q : ℤ) * w i) = v + (q : ℤ) • w := by
    ext i
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, map_add, map_zsmul, zsmul_eq_mul, Int.cast_natCast]

private lemma finite_quot_of_ne_bot (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Finite (𝓞 K ⧸ I) := by
  set N := Ideal.absNorm I
  have hNpos : 0 < N := absNorm_pos_of_ne_bot hI
  haveI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  let f : (Fin (Module.finrank ℚ K) → ZMod N) → 𝓞 K ⧸ I :=
    fun g => Ideal.Quotient.mk I (boxElemOK K (fun i => ((g i).val : ℤ)))
  refine Finite.of_surjective f ?_
  intro q
  rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
  let v := (basisOK K).equivFun x
  let g : Fin (Module.finrank ℚ K) → ZMod N := fun i => (v i : ZMod N)
  refine ⟨g, ?_⟩
  have hdiv : ∀ i, ∃ k : ℤ, ((g i).val : ℤ) = v i + (N : ℤ) * k := by
    intro i
    have h0 : ((((g i).val : ℤ) - v i : ℤ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      simp [g]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  choose k hk using hdiv
  have heq : (fun i => ((g i).val : ℤ)) = (fun i => v i + (N : ℤ) * k i) := funext hk
  change Ideal.Quotient.mk I (boxElemOK K (fun i => ((g i).val : ℤ))) = Ideal.Quotient.mk I x
  rw [heq, boxElemOK_add_mul]
  have hvx : boxElemOK K v = x := (basisOK K).equivFun.symm_apply_apply x
  rw [hvx, Ideal.Quotient.eq]
  have hNmem : (N : 𝓞 K) ∈ I := Ideal.absNorm_mem I
  have hsub : x + (N : 𝓞 K) * boxElemOK K k - x = (N : 𝓞 K) * boxElemOK K k := by ring
  rw [hsub]
  exact Ideal.mul_mem_right _ I hNmem

private lemma card_filter_addMonoidHom_mem {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq H]
    (Φ : G →+ H) (hΦ : Function.Surjective Φ) (A : Finset H) :
    ((Finset.univ.filter (fun g : G => Φ g ∈ A)).card : ℝ) * (Fintype.card H : ℝ) =
      (A.card : ℝ) * (Fintype.card G : ℝ) := by
  set K := (Finset.univ.filter (fun g : G => Φ g = 0)).card
  have hfiber : ∀ y : H, (Finset.univ.filter (fun g : G => Φ g = y)).card = K := by
    intro y
    rcases hΦ y with ⟨g₀, hg₀⟩
    refine Finset.card_bij (fun g _ => g - g₀) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_sub, hg, hg₀, sub_self]
    · intro g₁ _ g₂ _ heq
      exact sub_left_injective heq
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k + g₀, ?_, add_sub_cancel_right k g₀⟩
      simp [map_add, hk, hg₀]
  have hA : ∀ B : Finset H,
      (Finset.univ.filter (fun g : G => Φ g ∈ B)).card = B.card * K := by
    intro B
    have heq : Finset.univ.filter (fun g : G => Φ g ∈ B) =
        B.biUnion (fun y => Finset.univ.filter (fun g : G => Φ g = y)) := by
      ext g
      simp
    rw [heq, Finset.card_biUnion]
    · simp_rw [hfiber]
      rw [Finset.sum_const, smul_eq_mul]
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      exact hne (hg₁.symm.trans hg₂)
  have hG : Fintype.card G = Fintype.card H * K := by
    have := hA Finset.univ
    simpa [Finset.card_univ] using this
  have hnat : (Finset.univ.filter (fun g : G => Φ g ∈ A)).card * Fintype.card H =
      A.card * Fintype.card G := by
    rw [hA A, hG]
    ring
  exact_mod_cast hnat

private lemma crt_surjective_finset {R : Type*} [CommRing R]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (I₀ : Ideal R) (P : ι → Ideal R)
    (hcop0 : ∀ i ∈ s, IsCoprime I₀ (P i))
    (hcopP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j)) :
    Function.Surjective (fun x : R =>
      (Ideal.Quotient.mk I₀ x, fun i : s => Ideal.Quotient.mk (P i.1) x)) := by
  induction s using Finset.induction_on with
  | empty =>
    rintro ⟨q₀, f⟩
    rcases Ideal.Quotient.mk_surjective q₀ with ⟨x, rfl⟩
    refine ⟨x, Prod.ext rfl ?_⟩
    funext ⟨i, hi⟩
    exact absurd hi (Finset.notMem_empty i)
  | @insert a s ha ih =>
    have hcop0' : ∀ i ∈ s, IsCoprime I₀ (P i) :=
      fun i hi => hcop0 i (Finset.mem_insert_of_mem hi)
    have hcopP' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (P i) (P j) :=
      fun i hi j hj hne =>
        hcopP i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    rintro ⟨q₀, f⟩
    have hih := ih hcop0' hcopP'
    rcases hih (q₀, fun i : s => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩) with ⟨x₁, hx₁⟩
    rcases Ideal.Quotient.mk_surjective (f ⟨a, Finset.mem_insert_self a s⟩) with ⟨x_a, hxa⟩
    set J := I₀ * ∏ i ∈ s, P i
    have hcopJ : IsCoprime J (P a) := by
      have h1 : IsCoprime (P a) I₀ := (hcop0 a (Finset.mem_insert_self a s)).symm
      have h2 : IsCoprime (P a) (∏ i ∈ s, P i) :=
        IsCoprime.prod_right (fun i hi =>
          hcopP a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
            (fun heq => ha (heq ▸ hi)))
      exact (h1.mul_right h2).symm
    have hsup : J ⊔ P a = ⊤ := ideal_sup_eq_top_of_isCoprime hcopJ
    have h1mem : (1 : R) ∈ J ⊔ P a := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp h1mem with ⟨u, huJ, v, hvPa, huv⟩
    let x := v * x₁ + u * x_a
    have hx_sub_x1 : x - x₁ ∈ J := by
      have heq : x - x₁ = u * (x_a - x₁) := by
        have hv1 : v - 1 = -u := by rw [← huv]; ring
        calc x - x₁ = (v - 1) * x₁ + u * x_a := by ring
          _ = (-u) * x₁ + u * x_a := by rw [hv1]
          _ = u * (x_a - x₁) := by ring
      rw [heq]
      exact Ideal.mul_mem_right _ J huJ
    have hx_sub_xa : x - x_a ∈ P a := by
      have heq : x - x_a = v * (x₁ - x_a) := by
        have hu1 : u - 1 = -v := by rw [← huv]; ring
        calc x - x_a = v * x₁ + (u - 1) * x_a := by ring
          _ = v * x₁ + (-v) * x_a := by rw [hu1]
          _ = v * (x₁ - x_a) := by ring
      rw [heq]
      exact Ideal.mul_mem_right _ (P a) hvPa
    refine ⟨x, Prod.ext ?_ ?_⟩
    · have hle : J ≤ I₀ := Ideal.mul_le_left
      have hmk : Ideal.Quotient.mk I₀ x = Ideal.Quotient.mk I₀ x₁ :=
        Ideal.Quotient.eq.mpr (hle hx_sub_x1)
      exact hmk.trans (congrArg Prod.fst hx₁)
    · funext ⟨i, hi⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact (Ideal.Quotient.eq.mpr hx_sub_xa).trans hxa
      · have hle : J ≤ P i := le_trans Ideal.mul_le_right (Ideal.prod_le_inf.trans (Finset.inf_le his))
        have hmk : Ideal.Quotient.mk (P i) x = Ideal.Quotient.mk (P i) x₁ :=
          Ideal.Quotient.eq.mpr (hle hx_sub_x1)
        exact hmk.trans (congrFun (congrArg Prod.snd hx₁) ⟨i, his⟩)

private lemma card_of_iff_fst {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset (α × β)) (u₁ u₂ : α)
    (hS : ∀ y : α × β, y ∈ S ↔ y.1 = u₁ ∨ y.1 = u₂) :
    S.card = (if u₁ = u₂ then 1 else 2) * Fintype.card β := by
  have h : S = ({u₁, u₂} : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩
    simp [hS]
  rw [h, Finset.card_product, Finset.card_univ]
  by_cases h12 : u₁ = u₂
  · simp [h12]
  · rw [if_neg h12, Finset.card_pair h12]

private lemma card_of_iff_snd {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset (α × β)) (u₁ u₂ : β)
    (hS : ∀ y : α × β, y ∈ S ↔ y.2 = u₁ ∨ y.2 = u₂) :
    S.card = Fintype.card α * (if u₁ = u₂ then 1 else 2) := by
  have h : S = (Finset.univ : Finset α) ×ˢ ({u₁, u₂} : Finset β) := by
    ext ⟨a, b⟩
    simp [hS]
  rw [h, Finset.card_product, Finset.card_univ]
  by_cases h12 : u₁ = u₂
  · simp [h12]
  · rw [if_neg h12, Finset.card_pair h12]

private lemma card_of_iff_cross {α β : Type*} [Fintype α] [Fintype β]
    (S : Finset (α × β)) (u₁ : α) (u₂ : β)
    (hS : ∀ y : α × β, y ∈ S ↔ y.1 = u₁ ∨ y.2 = u₂)
    (hα : 1 ≤ Fintype.card α) (hβ : 1 ≤ Fintype.card β) :
    (S.card : ℝ) = (Fintype.card α : ℝ) + (Fintype.card β : ℝ) - 1 := by
  have hcompl : Finset.univ \ S = (Finset.univ.erase u₁) ×ˢ (Finset.univ.erase u₂) := by
    ext ⟨a, b⟩
    simp [hS, not_or]
  have hsum : S.card + (Finset.univ \ S).card = Fintype.card α * Fintype.card β := by
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, hunion,
      Finset.card_univ, Fintype.card_prod]
  have hc2 : (Finset.univ \ S).card = (Fintype.card α - 1) * (Fintype.card β - 1) := by
    rw [hcompl, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ]
  rw [hc2] at hsum
  have h1 : (S.card : ℝ) + ((Fintype.card α - 1 : ℕ) : ℝ) * ((Fintype.card β - 1 : ℕ) : ℝ) =
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by exact_mod_cast hsum
  rw [Nat.cast_sub hα, Nat.cast_sub hβ, Nat.cast_one] at h1
  nlinarith

/-- CRT periodicity and exact density on `[0, Q_prod)^d` in `basisOK K` coordinates for
a finite set `S` of split primes and a coprime extra ideal `I_extra`. -/
theorem crt_periodic_density_OK
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K) (hnr : Nonreal K)
    (S : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hS : ∀ p ∈ S, IsSplitPrime (realSubfield K) K p)
    (side₁ side₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
    (r₁ r₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → 𝓞 K)
    (I_extra : Ideal (𝓞 K)) (hI0 : I_extra ≠ ⊥)
    (hIcop : ∀ p ∈ S, IsCoprime I_extra (p.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K))))
    (x₀ : 𝓞 K) :
    let d := Module.finrank ℚ K
    let Q_prod : ℕ := Ideal.absNorm I_extra * ∏ p ∈ S, Ideal.absNorm p.asIdeal
    let Pred : (Fin d → ℤ) → Prop := fun v =>
      (boxElemOK K v - x₀) ∈ I_extra ∧
      ∀ p ∈ S, localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v)
    let δ : ℝ := (Ideal.absNorm I_extra : ℝ)⁻¹ *
      ∏ p ∈ S, localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)
    0 < Q_prod ∧
    (∀ v w : Fin d → ℤ, Pred (fun i => v i + (Q_prod : ℤ) * w i) ↔ Pred v) ∧
    (((intBox (fun _ => (0 : ℤ)) (fun _ => Q_prod)).filter Pred).card : ℝ) =
      δ * (Q_prod : ℝ) ^ d := by
  intro d Q_prod Pred δ
  have hNIpos : 0 < Ideal.absNorm I_extra := absNorm_pos_of_ne_bot hI0
  have hNppos : ∀ p ∈ S, 0 < Ideal.absNorm p.asIdeal :=
    fun p _ => absNorm_pos_of_ne_bot p.ne_bot
  have hQpos : 0 < Q_prod := Nat.mul_pos hNIpos (Finset.prod_pos hNppos)
  -- Membership of Q_prod in I_extra and in both primes over every p ∈ S
  have hQ_mem_I : (Q_prod : 𝓞 K) ∈ I_extra := by
    have h1 : (Ideal.absNorm I_extra : 𝓞 K) ∈ I_extra := Ideal.absNorm_mem I_extra
    change ((Ideal.absNorm I_extra * ∏ p ∈ S, Ideal.absNorm p.asIdeal : ℕ) : 𝓞 K) ∈ I_extra
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ I_extra h1
  have hQ_mem_side : ∀ p ∈ S, ∀ b : Bool,
      (Q_prod : 𝓞 K) ∈ (splitPrimeSide K hconj p b).asIdeal := by
    intro p hp b
    have hdvd : Ideal.absNorm p.asIdeal ∣ Q_prod :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
    rcases hdvd with ⟨m, hm⟩
    have hmem_p : (Ideal.absNorm p.asIdeal : 𝓞 (realSubfield K)) ∈ p.asIdeal :=
      Ideal.absNorm_mem p.asIdeal
    have hover : (splitPrimeSide K hconj p b).asIdeal ∈ Ideal.primesOver p.asIdeal (𝓞 K) := by
      cases b
      · exact splitPrime₀_mem_primesOver K p
      · exact splitPrime₁_mem_primesOver K hconj p
    have hmem_P : (Ideal.absNorm p.asIdeal : 𝓞 K) ∈ (splitPrimeSide K hconj p b).asIdeal := by
      have h1 : algebraMap (𝓞 (realSubfield K)) (𝓞 K) (Ideal.absNorm p.asIdeal : 𝓞 (realSubfield K)) ∈
          (splitPrimeSide K hconj p b).asIdeal := by
        change (Ideal.absNorm p.asIdeal : 𝓞 (realSubfield K)) ∈
          Ideal.under (𝓞 (realSubfield K)) (splitPrimeSide K hconj p b).asIdeal
        rw [← hover.2.over]
        exact hmem_p
      simpa [map_natCast] using h1
    rw [hm, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hmem_P
  -- Periodicity
  have hper : ∀ v w : Fin d → ℤ, Pred (fun i => v i + (Q_prod : ℤ) * w i) ↔ Pred v := by
    intro v w
    have hlin : boxElemOK K (fun i : Fin d => v i + (Q_prod : ℤ) * w i) =
        boxElemOK K v + (Q_prod : 𝓞 K) * boxElemOK K w := boxElemOK_add_mul K Q_prod v w
    have hmem_shift : ∀ (I : Ideal (𝓞 K)) (a r : 𝓞 K), (Q_prod : 𝓞 K) ∈ I →
        ((a + (Q_prod : 𝓞 K) * boxElemOK K w) - r ∈ I ↔ a - r ∈ I) := by
      intro I a r hQI
      have heq : a + (Q_prod : 𝓞 K) * boxElemOK K w - r =
          (a - r) + (Q_prod : 𝓞 K) * boxElemOK K w := by ring
      rw [heq]
      constructor
      · intro h
        have hmul : (Q_prod : 𝓞 K) * boxElemOK K w ∈ I := Ideal.mul_mem_right _ I hQI
        simpa using I.sub_mem h hmul
      · intro h
        exact I.add_mem h (Ideal.mul_mem_right _ I hQI)
    dsimp only [Pred]
    rw [hlin]
    refine and_congr (hmem_shift I_extra (boxElemOK K v) x₀ hQ_mem_I) ?_
    refine forall₂_congr fun p hp => ?_
    unfold localBadAt
    exact or_congr
      (hmem_shift _ (boxElemOK K v) (r₁ p) (hQ_mem_side p hp (side₁ p)))
      (hmem_shift _ (boxElemOK K v) (r₂ p) (hQ_mem_side p hp (side₂ p)))
  refine ⟨hQpos, hper, ?_⟩
  -- Exact density via CRT on Fin d → ZMod Q_prod
  haveI : NeZero Q_prod := ⟨Nat.ne_of_gt hQpos⟩
  -- Index set of all prime factors: S ×ˢ {false, true}
  let idxS : Finset (HeightOneSpectrum (𝓞 (realSubfield K)) × Bool) :=
    S ×ˢ (Finset.univ : Finset Bool)
  let P_of : HeightOneSpectrum (𝓞 (realSubfield K)) × Bool → Ideal (𝓞 K) :=
    fun pb => (splitPrimeSide K hconj pb.1 pb.2).asIdeal
  have hP_over : ∀ pb, P_of pb ∈ Ideal.primesOver pb.1.asIdeal (𝓞 K) := by
    rintro ⟨p, b⟩
    cases b
    · exact splitPrime₀_mem_primesOver K p
    · exact splitPrime₁_mem_primesOver K hconj p
  have hcop0 : ∀ pb ∈ idxS, IsCoprime I_extra (P_of pb) := by
    intro pb hpb
    have hp : pb.1 ∈ S := (Finset.mem_product.mp hpb).1
    have hover := hP_over pb
    have hle : pb.1.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K)) ≤ P_of pb := by
      rw [hover.2.over]
      exact Ideal.map_comap_le
    exact ideal_isCoprime_of_le_right (hIcop pb.1 hp) hle
  have hcopP : ∀ pb₁ ∈ idxS, ∀ pb₂ ∈ idxS, pb₁ ≠ pb₂ → IsCoprime (P_of pb₁) (P_of pb₂) := by
    intro pb₁ hpb₁ pb₂ hpb₂ hne
    have hmax₁ : (P_of pb₁).IsMaximal :=
      (splitPrimeSide K hconj pb₁.1 pb₁.2).isPrime.isMaximal
        (splitPrimeSide K hconj pb₁.1 pb₁.2).ne_bot
    have hmax₂ : (P_of pb₂).IsMaximal :=
      (splitPrimeSide K hconj pb₂.1 pb₂.2).isPrime.isMaximal
        (splitPrimeSide K hconj pb₂.1 pb₂.2).ne_bot
    apply ideal_isCoprime_max_ne hmax₁ hmax₂
    intro heq
    by_cases hp12 : pb₁.1 = pb₂.1
    · have hbne : pb₁.2 ≠ pb₂.2 := fun hb => hne (Prod.ext hp12 hb)
      have hpS : pb₁.1 ∈ S := (Finset.mem_product.mp hpb₁).1
      have hsp := splitPrime₀_ne_splitPrime₁ K hconj pb₁.1 (hS pb₁.1 hpS)
      rcases pb₁ with ⟨p₁, b₁⟩
      rcases pb₂ with ⟨p₂, b₂⟩
      dsimp only at hp12 hbne heq
      subst hp12
      cases b₁ <;> cases b₂
      · exact hbne rfl
      · exact hsp heq
      · exact hsp heq.symm
      · exact hbne rfl
    · have hov₁ := hP_over pb₁
      have hov₂ := hP_over pb₂
      have hpeq : pb₁.1.asIdeal = pb₂.1.asIdeal := by
        rw [hov₁.2.over, hov₂.2.over, heq]
      exact hp12 (HeightOneSpectrum.ext hpeq)
  -- Target additive group H = (𝓞 K ⧸ I_extra) × (∀ pb : idxS, 𝓞 K ⧸ P_of pb.1)
  haveI : Finite (𝓞 K ⧸ I_extra) := finite_quot_of_ne_bot K I_extra hI0
  haveI : ∀ pb : HeightOneSpectrum (𝓞 (realSubfield K)) × Bool, Finite (𝓞 K ⧸ P_of pb) :=
    fun pb => finite_quot_of_ne_bot K (P_of pb) (splitPrimeSide K hconj pb.1 pb.2).ne_bot
  letI : Fintype (𝓞 K ⧸ I_extra) := Fintype.ofFinite _
  letI : ∀ pb : HeightOneSpectrum (𝓞 (realSubfield K)) × Bool, Fintype (𝓞 K ⧸ P_of pb) :=
    fun _ => Fintype.ofFinite _
  let H := (𝓞 K ⧸ I_extra) × (∀ pb : idxS, 𝓞 K ⧸ P_of pb.1)
  let φ : 𝓞 K →+ H :=
    { toFun := fun x => (Ideal.Quotient.mk I_extra x, fun pb => Ideal.Quotient.mk (P_of pb.1) x)
      map_zero' := Prod.ext (map_zero _) (funext fun _ => map_zero _)
      map_add' := fun x y => Prod.ext (map_add _ x y) (funext fun _ => map_add _ x y) }
  have hφ_surj : Function.Surjective φ := crt_surjective_finset idxS I_extra P_of hcop0 hcopP
  have hφ_Q : ∀ x : 𝓞 K, φ ((Q_prod : 𝓞 K) * x) = 0 := by
    intro x
    apply Prod.ext
    · simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_zero,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right x I_extra hQ_mem_I
    · funext pb
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_zero, Pi.zero_apply,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right x (P_of pb.1) (hQ_mem_side pb.1.1 (Finset.mem_product.mp pb.2).1 pb.1.2)
  -- Descend φ ∘ boxElemOK to G = Fin d → ZMod Q_prod
  let G := Fin d → ZMod Q_prod
  have hφ_mod : ∀ v₁ v₂ : Fin d → ℤ,
      (∀ i, ((v₁ i : ZMod Q_prod) = (v₂ i : ZMod Q_prod))) →
      φ (boxElemOK K v₁) = φ (boxElemOK K v₂) := by
    intro v₁ v₂ hv
    have hdiv : ∀ i, ∃ k : ℤ, v₁ i = v₂ i + (Q_prod : ℤ) * k := by
      intro i
      have h0 : (((v₁ i - v₂ i : ℤ) : ZMod Q_prod)) = 0 := by
        push_cast; rw [hv i, sub_self]
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    choose k hk using hdiv
    have heq : v₁ = fun i => v₂ i + (Q_prod : ℤ) * k i := funext hk
    rw [heq, boxElemOK_add_mul, map_add, hφ_Q, add_zero]
  let Φ : G →+ H :=
    { toFun := fun g => φ (boxElemOK K (fun i => ((g i).val : ℤ)))
      map_zero' := by
        have h0 : (fun i : Fin d => (((0 : G) i).val : ℤ)) = 0 := by
          funext i
          change (((0 : ZMod Q_prod).val : ℤ)) = 0
          simp
        rw [h0, boxElemOK_zero, map_zero]
      map_add' := fun g₁ g₂ => by
        rw [← map_add, ← boxElemOK_add]
        apply hφ_mod
        intro i
        change ((((g₁ i + g₂ i : ZMod Q_prod).val : ℤ)) : ZMod Q_prod) =
          ((((g₁ i).val : ℤ) + ((g₂ i).val : ℤ) : ℤ) : ZMod Q_prod)
        simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] }
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    rcases hφ_surj y with ⟨x, rfl⟩
    let v := (basisOK K).equivFun x
    let g : G := fun i => (v i : ZMod Q_prod)
    refine ⟨g, ?_⟩
    have hmod : φ (boxElemOK K (fun i => ((g i).val : ℤ))) = φ (boxElemOK K v) := by
      apply hφ_mod
      intro i
      simp [g, ZMod.natCast_zmod_val]
    rw [show Φ g = φ (boxElemOK K (fun i => ((g i).val : ℤ))) from rfl, hmod]
    have hvx : boxElemOK K v = x := (basisOK K).equivFun.symm_apply_apply x
    rw [hvx]
  -- Define target subset A ⊆ H matching Pred
  let goodFiber : ∀ p : S, Finset ((𝓞 K ⧸ P_of (p.1, false)) × (𝓞 K ⧸ P_of (p.1, true))) :=
    fun p => Finset.univ.filter (fun y =>
      (match side₁ p.1 with
       | false => y.1 = Ideal.Quotient.mk (P_of (p.1, false)) (r₁ p.1)
       | true => y.2 = Ideal.Quotient.mk (P_of (p.1, true)) (r₁ p.1)) ∨
      (match side₂ p.1 with
       | false => y.1 = Ideal.Quotient.mk (P_of (p.1, false)) (r₂ p.1)
       | true => y.2 = Ideal.Quotient.mk (P_of (p.1, true)) (r₂ p.1)))
  let A : Finset H := Finset.univ.filter (fun y : H =>
    y.1 = Ideal.Quotient.mk I_extra x₀ ∧
    ∀ p : S,
      (y.2 ⟨(p.1, false), Finset.mem_product.mpr ⟨p.2, Finset.mem_univ _⟩⟩,
       y.2 ⟨(p.1, true), Finset.mem_product.mpr ⟨p.2, Finset.mem_univ _⟩⟩) ∈ goodFiber p)
  -- Equivalence between intBox 0 Q_prod filtered by Pred and G filtered by Φ g ∈ A
  have hbox_card :
      ((intBox (fun _ => (0 : ℤ)) (fun _ => Q_prod)).filter Pred).card =
        (Finset.univ.filter (fun g : G => Φ g ∈ A)).card := by
    refine Finset.card_bij (fun v _ => (fun i => (v i : ZMod Q_prod) : G)) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨hvbox, hvPred⟩
      have hval : (fun i => (((v i : ZMod Q_prod)).val : ℤ)) = v := by
        ext i
        have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hvbox i)
        have h0 : 0 ≤ v i := hi.1
        have hlt : v i < (Q_prod : ℤ) := by simpa using hi.2
        have hnat : ((v i).toNat : ℤ) = v i := Int.toNat_of_nonneg h0
        have hnat_lt : (v i).toNat < Q_prod := by omega
        rw [← hnat, Int.cast_natCast, ZMod.val_natCast_of_lt hnat_lt]
      have hΦv : Φ (fun i => (v i : ZMod Q_prod)) = φ (boxElemOK K v) := by
        change φ (boxElemOK K (fun i => (((v i : ZMod Q_prod)).val : ℤ))) = φ (boxElemOK K v)
        rw [hval]
      rw [hΦv]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      refine ⟨Ideal.Quotient.eq.mpr hvPred.1, fun p => ?_⟩
      simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hbp := hvPred.2 p.1 p.2
      unfold localBadAt at hbp
      rcases hbp with h1 | h2
      · left
        cases hs1 : side₁ p.1 <;> rw [hs1] at h1
        · exact Ideal.Quotient.eq.mpr h1
        · exact Ideal.Quotient.eq.mpr h1
      · right
        cases hs2 : side₂ p.1 <;> rw [hs2] at h2
        · exact Ideal.Quotient.eq.mpr h2
        · exact Ideal.Quotient.eq.mpr h2
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv₁box := (Finset.mem_filter.mp hv₁).1
      have hv₂box := (Finset.mem_filter.mp hv₂).1
      ext i
      have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₁box i)
      have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv₂box i)
      have h1_0 : 0 ≤ v₁ i := h1.1
      have h2_0 : 0 ≤ v₂ i := h2.1
      have h1_lt : v₁ i < (Q_prod : ℤ) := by simpa using h1.2
      have h2_lt : v₂ i < (Q_prod : ℤ) := by simpa using h2.2
      have h1n : ((v₁ i).toNat : ℤ) = v₁ i := Int.toNat_of_nonneg h1_0
      have h2n : ((v₂ i).toNat : ℤ) = v₂ i := Int.toNat_of_nonneg h2_0
      have h1lt : (v₁ i).toNat < Q_prod := by omega
      have h2lt : (v₂ i).toNat < Q_prod := by omega
      have hzi : (v₁ i : ZMod Q_prod) = (v₂ i : ZMod Q_prod) := congrFun heq i
      have hvaleq := congrArg ZMod.val hzi
      rw [← h1n, ← h2n, Int.cast_natCast, Int.cast_natCast,
        ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hvaleq
      rw [← h1n, ← h2n, hvaleq]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i => ((g i).val : ℤ), ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Ico.mpr ?_, ?_⟩
        · constructor
          · exact Nat.cast_nonneg _
          · simp only [zero_add]
            exact_mod_cast ZMod.val_lt (g i)
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          dsimp only [Φ, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hg
          refine ⟨Ideal.Quotient.eq.mp hg.1, fun p hp => ?_⟩
          have hgp := hg.2 ⟨p, hp⟩
          simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hgp
          unfold localBadAt
          rcases hgp with h1 | h2
          · left
            cases hs1 : side₁ p <;> rw [hs1] at h1
            · dsimp only at h1; exact Ideal.Quotient.eq.mp h1
            · dsimp only at h1; exact Ideal.Quotient.eq.mp h1
          · right
            cases hs2 : side₂ p <;> rw [hs2] at h2
            · dsimp only at h2; exact Ideal.Quotient.eq.mp h2
            · dsimp only at h2; exact Ideal.Quotient.eq.mp h2
      · ext i
        simp [ZMod.natCast_zmod_val]
  -- Compute Fintype.card G, Fintype.card H, and A.card
  have hcardG : Fintype.card G = Q_prod ^ d := by
    simp [G, Fintype.card_fun, ZMod.card]
  have hcardI : Fintype.card (𝓞 K ⧸ I_extra) = Ideal.absNorm I_extra := by
    rw [← Nat.card_eq_fintype_card, natCard_quot_eq_absNorm]
  have hcardP : ∀ p ∈ S, ∀ b : Bool,
      Fintype.card (𝓞 K ⧸ P_of (p, b)) = Ideal.absNorm p.asIdeal := by
    intro p hp b
    rw [← Nat.card_eq_fintype_card, natCard_quot_eq_absNorm]
    have hsp := splitPrime_absNorm K hconj p (hS p hp)
    cases b
    · exact hsp.1
    · exact hsp.2
  -- Equiv H ≃ (𝓞 K ⧸ I_extra) × (∀ p : S, (𝓞 K ⧸ P₀(p)) × (𝓞 K ⧸ P₁(p)))
  let eH : H ≃ (𝓞 K ⧸ I_extra) ×
      (∀ p : S, (𝓞 K ⧸ P_of (p.1, false)) × (𝓞 K ⧸ P_of (p.1, true))) :=
    { toFun := fun y => (y.1, fun p =>
        (y.2 ⟨(p.1, false), Finset.mem_product.mpr ⟨p.2, Finset.mem_univ _⟩⟩,
         y.2 ⟨(p.1, true), Finset.mem_product.mpr ⟨p.2, Finset.mem_univ _⟩⟩))
      invFun := fun z => (z.1, fun ⟨⟨p, b⟩, hpb⟩ =>
        match b with
        | false => (z.2 ⟨p, (Finset.mem_product.mp hpb).1⟩).1
        | true => (z.2 ⟨p, (Finset.mem_product.mp hpb).1⟩).2)
      left_inv := fun y => by
        refine Prod.ext rfl ?_
        funext ⟨⟨p, b⟩, hpb⟩
        cases b <;> rfl
      right_inv := fun z => by
        refine Prod.ext rfl ?_
        funext ⟨p, hp⟩
        exact Prod.ext rfl rfl }
  have hcardH : Fintype.card H =
      Ideal.absNorm I_extra * ∏ p ∈ S, (Ideal.absNorm p.asIdeal * Ideal.absNorm p.asIdeal) := by
    rw [Fintype.card_congr eH, Fintype.card_prod, hcardI, Fintype.card_pi]
    congr 1
    rw [← Finset.prod_coe_sort S (fun p => Ideal.absNorm p.asIdeal * Ideal.absNorm p.asIdeal)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Fintype.card_prod, hcardP p.1 p.2 false, hcardP p.1 p.2 true]
  have hcardA : A.card = ∏ p : S, (goodFiber p).card := by
    let target : Finset ((𝓞 K ⧸ I_extra) ×
        (∀ p : S, (𝓞 K ⧸ P_of (p.1, false)) × (𝓞 K ⧸ P_of (p.1, true)))) :=
      ({Ideal.Quotient.mk I_extra x₀} : Finset (𝓞 K ⧸ I_extra)) ×ˢ Fintype.piFinset goodFiber
    have hbij : A.card = target.card := by
      refine Finset.card_bij (fun y _ => eH y) ?_ ?_ ?_
      · intro y hy
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [target, Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset, eH,
          Equiv.coe_fn_mk]
        exact hy
      · intro y₁ _ y₂ _ h
        exact eH.injective h
      · intro z hz
        simp only [target, Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset] at hz
        refine ⟨eH.symm z, ?_, eH.apply_symm_apply z⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (eH (eH.symm z)).1 = Ideal.Quotient.mk I_extra x₀ := by
          rw [eH.apply_symm_apply]; exact hz.1
        have h2 : ∀ p : S, (eH (eH.symm z)).2 p ∈ goodFiber p := by
          intro p; rw [eH.apply_symm_apply]; exact hz.2 p
        exact ⟨h1, h2⟩
    rw [hbij, Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset]
  -- Compute (goodFiber p).card / q^2 = localBadProb
  have hfiber_prob : ∀ p : S,
      ((goodFiber p).card : ℝ) / ((Ideal.absNorm p.1.asIdeal * Ideal.absNorm p.1.asIdeal : ℕ) : ℝ) =
        localBadProb K hconj p.1 (side₁ p.1) (side₂ p.1) (r₁ p.1) (r₂ p.1) := by
    intro p
    unfold localBadProb
    dsimp only
    set q : ℕ := Ideal.absNorm p.1.asIdeal
    have hqpos : 0 < q := hNppos p.1 p.2
    have hqrpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqrpos
    have hcard0 : Fintype.card (𝓞 K ⧸ P_of (p.1, false)) = q := hcardP p.1 p.2 false
    have hcard1 : Fintype.card (𝓞 K ⧸ P_of (p.1, true)) = q := hcardP p.1 p.2 true
    have hdiff_id : (2 * (q : ℝ) - 1) / ((q * q : ℕ) : ℝ) =
        2 * (q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2 := by
      rw [Nat.cast_mul, div_eq_iff (mul_ne_zero hqne hqne), sub_mul, sq]
      have h1 : 2 * (q : ℝ)⁻¹ * ((q : ℝ) * (q : ℝ)) = 2 * (q : ℝ) := by
        rw [mul_assoc, ← mul_assoc (q : ℝ)⁻¹, inv_mul_cancel₀ hqne, one_mul]
      have h2 : (q : ℝ)⁻¹ * (q : ℝ)⁻¹ * ((q : ℝ) * (q : ℝ)) = 1 := by
        calc (q : ℝ)⁻¹ * (q : ℝ)⁻¹ * ((q : ℝ) * (q : ℝ))
            = ((q : ℝ)⁻¹ * (q : ℝ)) * ((q : ℝ)⁻¹ * (q : ℝ)) := by ring
          _ = 1 * 1 := by rw [inv_mul_cancel₀ hqne]
          _ = 1 := one_mul 1
      rw [h1, h2]
    cases hs1 : side₁ p.1 <;> cases hs2 : side₂ p.1
    · -- false, false
      rw [if_pos rfl]
      set u₁ := Ideal.Quotient.mk (P_of (p.1, false)) (r₁ p.1)
      set u₂ := Ideal.Quotient.mk (P_of (p.1, false)) (r₂ p.1)
      have hcard := card_of_iff_fst (goodFiber p) u₁ u₂ fun y => by
        simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and, hs1, hs2]
        rfl
      rw [hcard, hcard1]
      by_cases hmem : r₁ p.1 - r₂ p.1 ∈ (splitPrimeSide K hconj p.1 false).asIdeal
      · have hu : u₁ = u₂ := Ideal.Quotient.eq.mpr hmem
        rw [if_pos hmem, if_pos hu, one_mul,
          Nat.cast_mul, inv_eq_one_div, div_eq_div_iff (mul_ne_zero hqne hqne) hqne]
        ring
      · have hu : u₁ ≠ u₂ := fun h => hmem (Ideal.Quotient.eq.mp h)
        rw [if_neg hmem, if_neg hu]
        push_cast
        rw [inv_eq_one_div, mul_one_div, div_eq_div_iff (mul_ne_zero hqne hqne) hqne]
        ring
    · -- false, true
      rw [if_neg (by decide)]
      set u₁ := Ideal.Quotient.mk (P_of (p.1, false)) (r₁ p.1)
      set u₂ := Ideal.Quotient.mk (P_of (p.1, true)) (r₂ p.1)
      have hgf_real := card_of_iff_cross (goodFiber p) u₁ u₂
        (fun y => by
          simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and, hs1, hs2]
          rfl)
        (by omega) (by omega)
      rw [hcard0, hcard1] at hgf_real
      rw [hgf_real, show (q : ℝ) + (q : ℝ) - 1 = 2 * (q : ℝ) - 1 by ring]
      exact hdiff_id
    · -- true, false
      rw [if_neg (by decide)]
      set u₁ := Ideal.Quotient.mk (P_of (p.1, true)) (r₁ p.1)
      set u₂ := Ideal.Quotient.mk (P_of (p.1, false)) (r₂ p.1)
      have hgf_real := card_of_iff_cross (goodFiber p) u₂ u₁
        (fun y => by
          simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and, hs1, hs2]
          exact or_comm)
        (by omega) (by omega)
      rw [hcard0, hcard1] at hgf_real
      rw [hgf_real, show (q : ℝ) + (q : ℝ) - 1 = 2 * (q : ℝ) - 1 by ring]
      exact hdiff_id
    · -- true, true
      rw [if_pos rfl]
      set u₁ := Ideal.Quotient.mk (P_of (p.1, true)) (r₁ p.1)
      set u₂ := Ideal.Quotient.mk (P_of (p.1, true)) (r₂ p.1)
      have hcard := card_of_iff_snd (goodFiber p) u₁ u₂ fun y => by
        simp only [goodFiber, Finset.mem_filter, Finset.mem_univ, true_and, hs1, hs2]
        rfl
      rw [hcard, hcard0]
      by_cases hmem : r₁ p.1 - r₂ p.1 ∈ (splitPrimeSide K hconj p.1 true).asIdeal
      · have hu : u₁ = u₂ := Ideal.Quotient.eq.mpr hmem
        rw [if_pos hmem, if_pos hu, mul_one,
          Nat.cast_mul, inv_eq_one_div, div_eq_div_iff (mul_ne_zero hqne hqne) hqne]
        ring
      · have hu : u₁ ≠ u₂ := fun h => hmem (Ideal.Quotient.eq.mp h)
        rw [if_neg hmem, if_neg hu]
        push_cast
        rw [inv_eq_one_div, mul_one_div, div_eq_div_iff (mul_ne_zero hqne hqne) hqne]
        ring
  -- Combine via card_filter_addMonoidHom_mem
  have hHpos : (0 : ℝ) < (Fintype.card H : ℝ) := by
    rw [hcardH]
    exact_mod_cast Nat.mul_pos hNIpos (Finset.prod_pos fun p hp => Nat.mul_pos (hNppos p hp) (hNppos p hp))
  have hmain := card_filter_addMonoidHom_mem Φ hΦ_surj A
  rw [← hbox_card, hcardG] at hmain
  have hratio : (A.card : ℝ) / (Fintype.card H : ℝ) = δ := by
    dsimp only [δ]
    rw [hcardA, hcardH]
    simp only [Nat.cast_mul, Nat.cast_prod]
    have hprod_div :
        (∏ p : S, ((goodFiber p).card : ℝ)) /
          (∏ p : S, ((Ideal.absNorm p.1.asIdeal : ℝ) * (Ideal.absNorm p.1.asIdeal : ℝ))) =
        ∏ p : S, localBadProb K hconj p.1 (side₁ p.1) (side₂ p.1) (r₁ p.1) (r₂ p.1) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      simpa [Nat.cast_mul] using hfiber_prob p
    rw [← Finset.prod_coe_sort S (fun p => (Ideal.absNorm p.asIdeal : ℝ) * (Ideal.absNorm p.asIdeal : ℝ)),
      ← Finset.prod_coe_sort S (fun p => localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)),
      ← hprod_div]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hres : (((intBox (fun _ => (0 : ℤ)) (fun _ => Q_prod)).filter Pred).card : ℝ) =
      ((A.card : ℝ) / (Fintype.card H : ℝ)) * ((Q_prod ^ d : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hHpos)]
    exact hmain
  rw [hres, hratio, Nat.cast_pow]

/-! ### Helper lemmas for `block_sieve_intBox_OK` -/

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (le_trans (hf0 a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_le_one_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nn s f (fun _ => 1) hf0 hf1

private lemma one_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma prod_le_prod_of_subset_one_le_real {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} (h : s ⊆ t) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real (t \ s) f fun i hi => hf1 i (Finset.mem_sdiff.mp hi).1
  have h0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf0
  nlinarith

private lemma localBadProb_bounds (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hconj : ConjStable K) (p : HeightOneSpectrum (𝓞 (realSubfield K)))
    (side₁ side₂ : Bool) (r₁ r₂ : 𝓞 K) (hq3 : 3 ≤ Ideal.absNorm p.asIdeal) :
    let q : ℝ := (Ideal.absNorm p.asIdeal : ℝ)
    let u : ℝ := localBadProb K hconj p side₁ side₂ r₁ r₂
    q⁻¹ ≤ u ∧ u ≤ 2 / q ∧ 0 ≤ u ∧ u ≤ 2 / 3 := by
  dsimp only [localBadProb]
  set q : ℝ := (Ideal.absNorm p.asIdeal : ℝ)
  have hq : (3 : ℝ) ≤ q := by
    dsimp only [q]
    exact_mod_cast hq3
  have hqpos : 0 < q := by linarith
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hqpos
  have hqinv_le : q⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hqpos (by norm_num)]
    linarith
  have hqinv_sq : q⁻¹ ^ 2 ≤ q⁻¹ := by nlinarith
  split_ifs
  · refine ⟨le_rfl, ?_, le_of_lt hqinv, by linarith⟩
    rw [div_eq_mul_inv]; linarith
  · refine ⟨by linarith, ?_, by linarith, by linarith⟩
    rw [div_eq_mul_inv]
  · refine ⟨by nlinarith, ?_, by nlinarith, by nlinarith⟩
    rw [div_eq_mul_inv]; nlinarith

private lemma exp_neg_three_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 / 3) :
    Real.exp (-3 * t) ≤ 1 - t := by
  have h1 : 1 ≤ (1 - t) * (1 + 3 * t) := by nlinarith
  have h2 : 1 + 3 * t ≤ Real.exp (3 * t) := by
    have := Real.add_one_le_exp (3 * t)
    linarith
  have h3 : 1 ≤ (1 - t) * Real.exp (3 * t) :=
    le_trans h1 (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hexp_pos : 0 < Real.exp (-3 * t) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hexp_pos)
  rw [one_mul, mul_assoc, ← Real.exp_add] at h4
  have hzero : 3 * t + -3 * t = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one] at h4
  exact h4

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [← Real.exp_add] at this
    simpa using this
  have h3 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h4 : (1 - x) * Real.exp x ≤ (1 - x) * (1 + 2 * x) := le_trans h2 h3
  nlinarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
    have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma sum_powerset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ℝ) :
    ∑ S ∈ s.powerset, ∏ p ∈ S, u p = ∏ p ∈ s, (1 + u p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih]
    · rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ heq => by
        have h1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp h₁ h)
        have h2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp h₂ h)
        have := congrArg (fun T => T.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      have hterm : ∑ S ∈ s.powerset, ∏ p ∈ insert a S, u p =
          u a * ∑ S ∈ s.powerset, ∏ p ∈ S, u p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        exact Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hS h))
      rw [hterm]
      ring
    · rw [Finset.disjoint_left]
      intro S hS hSim
      rcases Finset.mem_image.mp hSim with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS (Finset.mem_insert_self a T))

private lemma sum_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
  suffices h : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ N by
    rw [h]
    have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
    linarith
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_mul_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ 2 := by
  suffices h : ∑ j ∈ Finset.range N, (j : ℝ) * (1 / 2 : ℝ) ^ j =
      2 - 2 * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N by
    rw [h]
    have hnn : 0 ≤ 2 * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N := by positivity
    linarith
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_quarter_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j ≤ 2 := by
  suffices h : ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ j = 4 / 3 - (4 / 3) * (1 / 4 : ℝ) ^ N by
    rw [h]
    have hnn : 0 ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by positivity
    linarith
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma pow_div_factorial_step {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 2 * C ≤ (k : ℝ)) :
    C ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ (1 / 2) * (C ^ k / (k.factorial : ℝ)) := by
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdiv : C / ((k : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hk1 (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc C ^ k * C / (((k : ℝ) + 1) * (k.factorial : ℝ))
      = (C / ((k : ℝ) + 1)) * (C ^ k / (k.factorial : ℝ)) := by
        rw [div_mul_div_comm]; ring
    _ ≤ (1 / 2) * (C ^ k / (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)

private lemma pow_div_factorial_decay {C : ℝ} (hC : 0 ≤ C) {k : ℕ} (hk : 2 * C ≤ (k : ℝ))
    (t : ℕ) :
    C ^ (k + t) / ((k + t).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ t * (C ^ k / (k.factorial : ℝ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hkt : 2 * C ≤ ((k + t : ℕ) : ℝ) := by
      push_cast; linarith
    calc C ^ (k + (t + 1)) / ((k + (t + 1)).factorial : ℝ)
        = C ^ ((k + t) + 1) / (((k + t) + 1).factorial : ℝ) := by rw [Nat.add_assoc]
      _ ≤ (1 / 2) * (C ^ (k + t) / ((k + t).factorial : ℝ)) := pow_div_factorial_step hC hkt
      _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ t * (C ^ k / (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (t + 1) * (C ^ k / (k.factorial : ℝ)) := by ring

private lemma exists_M0_sieve (C_M ε : ℝ) (hCM : 1 ≤ C_M) (hε : 0 < ε) :
    ∃ M₀ : ℕ,
      (∀ j : ℕ,
        C_M ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ) * Real.exp (3 * C_M) ≤
          (1 / 4 : ℝ) ^ j * min (1 / 4) (ε / 16)) := by
  have hCM0 : 0 ≤ C_M := by linarith
  let K₁ : ℕ := ⌈2 * C_M⌉₊
  have hK₁ : 2 * C_M ≤ (K₁ : ℝ) := Nat.le_ceil _
  let target : ℝ := min (1 / 4) (ε / 16)
  have htarget : 0 < target := lt_min (by norm_num) (by linarith)
  let base : ℝ := C_M ^ K₁ / (K₁.factorial : ℝ) * Real.exp (3 * C_M)
  have hbase : 0 ≤ base := by dsimp [base]; positivity
  let t : ℕ := ⌈base / target⌉₊ + 1
  let M₀ : ℕ := K₁ + t
  refine ⟨M₀, fun j => ?_⟩
  have hM0_ge : 2 * C_M ≤ ((2 * M₀ + 1 : ℕ) : ℝ) := by
    have : K₁ ≤ 2 * M₀ + 1 := by dsimp [M₀]; omega
    have hcast : (K₁ : ℝ) ≤ ((2 * M₀ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
    linarith
  have hstep1 : C_M ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ) ≤
      (1 / 4 : ℝ) ^ j * (C_M ^ (2 * M₀ + 1) / ((2 * M₀ + 1).factorial : ℝ)) := by
    have heq : 2 * (M₀ + j) + 1 = (2 * M₀ + 1) + 2 * j := by omega
    rw [heq]
    have hdec := pow_div_factorial_decay hCM0 hM0_ge (2 * j)
    have hpow : (1 / 2 : ℝ) ^ (2 * j) = (1 / 4 : ℝ) ^ j := by
      rw [pow_mul]; norm_num
    rwa [hpow] at hdec
  have hstep0 : C_M ^ (2 * M₀ + 1) / ((2 * M₀ + 1).factorial : ℝ) * Real.exp (3 * C_M) ≤ target := by
    have heq : 2 * M₀ + 1 = K₁ + (K₁ + 2 * t + 1) := by dsimp [M₀]; omega
    rw [heq]
    have hdec := pow_div_factorial_decay hCM0 hK₁ (K₁ + 2 * t + 1)
    have hpow_le : (1 / 2 : ℝ) ^ (K₁ + 2 * t + 1) ≤ (1 / 2 : ℝ) ^ t := by
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      omega
    have ht_lt : (t : ℝ) < (2 : ℝ) ^ t := by
      exact_mod_cast (Nat.lt_two_pow_self : t < 2 ^ t)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hhalf_le : (1 / 2 : ℝ) ^ t ≤ 1 / (t : ℝ) := by
      rw [one_div_pow, one_div_le_one_div (by positivity) ht_pos]
      exact le_of_lt ht_lt
    have hbt : base / target ≤ (t : ℝ) := by
      have := Nat.le_ceil (base / target)
      have h1 : (⌈base / target⌉₊ : ℝ) ≤ (t : ℝ) := by
        dsimp [t]; push_cast; linarith
      linarith
    have hbt' : (1 / (t : ℝ)) * base ≤ target := by
      rw [one_div, inv_mul_le_iff₀ ht_pos]
      exact (div_le_iff₀ htarget).mp hbt
    calc C_M ^ (K₁ + (K₁ + 2 * t + 1)) / ((K₁ + (K₁ + 2 * t + 1)).factorial : ℝ) * Real.exp (3 * C_M)
        ≤ ((1 / 2 : ℝ) ^ (K₁ + 2 * t + 1) * (C_M ^ K₁ / (K₁.factorial : ℝ))) * Real.exp (3 * C_M) :=
          mul_le_mul_of_nonneg_right hdec (le_of_lt (Real.exp_pos _))
      _ = (1 / 2 : ℝ) ^ (K₁ + 2 * t + 1) * base := by dsimp [base]; ring
      _ ≤ (1 / 2 : ℝ) ^ t * base := mul_le_mul_of_nonneg_right hpow_le hbase
      _ ≤ (1 / (t : ℝ)) * base := mul_le_mul_of_nonneg_right hhalf_le hbase
      _ ≤ target := hbt'
  calc C_M ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ) * Real.exp (3 * C_M)
      ≤ ((1 / 4 : ℝ) ^ j * (C_M ^ (2 * M₀ + 1) / ((2 * M₀ + 1).factorial : ℝ))) * Real.exp (3 * C_M) :=
        mul_le_mul_of_nonneg_right hstep1 (le_of_lt (Real.exp_pos _))
    _ = (1 / 4 : ℝ) ^ j * (C_M ^ (2 * M₀ + 1) / ((2 * M₀ + 1).factorial : ℝ) * Real.exp (3 * C_M)) := by
        ring
    _ ≤ (1 / 4 : ℝ) ^ j * target := mul_le_mul_of_nonneg_left hstep0 (by positivity)

private lemma one_add_pow_sub_one_sub_pow_le (d : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ d - (1 - t) ^ d ≤ (2 : ℝ) ^ d * (d : ℝ) * t := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hdecomp : (1 + t) ^ (k + 1) - (1 - t) ^ (k + 1) =
        (1 + t) * ((1 + t) ^ k - (1 - t) ^ k) + 2 * t * (1 - t) ^ k := by ring
    rw [hdecomp]
    have h1 : (1 + t) * ((1 + t) ^ k - (1 - t) ^ k) ≤ 2 * ((2 : ℝ) ^ k * (k : ℝ) * t) := by
      have hnn : 0 ≤ (1 + t) ^ k - (1 - t) ^ k := by
        have : (1 - t) ^ k ≤ (1 + t) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        linarith
      calc (1 + t) * ((1 + t) ^ k - (1 - t) ^ k)
          ≤ 2 * ((1 + t) ^ k - (1 - t) ^ k) := mul_le_mul_of_nonneg_right (by linarith) hnn
        _ ≤ 2 * ((2 : ℝ) ^ k * (k : ℝ) * t) := mul_le_mul_of_nonneg_left ih (by norm_num)
    have h2 : 2 * t * (1 - t) ^ k ≤ 2 * t * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (by linarith)
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    nlinarith

private lemma prod_add_sub_prod_sub_le {d : ℕ} (L : Fin d → ℝ) (q B_min : ℝ)
    (hq0 : 0 ≤ q) (hB : 0 < B_min) (hLB : ∀ i, B_min ≤ L i) (hqB : q ≤ B_min) :
    (∏ i : Fin d, (L i + q)) - (∏ i : Fin d, (L i - q)) ≤
      ((2 : ℝ) ^ d * (d : ℝ)) * (q / B_min) * (∏ i : Fin d, L i) := by
  have hLpos : ∀ i, 0 < L i := fun i => lt_of_lt_of_le hB (hLB i)
  set t := q / B_min
  have ht0 : 0 ≤ t := div_nonneg hq0 (le_of_lt hB)
  have ht1 : t ≤ 1 := (div_le_one hB).mpr hqB
  have hup : ∏ i : Fin d, (L i + q) ≤ (∏ i : Fin d, L i) * (1 + t) ^ d := by
    have hfac : ∏ i : Fin d, (L i + q) = (∏ i : Fin d, L i) * ∏ i : Fin d, (1 + q / L i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : L i ≠ 0 := ne_of_gt (hLpos i)
      rw [mul_add, mul_one, mul_div_cancel₀ _ hne]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => le_of_lt (hLpos i))
    calc ∏ i : Fin d, (1 + q / L i)
        ≤ ∏ _i : Fin d, (1 + t) := by
          refine prod_le_prod_nn Finset.univ _ _ (fun i _ => by have := hLpos i; positivity) (fun i _ => ?_)
          have : q / L i ≤ q / B_min := div_le_div_of_nonneg_left hq0 hB (hLB i)
          linarith
      _ = (1 + t) ^ d := by simp
  have hlo : (∏ i : Fin d, L i) * (1 - t) ^ d ≤ ∏ i : Fin d, (L i - q) := by
    have hfac : ∏ i : Fin d, (L i - q) = (∏ i : Fin d, L i) * ∏ i : Fin d, (1 - q / L i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : L i ≠ 0 := ne_of_gt (hLpos i)
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]
    rw [hfac]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => le_of_lt (hLpos i))
    calc (1 - t) ^ d = ∏ _i : Fin d, (1 - t) := by simp
      _ ≤ ∏ i : Fin d, (1 - q / L i) := by
          refine prod_le_prod_nn Finset.univ _ _ (fun _ _ => by linarith) (fun i _ => ?_)
          have : q / L i ≤ q / B_min := div_le_div_of_nonneg_left hq0 hB (hLB i)
          linarith
  have hdiff : (1 + t) ^ d - (1 - t) ^ d ≤ (2 : ℝ) ^ d * (d : ℝ) * t :=
    one_add_pow_sub_one_sub_pow_le d ht0 ht1
  have hprod_nn : 0 ≤ ∏ i : Fin d, L i := Finset.prod_nonneg fun i _ => le_of_lt (hLpos i)
  calc (∏ i : Fin d, (L i + q)) - (∏ i : Fin d, (L i - q))
      ≤ (∏ i : Fin d, L i) * (1 + t) ^ d - (∏ i : Fin d, L i) * (1 - t) ^ d := by linarith
    _ = ((1 + t) ^ d - (1 - t) ^ d) * (∏ i : Fin d, L i) := by ring
    _ ≤ ((2 : ℝ) ^ d * (d : ℝ) * t) * (∏ i : Fin d, L i) :=
        mul_le_mul_of_nonneg_right hdiff hprod_nn
    _ = ((2 : ℝ) ^ d * (d : ℝ)) * t * (∏ i : Fin d, L i) := by ring

private lemma exists_dyadic_block {N : ℕ} {x L : ℝ}
    (hlo : (2 : ℝ) ^ (-(N : ℤ)) * L < x) (hhi : x ≤ L) :
    ∃ j < N, (2 : ℝ) ^ (-(j : ℤ) - 1) * L < x ∧ x ≤ (2 : ℝ) ^ (-(j : ℤ)) * L := by
  induction N generalizing L with
  | zero =>
    simp at hlo
    linarith
  | succ n ih =>
    by_cases hmid : (2 : ℝ) ^ (-(0 : ℤ) - 1) * L < x
    · refine ⟨0, Nat.succ_pos n, hmid, ?_⟩
      simpa using hhi
    · push_neg at hmid
      have hlo' : (2 : ℝ) ^ (-(n : ℤ)) * ((2 : ℝ) ^ (-(1 : ℤ)) * L) < x := by
        have hexp : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(1 : ℤ)) = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
        rw [← mul_assoc, hexp]
        exact hlo
      have hhi' : x ≤ (2 : ℝ) ^ (-(1 : ℤ)) * L := by simpa using hmid
      rcases ih hlo' hhi' with ⟨j, hjn, h1, h2⟩
      refine ⟨j + 1, Nat.succ_lt_succ hjn, ?_, ?_⟩
      · have hexp : (2 : ℝ) ^ (-(j : ℤ) - 1) * (2 : ℝ) ^ (-(1 : ℤ)) =
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ) - 1) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
        rwa [← mul_assoc, hexp] at h1
      · have hexp : (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (-(1 : ℤ)) =
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
        rwa [← mul_assoc, hexp] at h2

private lemma exists_nat_const_mul_log_pow_le_rpow
    (A α : ℝ) (hA : 0 < A) (hα : 0 < α) (K : ℕ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      1 ≤ Real.log (2 * (n : ℝ)) ∧
      A * (Real.log (2 * (n : ℝ))) ^ K ≤ (n : ℝ) ^ α := by
  let K' : ℕ := K + 1
  have hK'pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  let δ : ℝ := α / (2 * (K' : ℝ))
  have hδpos : 0 < δ := div_pos hα (by positivity)
  let M : ℝ := max 1 (A * (1 / δ) ^ K' * (2 : ℝ) ^ (α / 2))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have hMge : A * (1 / δ) ^ K' * (2 : ℝ) ^ (α / 2) ≤ M := le_max_right _ _
  let n₀ : ℕ := max (⌈Real.exp 1⌉₊ + 2) (⌈M ^ (2 / α)⌉₊ + 2)
  refine ⟨n₀, le_trans (by omega : 2 ≤ ⌈Real.exp 1⌉₊ + 2) (le_max_left _ _), fun n hn => ?_⟩
  have hn1 : ⌈Real.exp 1⌉₊ + 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : ⌈M ^ (2 / α)⌉₊ + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have hexp : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have hc := Nat.le_ceil (Real.exp 1)
      have hcast : (⌈Real.exp 1⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at this
  refine ⟨hlog1, ?_⟩
  have hlog_bound : Real.log (2 * (n : ℝ)) ≤ (1 / δ) * (2 * (n : ℝ)) ^ δ := by
    have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
    have hrpow_pos : 0 < (2 * (n : ℝ)) ^ δ := Real.rpow_pos_of_pos h2n_pos δ
    have h1 : Real.log ((2 * (n : ℝ)) ^ δ) ≤ (2 * (n : ℝ)) ^ δ := by
      have := Real.log_le_sub_one_of_pos hrpow_pos
      linarith
    rw [Real.log_rpow h2n_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (one_div_pos.mpr hδpos))
    have hcancel : (1 / δ) * (δ * Real.log (2 * (n : ℝ))) = Real.log (2 * (n : ℝ)) := by
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hδpos), one_mul]
    rwa [hcancel] at h2
  have hpow_le : (Real.log (2 * (n : ℝ))) ^ K ≤ (Real.log (2 * (n : ℝ))) ^ K' :=
    pow_le_pow_right₀ hlog1 (Nat.le_succ K)
  have hlog_pow : (Real.log (2 * (n : ℝ))) ^ K' ≤
      (1 / δ) ^ K' * (2 : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) := by
    have h1 := pow_le_pow_left₀ (by linarith) hlog_bound K'
    rw [mul_pow, ← Real.rpow_natCast ((2 * (n : ℝ)) ^ δ), ← Real.rpow_mul (by positivity)] at h1
    have hδK : δ * (K' : ℝ) = α / 2 := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (ne_of_gt hK'pos)]
    rw [hδK, Real.mul_rpow (by norm_num) (le_of_lt hn_pos), ← mul_assoc] at h1
    exact h1
  have hM_le : M ≤ (n : ℝ) ^ (α / 2) := by
    have hc : M ^ (2 / α) ≤ (n : ℝ) := by
      have := Nat.le_ceil (M ^ (2 / α))
      have hcast : (⌈M ^ (2 / α)⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) hc (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul hM0] at h1
    have hexp : (2 / α) * (α / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm 2 α, div_self (mul_ne_zero (ne_of_gt hα) (by norm_num))]
    rw [hexp, Real.rpow_one] at h1
    exact h1
  calc A * (Real.log (2 * (n : ℝ))) ^ K
      ≤ A * (Real.log (2 * (n : ℝ))) ^ K' := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hA)
    _ ≤ A * ((1 / δ) ^ K' * (2 : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hlog_pow (le_of_lt hA)
    _ = (A * (1 / δ) ^ K' * (2 : ℝ) ^ (α / 2)) * (n : ℝ) ^ (α / 2) := by ring
    _ ≤ M * (n : ℝ) ^ (α / 2) :=
        mul_le_mul_of_nonneg_right hMge (le_of_lt (Real.rpow_pos_of_pos hn_pos _))
    _ ≤ (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) :=
        mul_le_mul_of_nonneg_right hM_le (le_of_lt (Real.rpow_pos_of_pos hn_pos _))
    _ = (n : ℝ) ^ α := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring

private lemma log_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) :
    Real.log (∏ i ∈ s, f i) = ∑ i ∈ s, Real.log (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.log_mul]
    · rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    · exact ne_of_gt (hf a (Finset.mem_insert_self a s))
    · exact ne_of_gt (Finset.prod_pos fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma block_prod_sieve_error
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K) (hnr : Nonreal K)
    (a : Fin (Module.finrank ℚ K) → ℤ) (L : Fin (Module.finrank ℚ K) → ℕ)
    (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (side₁ side₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
    (r₁ r₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → 𝓞 K)
    (I_extra : Ideal (𝓞 K)) (hI0 : I_extra ≠ ⊥) (x₀ : 𝓞 K)
    (hTsplit : ∀ p ∈ T, IsSplitPrime (realSubfield K) K p)
    (hT3 : ∀ p ∈ T, 3 ≤ Ideal.absNorm p.asIdeal)
    (hIcop : ∀ p ∈ T, IsCoprime I_extra (p.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K))))
    (N_blocks : ℕ)
    (B : ℕ → Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hBsub : ∀ j ∈ Finset.range N_blocks, B j ⊆ T)
    (hBdisj : Set.PairwiseDisjoint (↑(Finset.range N_blocks) : Set ℕ) B)
    (ℱ : ℕ → Finset (Finset (HeightOneSpectrum (𝓞 (realSubfield K)))))
    (hℱsub : ∀ j ∈ Finset.range N_blocks, ℱ j ⊆ (B j).powerset)
    (w : ℕ → Finset (HeightOneSpectrum (𝓞 (realSubfield K))) → ℝ)
    (hw : ∀ j ∈ Finset.range N_blocks, ∀ S ∈ ℱ j, |w j S| ≤ 1)
    (B_min Q_max : ℝ) (hBmin : 0 < B_min) (hLB : ∀ i, B_min ≤ (L i : ℝ)) (hQB : Q_max ≤ B_min)
    (hQmax : ∀ g : (j : Finset.range N_blocks) → ℱ j.1,
      ((Ideal.absNorm I_extra *
        ∏ p ∈ Finset.univ.biUnion (fun j : Finset.range N_blocks => (g j).1),
          Ideal.absNorm p.asIdeal : ℕ) : ℝ) ≤ Q_max) :
    let d := Module.finrank ℚ K
    let vol : ℝ := ∏ i : Fin d, (L i : ℝ)
    let u : HeightOneSpectrum (𝓞 (realSubfield K)) → ℝ :=
      fun p => localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)
    let bad : HeightOneSpectrum (𝓞 (realSubfield K)) → (Fin d → ℤ) → Prop :=
      fun p v => localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v)
    let actual : ℝ :=
      ∑ v ∈ intBox a L,
        (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.range N_blocks,
          ∑ S ∈ ℱ j, w j S * (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0)
    let expected : ℝ :=
      vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        ∏ j ∈ Finset.range N_blocks, ∑ S ∈ ℱ j, w j S * (∏ p ∈ S, u p)
    |actual - expected| ≤
      ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) *
        vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ T, (1 + u p) := by
  intro d vol u bad actual expected
  set J := Finset.range N_blocks
  let S_of : ((j : J) → ℱ j.1) → Finset (HeightOneSpectrum (𝓞 (realSubfield K))) :=
    fun g => Finset.univ.biUnion (fun j : J => (g j).1)
  have hSg_sub : ∀ g : (j : J) → ℱ j.1, S_of g ⊆ T := by
    intro g p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact hBsub j.1 j.2 (Finset.mem_powerset.mp (hℱsub j.1 j.2 (g j).2) hpj)
  have hSg_disj : ∀ g : (j : J) → ℱ j.1,
      Set.PairwiseDisjoint (↑(Finset.univ : Finset J) : Set J) (fun j : J => (g j).1) := by
    intro g j₁ _ j₂ _ hne
    have hne1 : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
    have hdB := hBdisj j₁.2 j₂.2 hne1
    exact hdB.mono (Finset.mem_powerset.mp (hℱsub j₁.1 j₁.2 (g j₁).2))
      (Finset.mem_powerset.mp (hℱsub j₂.1 j₂.2 (g j₂).2))
  -- Expand actual using Fintype.prod_sum
  have hactual : actual =
      ∑ g : (j : J) → ℱ j.1,
        (∏ j : J, w j.1 (g j).1) *
        ((((intBox a L).filter (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧
            ∀ p ∈ S_of g, bad p v)).card : ℝ)) := by
    dsimp only [actual]
    have hpoint : ∀ v : Fin d → ℤ,
        (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.range N_blocks, ∑ S ∈ ℱ j, w j S * (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0) =
        ∑ g : (j : J) → ℱ j.1,
          (∏ j : J, w j.1 (g j).1) *
          (if (boxElemOK K v - x₀) ∈ I_extra ∧ ∀ p ∈ S_of g, bad p v then (1 : ℝ) else 0) := by
      intro v
      rw [← Finset.prod_coe_sort J]
      have hsum_coe : ∀ j : J,
          ∑ S ∈ ℱ j.1, w j.1 S * (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0) =
          ∑ S : ℱ j.1, w j.1 S.1 * (if ∀ p ∈ S.1, bad p v then (1 : ℝ) else 0) :=
        fun j => (Finset.sum_coe_sort (ℱ j.1)
          (fun S => w j.1 S * (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0))).symm
      simp_rw [hsum_coe]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib]
      have hind : ∏ j : J, (if ∀ p ∈ (g j).1, bad p v then (1 : ℝ) else 0) =
          if ∀ p ∈ S_of g, bad p v then (1 : ℝ) else 0 := by
        by_cases h : ∀ p ∈ S_of g, bad p v
        · rw [if_pos h]
          refine Finset.prod_eq_one fun j _ => ?_
          rw [if_pos (fun p hp => h p (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hp⟩))]
        · rw [if_neg h]
          push_neg at h
          rcases h with ⟨p, hp, hnot⟩
          rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
          refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          rw [if_neg (fun hall => hnot (hall p hpj))]
      rw [hind]
      by_cases h1 : (boxElemOK K v - x₀) ∈ I_extra <;>
        by_cases h2 : ∀ p ∈ S_of g, bad p v <;> simp [h1, h2]
    have hsum_eq :
        ∑ v ∈ intBox a L,
          (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.range N_blocks,
            ∑ S ∈ ℱ j, w j S * (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0) =
        ∑ v ∈ intBox a L, ∑ g : (j : J) → ℱ j.1,
          (∏ j : J, w j.1 (g j).1) *
          (if (boxElemOK K v - x₀) ∈ I_extra ∧ ∀ p ∈ S_of g, bad p v then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun v _ => hpoint v
    rw [hsum_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Expand expected using Fintype.prod_sum
  have hexpected : expected =
      ∑ g : (j : J) → ℱ j.1,
        (∏ j : J, w j.1 (g j).1) *
        (((Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ S_of g, u p) * vol) := by
    dsimp only [expected]
    rw [← Finset.prod_coe_sort J]
    have hsum_coe : ∀ j : J,
        ∑ S ∈ ℱ j.1, w j.1 S * (∏ p ∈ S, u p) =
        ∑ S : ℱ j.1, w j.1 S.1 * (∏ p ∈ S.1, u p) :=
      fun j => (Finset.sum_coe_sort (ℱ j.1) (fun S => w j.1 S * (∏ p ∈ S, u p))).symm
    simp_rw [hsum_coe]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    dsimp only [S_of]
    rw [Finset.prod_mul_distrib, Finset.prod_biUnion (hSg_disj g)]
    ring
  rw [hactual, hexpected, ← Finset.sum_sub_distrib]
  -- Per-monomial error bound
  have hmono : ∀ g : (j : J) → ℱ j.1,
      |(∏ j : J, w j.1 (g j).1) *
          ((((intBox a L).filter (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧
              ∀ p ∈ S_of g, bad p v)).card : ℝ)) -
       (∏ j : J, w j.1 (g j).1) *
          (((Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ S_of g, u p) * vol)| ≤
      ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) *
        (vol * ((Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ S_of g, u p)) := by
    intro g
    rw [← mul_sub, abs_mul]
    have hwprod : |∏ j : J, w j.1 (g j).1| ≤ 1 := by
      rw [Finset.abs_prod]
      exact prod_le_one_nn Finset.univ _ (fun j _ => abs_nonneg _)
        (fun j _ => hw j.1 j.2 (g j).1 (g j).2)
    set Sg := S_of g
    have hSg_split : ∀ p ∈ Sg, IsSplitPrime (realSubfield K) K p :=
      fun p hp => hTsplit p (hSg_sub g hp)
    have hSg_cop : ∀ p ∈ Sg, IsCoprime I_extra (p.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K))) :=
      fun p hp => hIcop p (hSg_sub g hp)
    have hcrt := crt_periodic_density_OK K hconj hnr Sg hSg_split side₁ side₂ r₁ r₂ I_extra hI0 hSg_cop x₀
    set Q := Ideal.absNorm I_extra * ∏ p ∈ Sg, Ideal.absNorm p.asIdeal
    set δ := (Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ Sg, u p
    have hQle_max : (Q : ℝ) ≤ Q_max := hQmax g
    have hQle_B : (Q : ℝ) ≤ B_min := le_trans hQle_max hQB
    have hQL : ∀ i, Q ≤ L i := fun i => by
      have : (Q : ℝ) ≤ (L i : ℝ) := le_trans hQle_B (hLB i)
      exact_mod_cast this
    have herr := card_filter_periodic_error a L Q hcrt.1
      (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧ ∀ p ∈ Sg, bad p v)
      hcrt.2.1 δ hcrt.2.2 hQL
    have hbox_err := prod_add_sub_prod_sub_le (fun i => (L i : ℝ)) (Q : ℝ) B_min
      (Nat.cast_nonneg Q) hBmin hLB hQle_B
    have h1_le_Qδ : 1 ≤ (Q : ℝ) * δ := by
      have hNIpos : (0 : ℝ) < (Ideal.absNorm I_extra : ℝ) :=
        Nat.cast_pos.mpr (absNorm_pos_of_ne_bot hI0)
      have hprod_ge : 1 ≤ ∏ p ∈ Sg, ((Ideal.absNorm p.asIdeal : ℝ) * u p) := by
        refine one_le_prod_real Sg _ fun p hp => ?_
        have hb := localBadProb_bounds K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (hT3 p (hSg_sub g hp))
        have hqpos : (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) :=
          Nat.cast_pos.mpr (by have := hT3 p (hSg_sub g hp); omega)
        have h1 := mul_le_mul_of_nonneg_left hb.1 (le_of_lt hqpos)
        rwa [mul_inv_cancel₀ (ne_of_gt hqpos)] at h1
      have heq : (Q : ℝ) * δ = ∏ p ∈ Sg, ((Ideal.absNorm p.asIdeal : ℝ) * u p) := by
        dsimp [Q, δ]
        push_cast
        rw [Finset.prod_mul_distrib]
        calc ((Ideal.absNorm I_extra : ℝ) * ∏ p ∈ Sg, (Ideal.absNorm p.asIdeal : ℝ)) *
              ((Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ Sg, u p)
            = ((Ideal.absNorm I_extra : ℝ) * (Ideal.absNorm I_extra : ℝ)⁻¹) *
              ((∏ p ∈ Sg, (Ideal.absNorm p.asIdeal : ℝ)) * ∏ p ∈ Sg, u p) := by ring
          _ = (∏ p ∈ Sg, (Ideal.absNorm p.asIdeal : ℝ)) * ∏ p ∈ Sg, u p := by
              rw [mul_inv_cancel₀ (ne_of_gt hNIpos), one_mul]
      rw [heq]
      exact hprod_ge
    have hQ_le_Q2δ : (Q : ℝ) ≤ Q_max ^ 2 * δ := by
      have hQnn : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
      have h1 : (Q : ℝ) ≤ (Q : ℝ) ^ 2 * δ := by
        have := mul_le_mul_of_nonneg_left h1_le_Qδ hQnn
        nlinarith
      have hδnn : 0 ≤ δ := by
        refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
        exact Finset.prod_nonneg fun p hp =>
          (localBadProb_bounds K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (hT3 p (hSg_sub g hp))).2.2.1
      have hsq : (Q : ℝ) ^ 2 ≤ Q_max ^ 2 := pow_le_pow_left₀ hQnn hQle_max 2
      exact le_trans h1 (mul_le_mul_of_nonneg_right hsq hδnn)
    have hvol_nn : 0 ≤ vol := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    have herr' : |(((intBox a L).filter (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧
        ∀ p ∈ Sg, bad p v)).card : ℝ) - δ * vol| ≤
        ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * (vol * δ) := by
      calc |(((intBox a L).filter (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧
            ∀ p ∈ Sg, bad p v)).card : ℝ) - δ * vol|
          ≤ (∏ i : Fin d, ((L i : ℝ) + (Q : ℝ))) - (∏ i : Fin d, ((L i : ℝ) - (Q : ℝ))) := herr
        _ ≤ ((2 : ℝ) ^ d * (d : ℝ)) * ((Q : ℝ) / B_min) * vol := hbox_err
        _ ≤ ((2 : ℝ) ^ d * (d : ℝ)) * ((Q_max ^ 2 * δ) / B_min) * vol :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hQ_le_Q2δ (le_of_lt hBmin))
                (by positivity))
              hvol_nn
        _ = ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * (vol * δ) := by ring
    calc |∏ j : J, w j.1 (g j).1| *
            |(((intBox a L).filter (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧
              ∀ p ∈ Sg, bad p v)).card : ℝ) - δ * vol|
        ≤ 1 * (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * (vol * δ)) :=
          mul_le_mul hwprod herr' (abs_nonneg _) zero_le_one
      _ = ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * (vol * δ) := one_mul _
  -- Sum over all g and bound the unsigned weights
  have hsum_le : |∑ g : (j : J) → ℱ j.1,
      ((∏ j : J, w j.1 (g j).1) *
        ((((intBox a L).filter (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧
            ∀ p ∈ S_of g, bad p v)).card : ℝ)) -
       (∏ j : J, w j.1 (g j).1) *
        (((Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ S_of g, u p) * vol))| ≤
      ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        ∑ g : (j : J) → ℱ j.1, ∏ p ∈ S_of g, u p := by
    calc _ ≤ ∑ g : (j : J) → ℱ j.1,
            |(∏ j : J, w j.1 (g j).1) *
              ((((intBox a L).filter (fun v => (boxElemOK K v - x₀) ∈ I_extra ∧
                  ∀ p ∈ S_of g, bad p v)).card : ℝ)) -
             (∏ j : J, w j.1 (g j).1) *
              (((Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ S_of g, u p) * vol)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g : (j : J) → ℱ j.1,
            ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) *
              (vol * ((Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ S_of g, u p)) :=
          Finset.sum_le_sum fun g _ => hmono g
      _ = ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
            ∑ g : (j : J) → ℱ j.1, ∏ p ∈ S_of g, u p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
  have hu_nn : ∀ p ∈ T, 0 ≤ u p := fun p hp =>
    (localBadProb_bounds K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (hT3 p hp)).2.2.1
  have hweight : ∑ g : (j : J) → ℱ j.1, ∏ p ∈ S_of g, u p ≤ ∏ p ∈ T, (1 + u p) := by
    have h1 : ∑ g : (j : J) → ℱ j.1, ∏ p ∈ S_of g, u p =
        ∏ j ∈ J, ∑ S ∈ ℱ j, ∏ p ∈ S, u p := by
      have hprod : ∀ g : (j : J) → ℱ j.1,
          ∏ p ∈ S_of g, u p = ∏ j : J, ∏ p ∈ (g j).1, u p := fun g => by
        dsimp only [S_of]
        exact Finset.prod_biUnion (hSg_disj g)
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (j : J) (S : ℱ j.1) => ∏ p ∈ S.1, u p)]
      rw [← Finset.prod_coe_sort J]
      refine Finset.prod_congr rfl fun j _ =>
        Finset.sum_coe_sort (ℱ j.1) (fun S => ∏ p ∈ S, u p)
    rw [h1]
    have h2 : ∏ j ∈ J, ∑ S ∈ ℱ j, ∏ p ∈ S, u p ≤ ∏ j ∈ J, ∏ p ∈ B j, (1 + u p) := by
      refine prod_le_prod_nn J _ _ (fun j hj => Finset.sum_nonneg fun S hS =>
        Finset.prod_nonneg fun p hp => hu_nn p (hBsub j hj (Finset.mem_powerset.mp (hℱsub j hj hS) hp)))
        (fun j hj => ?_)
      rw [← sum_powerset_prod]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hℱsub j hj)
        (fun S hS _ => Finset.prod_nonneg fun p hp => hu_nn p (hBsub j hj (Finset.mem_powerset.mp hS hp)))
    have h3 : ∏ j ∈ J, ∏ p ∈ B j, (1 + u p) = ∏ p ∈ J.biUnion B, (1 + u p) :=
      (Finset.prod_biUnion hBdisj).symm
    have hsub : J.biUnion B ⊆ T := Finset.biUnion_subset.mpr hBsub
    have h4 : ∏ p ∈ J.biUnion B, (1 + u p) ≤ ∏ p ∈ T, (1 + u p) :=
      prod_le_prod_of_subset_one_le_real hsub (fun p => 1 + u p)
        (fun p hp => by linarith [hu_nn p (hsub hp)])
        (fun p hp => by linarith [hu_nn p hp])
    exact le_trans h2 (h3 ▸ h4)
  have hfac_nn : 0 ≤ ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * vol * (Ideal.absNorm I_extra : ℝ)⁻¹ := by
    have hvol_nn : 0 ≤ vol := Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    have hB_nn : 0 ≤ B_min := le_of_lt hBmin
    positivity
  exact le_trans hsum_le (mul_le_mul_of_nonneg_left hweight hfac_nn)

private lemma block_sieve_main_term_bounds
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (side₁ side₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
    (r₁ r₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → 𝓞 K)
    (hT3 : ∀ p ∈ T, 3 ≤ Ideal.absNorm p.asIdeal)
    (ε C_M : ℝ) (hε : 0 < ε) (M₀ : ℕ)
    (hM₀ : ∀ j : ℕ,
      C_M ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ) * Real.exp (3 * C_M) ≤
        (1 / 4 : ℝ) ^ j * min (1 / 4) (ε / 16))
    (N_blocks : ℕ)
    (B : ℕ → Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hBsub : ∀ j ∈ Finset.range N_blocks, B j ⊆ T)
    (hBdisj : Set.PairwiseDisjoint (↑(Finset.range N_blocks) : Set ℕ) B)
    (hT_eq : T = (Finset.range N_blocks).biUnion B)
    (hblock : ∀ j ∈ Finset.range N_blocks,
      ∑ p ∈ B j, (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ C_M) :
    let u : HeightOneSpectrum (𝓞 (realSubfield K)) → ℝ :=
      fun p => localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)
    let Ω_star : ℝ := ∏ p ∈ T, (1 - u p)
    let U_main : ℕ → ℝ := fun j =>
      ∑ S ∈ (B j).powerset.filter (fun S => S.card ≤ 2 * (M₀ + j)),
        (-1 : ℝ) ^ S.card * (∏ p ∈ S, u p)
    let E_main : ℕ → ℝ := fun j =>
      ∑ S ∈ (B j).powerset.filter (fun S => S.card = 2 * (M₀ + j) + 1),
        ∏ p ∈ S, u p
    0 < Ω_star ∧
    ∏ j ∈ Finset.range N_blocks, U_main j ≤ (1 + ε / 2) * Ω_star ∧
    (1 - ε / 8) * Ω_star ≤ ∏ j ∈ Finset.range N_blocks, U_main j ∧
    ∑ j ∈ Finset.range N_blocks,
      E_main j * (∏ l ∈ (Finset.range N_blocks).erase j, U_main l) ≤ (ε / 4) * Ω_star := by
  intro u Ω_star U_main E_main
  let Ω_blk : ℕ → ℝ := fun j => ∏ p ∈ B j, (1 - u p)
  have hΩ_prod : Ω_star = ∏ j ∈ Finset.range N_blocks, Ω_blk j := by
    dsimp only [Ω_star, Ω_blk, u]
    conv_lhs => rw [hT_eq]
    exact Finset.prod_biUnion hBdisj
  have hu_bounds : ∀ p ∈ T, 0 ≤ u p ∧ u p ≤ 2 / (Ideal.absNorm p.asIdeal : ℝ) ∧ u p ≤ 2 / 3 := by
    intro p hp
    have hb := localBadProb_bounds K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (hT3 p hp)
    exact ⟨hb.2.2.1, hb.2.1, hb.2.2.2⟩
  have hΩ_blk_pos : ∀ j ∈ Finset.range N_blocks, Real.exp (-3 * C_M) ≤ Ω_blk j := by
    intro j hj
    have hsj : ∑ p ∈ B j, u p ≤ C_M := by
      calc ∑ p ∈ B j, u p
          ≤ ∑ p ∈ B j, (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) :=
            Finset.sum_le_sum fun p hp => (hu_bounds p (hBsub j hj hp)).2.1
        _ ≤ C_M := hblock j hj
    calc Real.exp (-3 * C_M)
        ≤ Real.exp (-3 * ∑ p ∈ B j, u p) := Real.exp_le_exp.mpr (by linarith only [hsj])
      _ = Real.exp (∑ p ∈ B j, (-3 * u p)) := by rw [Finset.mul_sum]
      _ = ∏ p ∈ B j, Real.exp (-3 * u p) := Real.exp_sum _ _
      _ ≤ ∏ p ∈ B j, (1 - u p) :=
          prod_le_prod_nn (B j) _ _ (fun _ _ => le_of_lt (Real.exp_pos _))
            (fun p hp => exp_neg_three_mul_le_one_sub
              (hu_bounds p (hBsub j hj hp)).1 (hu_bounds p (hBsub j hj hp)).2.2)
  have hΩ_blk_gt0 : ∀ j ∈ Finset.range N_blocks, 0 < Ω_blk j :=
    fun j hj => lt_of_lt_of_le (Real.exp_pos _) (hΩ_blk_pos j hj)
  have hΩ_star_pos : 0 < Ω_star := by
    rw [hΩ_prod]
    exact Finset.prod_pos hΩ_blk_gt0
  let target : ℝ := min (1 / 4) (ε / 16)
  have htarget_pos : 0 < target := lt_min (by norm_num) (by linarith only [hε])
  have htarget_le_q : target ≤ 1 / 4 := min_le_left _ _
  have htarget_le_e : target ≤ ε / 16 := min_le_right _ _
  let δ_blk : ℕ → ℝ := fun j => (1 / 4 : ℝ) ^ j * target
  have hδ_blk_nn : ∀ j, 0 ≤ δ_blk j := fun j => mul_nonneg (by positivity) (le_of_lt htarget_pos)
  have hδ_blk_le1 : ∀ j, δ_blk j ≤ 1 / 4 := fun j => by
    have h1 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (1 / 4 : ℝ) ^ j * target ≤ 1 * (1 / 4) :=
          mul_le_mul h1 htarget_le_q (le_of_lt htarget_pos) (by norm_num)
      _ = 1 / 4 := one_mul _
  have hblk_err : ∀ j ∈ Finset.range N_blocks,
      |U_main j - Ω_blk j| ≤ δ_blk j * Ω_blk j ∧
      0 ≤ E_main j ∧ E_main j ≤ δ_blk j * Ω_blk j := by
    intro j hj
    have hu0 : ∀ p ∈ B j, 0 ≤ u p := fun p hp => (hu_bounds p (hBsub j hj hp)).1
    have hu1 : ∀ p ∈ B j, u p ≤ 1 := fun p hp => le_trans (hu_bounds p (hBsub j hj hp)).2.2 (by norm_num)
    have hsj : ∑ p ∈ B j, u p ≤ C_M := by
      calc ∑ p ∈ B j, u p
          ≤ ∑ p ∈ B j, (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) :=
            Finset.sum_le_sum fun p hp => (hu_bounds p (hBsub j hj hp)).2.1
        _ ≤ C_M := hblock j hj
    have hsj_nn : 0 ≤ ∑ p ∈ B j, u p := Finset.sum_nonneg hu0
    have htr := elementary_sieve_truncation_error (B j) u hu0 hu1 (M₀ + j)
    have hpow_le : (∑ p ∈ B j, u p) ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ) ≤
        δ_blk j * Ω_blk j := by
      have h1 : (∑ p ∈ B j, u p) ^ (2 * (M₀ + j) + 1) ≤ C_M ^ (2 * (M₀ + j) + 1) :=
        pow_le_pow_left₀ hsj_nn hsj _
      have h2 : C_M ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ) ≤
          δ_blk j * Real.exp (-3 * C_M) := by
        have hM := hM₀ j
        have h3 := mul_le_mul_of_nonneg_right hM (le_of_lt (Real.exp_pos (-3 * C_M)))
        rw [mul_assoc, ← Real.exp_add] at h3
        have : 3 * C_M + (-3 * C_M) = 0 := by ring
        rw [this, Real.exp_zero, mul_one] at h3
        exact h3
      calc (∑ p ∈ B j, u p) ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ)
          ≤ C_M ^ (2 * (M₀ + j) + 1) / ((2 * (M₀ + j) + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ δ_blk j * Real.exp (-3 * C_M) := h2
        _ ≤ δ_blk j * Ω_blk j := mul_le_mul_of_nonneg_left (hΩ_blk_pos j hj) (hδ_blk_nn j)
    refine ⟨le_trans htr.2 hpow_le, ?_, le_trans (htr.1 (2 * (M₀ + j) + 1)) hpow_le⟩
    exact Finset.sum_nonneg fun S hS =>
      Finset.prod_nonneg fun p hp => hu0 p (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hp)
  have hsum_δ : ∑ j ∈ Finset.range N_blocks, δ_blk j ≤ 2 * target := by
    dsimp [δ_blk]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_quarter_pow_le N_blocks) (le_of_lt htarget_pos)
  have hprod_one_add_δ : ∏ j ∈ Finset.range N_blocks, (1 + δ_blk j) ≤ 1 + 4 * target := by
    calc ∏ j ∈ Finset.range N_blocks, (1 + δ_blk j)
        ≤ ∏ j ∈ Finset.range N_blocks, Real.exp (δ_blk j) :=
          prod_le_prod_nn (Finset.range N_blocks) _ _ (fun j _ => by linarith only [hδ_blk_nn j])
            (fun j _ => by linarith only [Real.add_one_le_exp (δ_blk j)])
      _ = Real.exp (∑ j ∈ Finset.range N_blocks, δ_blk j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * target) := Real.exp_le_exp.mpr hsum_δ
      _ ≤ 1 + 2 * (2 * target) := exp_le_one_add_two_mul (by linarith only [htarget_pos])
            (by linarith only [htarget_le_q])
      _ = 1 + 4 * target := by ring
  have hU_nn_all : ∀ j ∈ Finset.range N_blocks, 0 ≤ U_main j := by
    intro j hj
    have h := (abs_le.mp (hblk_err j hj).1).1
    have h1 : 0 ≤ (1 - δ_blk j) * Ω_blk j :=
      mul_nonneg (by linarith only [hδ_blk_le1 j]) (le_of_lt (hΩ_blk_gt0 j hj))
    linarith only [h, h1]
  have hU_prod_up : ∏ j ∈ Finset.range N_blocks, U_main j ≤ (1 + ε / 2) * Ω_star := by
    have h1 : ∏ j ∈ Finset.range N_blocks, U_main j ≤
        ∏ j ∈ Finset.range N_blocks, ((1 + δ_blk j) * Ω_blk j) := by
      refine prod_le_prod_nn (Finset.range N_blocks) _ _ hU_nn_all fun j hj => ?_
      have h := (abs_le.mp (hblk_err j hj).1).2
      linarith only [h]
    rw [Finset.prod_mul_distrib, ← hΩ_prod] at h1
    calc ∏ j ∈ Finset.range N_blocks, U_main j
        ≤ (∏ j ∈ Finset.range N_blocks, (1 + δ_blk j)) * Ω_star := h1
      _ ≤ (1 + 4 * target) * Ω_star := mul_le_mul_of_nonneg_right hprod_one_add_δ (le_of_lt hΩ_star_pos)
      _ ≤ (1 + ε / 2) * Ω_star :=
          mul_le_mul_of_nonneg_right (by linarith only [htarget_le_e, hε]) (le_of_lt hΩ_star_pos)
  have hU_prod_lo : (1 - ε / 8) * Ω_star ≤ ∏ j ∈ Finset.range N_blocks, U_main j := by
    have h1 : ∏ j ∈ Finset.range N_blocks, ((1 - δ_blk j) * Ω_blk j) ≤
        ∏ j ∈ Finset.range N_blocks, U_main j := by
      refine prod_le_prod_nn (Finset.range N_blocks) _ _ (fun j hj => ?_) (fun j hj => ?_)
      · exact mul_nonneg (by linarith only [hδ_blk_le1 j]) (le_of_lt (hΩ_blk_gt0 j hj))
      · have h := (abs_le.mp (hblk_err j hj).1).1
        linarith only [h]
    rw [Finset.prod_mul_distrib, ← hΩ_prod] at h1
    have h2 : 1 - 2 * target ≤ ∏ j ∈ Finset.range N_blocks, (1 - δ_blk j) := by
      calc 1 - 2 * target ≤ 1 - ∑ j ∈ Finset.range N_blocks, δ_blk j := by linarith only [hsum_δ]
        _ ≤ ∏ j ∈ Finset.range N_blocks, (1 - δ_blk j) :=
            one_sub_sum_le_prod_one_sub _ _ (fun j _ => hδ_blk_nn j)
              (fun j _ => le_trans (hδ_blk_le1 j) (by norm_num))
    calc (1 - ε / 8) * Ω_star
        ≤ (1 - 2 * target) * Ω_star :=
          mul_le_mul_of_nonneg_right (by linarith only [htarget_le_e]) (le_of_lt hΩ_star_pos)
      _ ≤ (∏ j ∈ Finset.range N_blocks, (1 - δ_blk j)) * Ω_star :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt hΩ_star_pos)
      _ ≤ ∏ j ∈ Finset.range N_blocks, U_main j := h1
  have hE_sum_up : ∑ j ∈ Finset.range N_blocks,
      E_main j * (∏ l ∈ (Finset.range N_blocks).erase j, U_main l) ≤ (ε / 4) * Ω_star := by
    have hterm : ∀ j ∈ Finset.range N_blocks,
        E_main j * (∏ l ∈ (Finset.range N_blocks).erase j, U_main l) ≤
        δ_blk j * (2 * Ω_star) := by
      intro j hj
      have hU_nn : ∀ l ∈ (Finset.range N_blocks).erase j, 0 ≤ U_main l :=
        fun l hl => hU_nn_all l (Finset.mem_of_mem_erase hl)
      have hprod_le : ∏ l ∈ (Finset.range N_blocks).erase j, U_main l ≤
          ∏ l ∈ (Finset.range N_blocks).erase j, ((1 + δ_blk l) * Ω_blk l) := by
        refine prod_le_prod_nn ((Finset.range N_blocks).erase j) _ _ hU_nn fun l hl => ?_
        have h := (abs_le.mp (hblk_err l (Finset.mem_of_mem_erase hl)).1).2
        linarith only [h]
      rw [Finset.prod_mul_distrib] at hprod_le
      have hsub_prod : ∏ l ∈ (Finset.range N_blocks).erase j, (1 + δ_blk l) ≤
          ∏ l ∈ Finset.range N_blocks, (1 + δ_blk l) :=
        prod_le_prod_of_subset_one_le_real (Finset.erase_subset j _) (fun l => 1 + δ_blk l)
          (fun l _ => by linarith only [hδ_blk_nn l])
          (fun l _ => by linarith only [hδ_blk_nn l])
      have hprod_2 : ∏ l ∈ (Finset.range N_blocks).erase j, (1 + δ_blk l) ≤ 2 :=
        le_trans hsub_prod (le_trans hprod_one_add_δ (by linarith only [htarget_le_q]))
      have hδj_nn : 0 ≤ δ_blk j := hδ_blk_nn j
      calc E_main j * (∏ l ∈ (Finset.range N_blocks).erase j, U_main l)
          ≤ (δ_blk j * Ω_blk j) *
            ((∏ l ∈ (Finset.range N_blocks).erase j, (1 + δ_blk l)) *
             (∏ l ∈ (Finset.range N_blocks).erase j, Ω_blk l)) :=
            mul_le_mul (hblk_err j hj).2.2 hprod_le (Finset.prod_nonneg hU_nn)
              (mul_nonneg hδj_nn (le_of_lt (hΩ_blk_gt0 j hj)))
        _ = δ_blk j * (∏ l ∈ (Finset.range N_blocks).erase j, (1 + δ_blk l)) *
            (Ω_blk j * ∏ l ∈ (Finset.range N_blocks).erase j, Ω_blk l) := by ring
        _ = δ_blk j * (∏ l ∈ (Finset.range N_blocks).erase j, (1 + δ_blk l)) * Ω_star := by
            rw [Finset.mul_prod_erase _ _ hj, ← hΩ_prod]
        _ ≤ δ_blk j * 2 * Ω_star :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_2 hδj_nn)
              (le_of_lt hΩ_star_pos)
        _ = δ_blk j * (2 * Ω_star) := by ring
    calc ∑ j ∈ Finset.range N_blocks,
          E_main j * (∏ l ∈ (Finset.range N_blocks).erase j, U_main l)
        ≤ ∑ j ∈ Finset.range N_blocks, δ_blk j * (2 * Ω_star) := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range N_blocks, δ_blk j) * (2 * Ω_star) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * target) * (2 * Ω_star) :=
          mul_le_mul_of_nonneg_right hsum_δ (by linarith only [hΩ_star_pos])
      _ = (4 * target) * Ω_star := by ring
      _ ≤ (ε / 4) * Ω_star :=
          mul_le_mul_of_nonneg_right (by linarith only [htarget_le_e]) (le_of_lt hΩ_star_pos)
  exact ⟨hΩ_star_pos, hU_prod_up, hU_prod_lo, hE_sum_up⟩

private lemma block_sieve_Q_tuple_bound
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (n : ℕ) (hn_pos : (0 : ℝ) < (n : ℝ)) (hlogn_pos : 0 < Real.log (n : ℝ))
    (M₀ : ℕ) (η η₀ : ℝ) (hη_pos : 0 < η) (hη_le : η ≤ η₀)
    (hη₀_bound : η₀ * (4 * (M₀ : ℝ) + 6) ≤ 1 / (4 * (Module.finrank ℚ K : ℝ)))
    (X C_X : ℝ) (hX_pos : 0 < X)
    (I_extra : Ideal (𝓞 K)) (hI_norm : (Ideal.absNorm I_extra : ℝ) ≤ X ^ C_X)
    (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hT3 : ∀ p ∈ T, 3 ≤ Ideal.absNorm p.asIdeal)
    (N_blocks : ℕ)
    (B : ℕ → Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
    (hBsub : ∀ j ∈ Finset.range N_blocks, B j ⊆ T)
    (hBdisj : Set.PairwiseDisjoint (↑(Finset.range N_blocks) : Set ℕ) B)
    (hBlog : ∀ j ∈ Finset.range N_blocks, ∀ p ∈ B j,
      Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log (n : ℝ)))
    (ℱ : ℕ → Finset (Finset (HeightOneSpectrum (𝓞 (realSubfield K)))))
    (hℱsub : ∀ j ∈ Finset.range N_blocks, ℱ j ⊆ (B j).powerset)
    (hℱcard : ∀ j ∈ Finset.range N_blocks, ∀ S ∈ ℱ j, S.card ≤ 2 * (M₀ + j) + 1)
    (g : (j : Finset.range N_blocks) → ℱ j.1) :
    ((Ideal.absNorm I_extra *
      ∏ p ∈ Finset.univ.biUnion (fun j : Finset.range N_blocks => (g j).1),
        Ideal.absNorm p.asIdeal : ℕ) : ℝ) ≤
      X ^ C_X * (n : ℝ) ^ ((1 : ℝ) / (4 * (Module.finrank ℚ K : ℝ))) := by
  set d : ℕ := Module.finrank ℚ K
  set Sg := Finset.univ.biUnion (fun j : Finset.range N_blocks => (g j).1)
  have hSg_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset.range N_blocks)) : Set _)
      (fun j : Finset.range N_blocks => (g j).1) := by
    intro j₁ _ j₂ _ hne
    have hdB := hBdisj j₁.2 j₂.2 (fun h => hne (Subtype.ext h))
    exact hdB.mono (Finset.mem_powerset.mp (hℱsub j₁.1 j₁.2 (g j₁).2))
      (Finset.mem_powerset.mp (hℱsub j₂.1 j₂.2 (g j₂).2))
  have hSg_pos : ∀ p ∈ Sg, (0 : ℝ) < (Ideal.absNorm p.asIdeal : ℝ) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    have hpT : p ∈ T := hBsub j.1 j.2 (Finset.mem_powerset.mp (hℱsub j.1 j.2 (g j).2) hpj)
    exact Nat.cast_pos.mpr (by have := hT3 p hpT; omega)
  have hblock_log : ∀ j : Finset.range N_blocks,
      ∑ p ∈ (g j).1, Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤
        ((2 * (M₀ + j.1) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j.1 * (η * Real.log (n : ℝ)) := by
    intro j
    have hsub : (g j).1 ⊆ B j.1 := Finset.mem_powerset.mp (hℱsub j.1 j.2 (g j).2)
    have h2pow : (2 : ℝ) ^ (-(j.1 : ℤ)) = (1 / 2 : ℝ) ^ j.1 := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    calc ∑ p ∈ (g j).1, Real.log (Ideal.absNorm p.asIdeal : ℝ)
        ≤ ∑ _p ∈ (g j).1, ((1 / 2 : ℝ) ^ j.1 * (η * Real.log (n : ℝ))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpB := hBlog j.1 j.2 p (hsub hp)
          rwa [h2pow] at hpB
      _ = ((g j).1.card : ℝ) * ((1 / 2 : ℝ) ^ j.1 * (η * Real.log (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (M₀ + j.1) + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ j.1 * (η * Real.log (n : ℝ))) := by
          have hcard_le : ((g j).1.card : ℝ) ≤ ((2 * (M₀ + j.1) + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (hℱcard j.1 j.2 (g j).1 (g j).2)
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((2 * (M₀ + j.1) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j.1 * (η * Real.log (n : ℝ)) := by
          ring
  have hsum_coeff : ∑ j ∈ Finset.range N_blocks,
      ((2 * (M₀ + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j ≤ 4 * (M₀ : ℝ) + 6 := by
    have hrew : ∑ j ∈ Finset.range N_blocks, ((2 * (M₀ + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j =
        (2 * (M₀ : ℝ) + 1) * (∑ j ∈ Finset.range N_blocks, (1 / 2 : ℝ) ^ j) +
        2 * (∑ j ∈ Finset.range N_blocks, (j : ℝ) * (1 / 2 : ℝ) ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hrew]
    have h1 : (2 * (M₀ : ℝ) + 1) * (∑ j ∈ Finset.range N_blocks, (1 / 2 : ℝ) ^ j) ≤
        (2 * (M₀ : ℝ) + 1) * 2 :=
      mul_le_mul_of_nonneg_left (sum_half_pow_le N_blocks) (by positivity)
    have h2 := sum_mul_half_pow_le N_blocks
    linarith only [h1, h2]
  have hlog_prod : Real.log (∏ p ∈ Sg, (Ideal.absNorm p.asIdeal : ℝ)) ≤
      (1 / (4 * (d : ℝ))) * Real.log (n : ℝ) := by
    rw [log_prod_pos Sg _ hSg_pos]
    dsimp only [Sg]
    rw [Finset.sum_biUnion hSg_disj]
    calc ∑ j : Finset.range N_blocks, ∑ p ∈ (g j).1, Real.log (Ideal.absNorm p.asIdeal : ℝ)
        ≤ ∑ j : Finset.range N_blocks,
            ((2 * (M₀ + j.1) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j.1 * (η * Real.log (n : ℝ)) :=
          Finset.sum_le_sum fun j _ => hblock_log j
      _ = ∑ j ∈ Finset.range N_blocks,
            ((2 * (M₀ + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j * (η * Real.log (n : ℝ)) :=
          Finset.sum_coe_sort (Finset.range N_blocks)
            (fun j => ((2 * (M₀ + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j * (η * Real.log (n : ℝ)))
      _ = (∑ j ∈ Finset.range N_blocks,
            ((2 * (M₀ + j) + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) * (η * Real.log (n : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * (M₀ : ℝ) + 6) * (η * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_coeff (mul_nonneg (le_of_lt hη_pos) (le_of_lt hlogn_pos))
      _ = (η * (4 * (M₀ : ℝ) + 6)) * Real.log (n : ℝ) := by ring
      _ ≤ (η₀ * (4 * (M₀ : ℝ) + 6)) * Real.log (n : ℝ) := by
          have h1 : η * (4 * (M₀ : ℝ) + 6) ≤ η₀ * (4 * (M₀ : ℝ) + 6) :=
            mul_le_mul_of_nonneg_right hη_le (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt hlogn_pos)
      _ ≤ (1 / (4 * (d : ℝ))) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hη₀_bound (le_of_lt hlogn_pos)
  have hprod_le : ∏ p ∈ Sg, (Ideal.absNorm p.asIdeal : ℝ) ≤
      (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ))) := by
    have hpos : 0 < ∏ p ∈ Sg, (Ideal.absNorm p.asIdeal : ℝ) := Finset.prod_pos hSg_pos
    rw [← Real.exp_log hpos, Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlog_prod)
  rw [Nat.cast_mul, Nat.cast_prod]
  exact mul_le_mul hI_norm hprod_le (Finset.prod_nonneg fun p hp => le_of_lt (hSg_pos p hp))
    (le_of_lt (Real.rpow_pos_of_pos hX_pos C_X))

private lemma block_sieve_error_budget
    (d n N_blocks : ℕ) (hd_pos : 0 < d) (hn2 : 2 ≤ n)
    (ε C_M C_X J η c_box X vol NI_inv Ω_star prod_u : ℝ)
    (hε : 0 < ε) (hCM : 1 ≤ C_M) (hCX : 1 ≤ C_X) (hJ : 1 ≤ J)
    (hη_pos : 0 < η) (hη1 : η ≤ 1) (hc_box : 0 < c_box)
    (hX2 : 2 ≤ X) (hXJ : X ≤ J * Real.sqrt (Real.log (2 * (n : ℝ))))
    (hvol_pos : 0 < vol) (hNI_inv_pos : 0 < NI_inv) (hΩ_star_pos : 0 < Ω_star)
    (hprod_u_nn : 0 ≤ prod_u)
    (hprod_u_le : prod_u ≤ (Real.log (2 * (n : ℝ))) ^ C_M)
    (hΩ_inv : Ω_star⁻¹ ≤ (Real.log (2 * (n : ℝ))) ^ C_M)
    (hN_blocks_eq : N_blocks = ⌈η * Real.log (n : ℝ) / Real.log 3⌉₊ + 2)
    (hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)))
    (hA_bound :
      max (J ^ (2 * C_X) / c_box)
          (((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4) * (2 / ε)) *
        (Real.log (2 * (n : ℝ))) ^ (2 * ⌈C_X⌉₊ + 2 * ⌈C_M⌉₊ + 1) ≤
        (n : ℝ) ^ (1 / (2 * (d : ℝ)))) :
    let B_min : ℝ := c_box * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let Q_max : ℝ := X ^ C_X * (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ)))
    Q_max ≤ B_min ∧
    ((N_blocks : ℝ) + 1) *
      (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * vol * NI_inv * prod_u) ≤
      (ε / 2) * (vol * NI_inv * Ω_star) := by
  intro B_min Q_max
  have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := by linarith only [hlog_ge1]
  have hJ_pos : 0 < J := by linarith only [hJ]
  have hX_pos : 0 < X := by linarith only [hX2]
  let K_X : ℕ := ⌈C_X⌉₊
  let K_M : ℕ := ⌈C_M⌉₊
  let K_exp : ℕ := 2 * K_X + 2 * K_M + 1
  let A_const : ℝ :=
    max (J ^ (2 * C_X) / c_box)
      (((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4) * (2 / ε))
  have hA_pos : 0 < A_const :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hJ_pos _) hc_box) (le_max_left _ _)
  have hBmin_pos : 0 < B_min := mul_pos hc_box (Real.rpow_pos_of_pos hn_pos _)
  have hQmax_pos : 0 < Q_max :=
    mul_pos (Real.rpow_pos_of_pos hX_pos C_X) (Real.rpow_pos_of_pos hn_pos _)
  have hX_le : X ≤ J * Real.log (2 * (n : ℝ)) := by
    have hsqrt : Real.sqrt (Real.log (2 * (n : ℝ))) ≤ Real.log (2 * (n : ℝ)) := by
      have hsq : Real.log (2 * (n : ℝ)) ≤ (Real.log (2 * (n : ℝ))) ^ 2 := by
        calc Real.log (2 * (n : ℝ))
            = 1 * Real.log (2 * (n : ℝ)) := (one_mul _).symm
          _ ≤ Real.log (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hlog_ge1 (le_of_lt hlog2n_pos)
          _ = (Real.log (2 * (n : ℝ))) ^ 2 := (sq _).symm
      calc Real.sqrt (Real.log (2 * (n : ℝ)))
          ≤ Real.sqrt ((Real.log (2 * (n : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.log (2 * (n : ℝ)) := Real.sqrt_sq (le_of_lt hlog2n_pos)
    calc X ≤ J * Real.sqrt (Real.log (2 * (n : ℝ))) := hXJ
      _ ≤ J * Real.log (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hJ_pos)
  have hX2CX_le : X ^ (2 * C_X) ≤ J ^ (2 * C_X) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X) := by
    calc X ^ (2 * C_X)
        ≤ (J * Real.log (2 * (n : ℝ))) ^ (2 * C_X) :=
          Real.rpow_le_rpow (le_of_lt hX_pos) hX_le (by linarith only [hCX])
      _ = J ^ (2 * C_X) * (Real.log (2 * (n : ℝ))) ^ (2 * C_X) :=
          Real.mul_rpow (le_of_lt hJ_pos) (le_of_lt hlog2n_pos)
      _ ≤ J ^ (2 * C_X) * (Real.log (2 * (n : ℝ))) ^ ((2 * K_X : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.rpow_pos_of_pos hJ_pos _))
          refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
          push_cast
          have hKX : C_X ≤ (K_X : ℝ) := Nat.le_ceil C_X
          linarith only [hKX]
      _ = J ^ (2 * C_X) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X) := by
          rw [Real.rpow_natCast]
  have hQmax_sq : Q_max ^ 2 = X ^ (2 * C_X) * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
    dsimp [Q_max]
    rw [mul_pow, ← Real.rpow_natCast (X ^ C_X), ← Real.rpow_mul (le_of_lt hX_pos),
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast
      rw [div_mul_eq_mul_div,
        div_eq_div_iff (mul_ne_zero (by norm_num) (ne_of_gt hdr_pos))
          (mul_ne_zero (by norm_num) (ne_of_gt hdr_pos))]
      ring
  have hQmax_sq_div : Q_max ^ 2 / B_min =
      (X ^ (2 * C_X) / c_box) * ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ := by
    rw [hQmax_sq]
    dsimp [B_min]
    have hsplit : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
        (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
      rw [← Real.rpow_add hn_pos]
      congr 1
      rw [← add_div,
        div_eq_div_iff (ne_of_gt hdr_pos) (mul_ne_zero (by norm_num) (ne_of_gt hdr_pos))]
      ring
    rw [hsplit]
    have h1 : (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    have h2 : c_box ≠ 0 := ne_of_gt hc_box
    rw [div_eq_iff (mul_ne_zero h2 (mul_ne_zero h1 h1))]
    calc X ^ (2 * C_X) * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))
        = X ^ (2 * C_X) * (c_box⁻¹ * c_box) * ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) *
            (((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))) := by
          rw [inv_mul_cancel₀ h2, inv_mul_cancel₀ h1, mul_one, mul_one]
      _ = X ^ (2 * C_X) / c_box * ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ *
            (c_box * ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))) := by
          rw [div_eq_mul_inv]; ring
  have hQmax_le_B : Q_max ≤ B_min := by
    have h1 : 1 ≤ Q_max := by
      have hX1 : 1 ≤ X ^ C_X := Real.one_le_rpow (by linarith only [hX2]) (by linarith only [hCX])
      have hn1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ))) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
      exact one_le_mul_of_one_le_of_one_le hX1 hn1
    have hQ2_div_le : Q_max ^ 2 / B_min ≤ 1 := by
      rw [hQmax_sq_div]
      have hlog_pow_le : (Real.log (2 * (n : ℝ))) ^ (2 * K_X) ≤ (Real.log (2 * (n : ℝ))) ^ K_exp :=
        pow_le_pow_right₀ hlog_ge1 (by dsimp [K_exp]; omega)
      have hnum : X ^ (2 * C_X) / c_box ≤ A_const * (Real.log (2 * (n : ℝ))) ^ K_exp := by
        calc X ^ (2 * C_X) / c_box
            ≤ (J ^ (2 * C_X) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X)) / c_box :=
              div_le_div_of_nonneg_right hX2CX_le (le_of_lt hc_box)
          _ = (J ^ (2 * C_X) / c_box) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X) := by ring
          _ ≤ A_const * (Real.log (2 * (n : ℝ))) ^ K_exp :=
              mul_le_mul (le_max_left _ _) hlog_pow_le (by positivity) (le_of_lt hA_pos)
      calc (X ^ (2 * C_X) / c_box) * ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹
          ≤ (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))) * ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ :=
            mul_le_mul_of_nonneg_right (le_trans hnum hA_bound) (by positivity)
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hn_pos _))
    have hQ2_le : Q_max ^ 2 ≤ B_min := (div_le_one hBmin_pos).mp hQ2_div_le
    have hQ_le_Q2 : Q_max ≤ Q_max ^ 2 := by
      calc Q_max = 1 * Q_max := (one_mul _).symm
        _ ≤ Q_max * Q_max := mul_le_mul_of_nonneg_right h1 (le_of_lt hQmax_pos)
        _ = Q_max ^ 2 := (sq _).symm
    exact le_trans hQ_le_Q2 hQ2_le
  have hN_blocks_bound : ((N_blocks : ℝ) + 1) ≤ (1 / Real.log 3 + 4) * Real.log (2 * (n : ℝ)) := by
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log hn_pos (by linarith only [hn_pos])
    have hηlog : η * Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
      calc η * Real.log (n : ℝ)
          ≤ 1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hη1 (le_of_lt hlogn_pos)
        _ = Real.log (n : ℝ) := one_mul _
        _ ≤ Real.log (2 * (n : ℝ)) := hlogn_le
    have hdiv_le : η * Real.log (n : ℝ) / Real.log 3 ≤ (1 / Real.log 3) * Real.log (2 * (n : ℝ)) := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hηlog (le_of_lt hlog3_pos)
    have hceil : (⌈η * Real.log (n : ℝ) / Real.log 3⌉₊ : ℝ) <
        η * Real.log (n : ℝ) / Real.log 3 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (le_of_lt hη_pos) (le_of_lt hlogn_pos))
        (le_of_lt hlog3_pos))
    rw [hN_blocks_eq]
    push_cast
    rw [add_mul]
    linarith only [hceil, hdiv_le, hlog_ge1]
  have hΩ_le : 1 ≤ (Real.log (2 * (n : ℝ))) ^ C_M * Ω_star := by
    have h1 := mul_le_mul_of_nonneg_right hΩ_inv (le_of_lt hΩ_star_pos)
    rwa [inv_mul_cancel₀ (ne_of_gt hΩ_star_pos)] at h1
  have hlogCM : (Real.log (2 * (n : ℝ))) ^ (2 * C_M) ≤ (Real.log (2 * (n : ℝ))) ^ (2 * K_M) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hlog_ge1 ?_
    push_cast
    have hKM : C_M ≤ (K_M : ℝ) := Nat.le_ceil C_M
    linarith only [hKM]
  have hcoeff : ((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min)) *
      ((Real.log (2 * (n : ℝ))) ^ C_M * (Real.log (2 * (n : ℝ))) ^ C_M) ≤ ε / 2 := by
    rw [hQmax_sq_div, ← Real.rpow_add hlog2n_pos]
    have h2CM : C_M + C_M = 2 * C_M := by ring
    rw [h2CM]
    have hA2 : (((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4) * (2 / ε)) ≤ A_const :=
      le_max_right _ _
    have hlog_combine :
        (Real.log (2 * (n : ℝ))) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X) *
          (Real.log (2 * (n : ℝ))) ^ (2 * K_M) = (Real.log (2 * (n : ℝ))) ^ K_exp := by
      dsimp [K_exp]
      rw [pow_succ, pow_add]
      ring
    have hpart1 :
        ((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (X ^ (2 * C_X) / c_box)) ≤
        ((1 / Real.log 3 + 4) * Real.log (2 * (n : ℝ))) *
          (((2 : ℝ) ^ d * (d : ℝ)) * ((J ^ (2 * C_X) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X)) / c_box)) :=
      mul_le_mul hN_blocks_bound
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hX2CX_le (le_of_lt hc_box)) (by positivity))
        (by positivity) (by positivity)
    have hstep :
        ((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (X ^ (2 * C_X) / c_box)) *
          (Real.log (2 * (n : ℝ))) ^ (2 * C_M) ≤
        (ε / 2) * (A_const * (Real.log (2 * (n : ℝ))) ^ K_exp) := by
      calc ((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (X ^ (2 * C_X) / c_box)) *
            (Real.log (2 * (n : ℝ))) ^ (2 * C_M)
          ≤ ((1 / Real.log 3 + 4) * Real.log (2 * (n : ℝ))) *
            (((2 : ℝ) ^ d * (d : ℝ)) * ((J ^ (2 * C_X) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X)) / c_box)) *
            (Real.log (2 * (n : ℝ))) ^ (2 * K_M) :=
            mul_le_mul hpart1 hlogCM (by positivity) (by positivity)
        _ = (((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4)) *
            ((Real.log (2 * (n : ℝ))) * (Real.log (2 * (n : ℝ))) ^ (2 * K_X) *
              (Real.log (2 * (n : ℝ))) ^ (2 * K_M)) := by ring
        _ = (ε / 2) * ((((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4) * (2 / ε)) *
            (Real.log (2 * (n : ℝ))) ^ K_exp) := by
            rw [hlog_combine]
            have hεne : ε ≠ 0 := ne_of_gt hε
            have hcancel : (ε / 2) * (2 / ε) = 1 := by
              rw [div_mul_div_comm, mul_comm ε 2, div_self (mul_ne_zero (by norm_num) hεne)]
            calc (((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4)) *
                  (Real.log (2 * (n : ℝ))) ^ K_exp
                = ((ε / 2) * (2 / ε)) *
                  (((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4)) *
                  (Real.log (2 * (n : ℝ))) ^ K_exp := by rw [hcancel, one_mul]
              _ = (ε / 2) * ((((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4) * (2 / ε)) *
                  (Real.log (2 * (n : ℝ))) ^ K_exp) := by ring
        _ ≤ (ε / 2) * (A_const * (Real.log (2 * (n : ℝ))) ^ K_exp) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hA2 (by positivity))
              (by linarith only [hε])
    calc ((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * ((X ^ (2 * C_X) / c_box) *
          ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹)) * (Real.log (2 * (n : ℝ))) ^ (2 * C_M)
        = (((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (X ^ (2 * C_X) / c_box)) *
            (Real.log (2 * (n : ℝ))) ^ (2 * C_M)) * ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ := by ring
      _ ≤ ((ε / 2) * (A_const * (Real.log (2 * (n : ℝ))) ^ K_exp)) *
            ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ ≤ ((ε / 2) * (n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ)))) *
            ((n : ℝ) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA_bound (by linarith only [hε]))
            (by positivity)
      _ = ε / 2 := by
          rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hn_pos _)), mul_one]
  have hprod_nonneg : 0 ≤ ((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min)) *
      vol * NI_inv := by positivity
  have hmain_pos : 0 < vol * NI_inv * Ω_star := mul_pos (mul_pos hvol_pos hNI_inv_pos) hΩ_star_pos
  refine ⟨hQmax_le_B, ?_⟩
  calc ((N_blocks : ℝ) + 1) *
        (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) * vol * NI_inv * prod_u)
      = (((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min)) *
          vol * NI_inv) * prod_u * 1 := by ring
    _ ≤ (((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min)) *
          vol * NI_inv) * ((Real.log (2 * (n : ℝ))) ^ C_M) *
          ((Real.log (2 * (n : ℝ))) ^ C_M * Ω_star) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hprod_u_le hprod_nonneg)
          hΩ_le
          zero_le_one
          (mul_nonneg hprod_nonneg (by positivity))
    _ = (((N_blocks : ℝ) + 1) * (((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min)) *
          ((Real.log (2 * (n : ℝ))) ^ C_M * (Real.log (2 * (n : ℝ))) ^ C_M)) *
          (vol * NI_inv * Ω_star) := by ring
    _ ≤ (ε / 2) * (vol * NI_inv * Ω_star) :=
        mul_le_mul_of_nonneg_right hcoeff (le_of_lt hmain_pos)

/-- Block inclusion–exclusion sieve on any axis-aligned `intBox a L` of `𝒪_K` with side lengths
`≥ c_box * B` (`B = n^{1/d}`), avoiding 1 or 2 residues at every split prime `p ∈ T` (of norm `≤ n^η`)
with an optional coprime congruence modulo `I_extra` of norm `≤ X^{C_X}`. -/
theorem block_sieve_intBox_OK
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K) (hnr : Nonreal K)
    (ε C_M C_X J : ℝ) (hε : 0 < ε) (hCM : 1 ≤ C_M) (hCX : 1 ≤ C_X) (hJ : 1 ≤ J) :
    ∃ (M₀ : ℕ) (η₀ : ℝ), 0 < η₀ ∧
      η₀ * (4 * (M₀ : ℝ) + 6) ≤ 1 / (4 * (Module.finrank ℚ K : ℝ)) ∧
      ∀ (η c_box : ℝ), 0 < η → η ≤ η₀ → 0 < c_box →
      ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ (n : ℕ), n₀ ≤ n →
        ∀ (X : ℝ), 2 ≤ X → X ≤ J * Real.sqrt (Real.log (2 * n)) →
        ∀ (a : Fin (Module.finrank ℚ K) → ℤ) (L : Fin (Module.finrank ℚ K) → ℕ),
          (∀ i, c_box * (n : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ (L i : ℝ)) →
        ∀ (T : Finset (HeightOneSpectrum (𝓞 (realSubfield K))))
          (side₁ side₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → Bool)
          (r₁ r₂ : HeightOneSpectrum (𝓞 (realSubfield K)) → 𝓞 K)
          (I_extra : Ideal (𝓞 K)) (x₀ : 𝓞 K),
          (∀ p ∈ T, IsSplitPrime (realSubfield K) K p ∧
            3 ≤ Ideal.absNorm p.asIdeal ∧
            (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η) →
          (∀ j : ℕ,
            ∑ p ∈ T.filter (fun p =>
              (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log n) < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
              Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log n)),
              (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ) ≤ C_M) →
          (∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) ≤ (Real.log (2 * n)) ^ C_M) →
          ((∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)))⁻¹ ≤
            (Real.log (2 * n)) ^ C_M) →
          I_extra ≠ ⊥ →
          (Ideal.absNorm I_extra : ℝ) ≤ X ^ C_X →
          (∀ p ∈ T, IsCoprime I_extra (p.asIdeal.map (algebraMap (𝓞 (realSubfield K)) (𝓞 K)))) →
          (let vol : ℝ := ∏ i : Fin (Module.finrank ℚ K), (L i : ℝ)
           let Ω_star : ℝ := ∏ p ∈ T, (1 - localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p))
           let main : ℝ := vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * Ω_star
           let surv := (intBox a L).filter (fun v =>
             (boxElemOK K v - x₀) ∈ I_extra ∧
             ∀ p ∈ T, ¬ localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v))
           |(surv.card : ℝ) - main| ≤ ε * main) := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  have hdr_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  rcases exists_M0_sieve C_M ε hCM hε with ⟨M₀, hM₀⟩
  let η₀ : ℝ := 1 / (4 * (d : ℝ) * (4 * (M₀ : ℝ) + 6))
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; positivity
  have hη₀_bound : η₀ * (4 * (M₀ : ℝ) + 6) ≤ 1 / (4 * (d : ℝ)) := by
    dsimp [η₀]
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  have hη₀_le_one : η₀ ≤ 1 := by
    dsimp [η₀]
    rw [div_le_one (by positivity)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hM0_nn : (0 : ℝ) ≤ (M₀ : ℝ) := Nat.cast_nonneg M₀
    nlinarith only [hd1, hM0_nn]
  refine ⟨M₀, η₀, hη₀_pos, hη₀_bound, fun η c_box hη_pos hη_le hc_box => ?_⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hJ_pos : 0 < J := by linarith only [hJ]
  let A_const : ℝ :=
    max (J ^ (2 * C_X) / c_box)
      (((2 : ℝ) ^ d * (d : ℝ) / c_box) * J ^ (2 * C_X) * (1 / Real.log 3 + 4) * (2 / ε))
  have hA_pos : 0 < A_const :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hJ_pos _) hc_box) (le_max_left _ _)
  rcases exists_nat_const_mul_log_pow_le_rpow A_const (1 / (2 * (d : ℝ))) hA_pos
    (by positivity) (2 * ⌈C_X⌉₊ + 2 * ⌈C_M⌉₊ + 1) with ⟨n₀, hn₀2, hn₀⟩
  refine ⟨n₀, hn₀2, fun n hn X hX2 hXJ a L hL T side₁ side₂ r₁ r₂ I_extra x₀
    hT hblock hprod_up hΩ_inv hI0 hI_norm hIcop => ?_⟩
  intro vol Ω_star main surv
  have hX_pos : 0 < X := by linarith only [hX2]
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := (hn₀ n hn).1
  have hA_bound : A_const * (Real.log (2 * (n : ℝ))) ^ (2 * ⌈C_X⌉₊ + 2 * ⌈C_M⌉₊ + 1) ≤
      (n : ℝ) ^ (1 / (2 * (d : ℝ))) := (hn₀ n hn).2
  have hn2 : 2 ≤ n := le_trans hn₀2 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let u : HeightOneSpectrum (𝓞 (realSubfield K)) → ℝ :=
    fun p => localBadProb K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p)
  let bad : HeightOneSpectrum (𝓞 (realSubfield K)) → (Fin d → ℤ) → Prop :=
    fun p v => localBadAt K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (boxElemOK K v)
  -- Dyadic blocks B j for j ∈ range N_blocks
  let N_blocks : ℕ := ⌈η * Real.log (n : ℝ) / Real.log 3⌉₊ + 2
  let B : ℕ → Finset (HeightOneSpectrum (𝓞 (realSubfield K))) := fun j =>
    T.filter (fun p =>
      (2 : ℝ) ^ (-(j : ℤ) - 1) * (η * Real.log (n : ℝ)) < Real.log (Ideal.absNorm p.asIdeal : ℝ) ∧
      Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log (n : ℝ)))
  have hBsub : ∀ j ∈ Finset.range N_blocks, B j ⊆ T := fun j _ => Finset.filter_subset _ _
  have hBdisj : Set.PairwiseDisjoint (↑(Finset.range N_blocks) : Set ℕ) B := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hηL_pos : 0 < η * Real.log (n : ℝ) := mul_pos hη_pos hlogn_pos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : -(j₂ : ℤ) ≤ -(j₁ : ℤ) - 1 := by omega
      have hpow : (2 : ℝ) ^ (-(j₂ : ℤ)) ≤ (2 : ℝ) ^ (-(j₁ : ℤ) - 1) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hηL_pos)
      linarith only [h1.1, h2.2, hmul]
    · have hle : -(j₁ : ℤ) ≤ -(j₂ : ℤ) - 1 := by omega
      have hpow : (2 : ℝ) ^ (-(j₁ : ℤ)) ≤ (2 : ℝ) ^ (-(j₂ : ℤ) - 1) :=
        zpow_le_zpow_right₀ (by norm_num) hle
      have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt hηL_pos)
      linarith only [h1.2, h2.1, hmul]
  have hT_eq_biUnion : T = (Finset.range N_blocks).biUnion B := by
    ext p
    constructor
    · intro hpT
      have h3 : (3 : ℝ) ≤ (Ideal.absNorm p.asIdeal : ℝ) := by exact_mod_cast (hT p hpT).2.1
      have hle_nη : (Ideal.absNorm p.asIdeal : ℝ) ≤ (n : ℝ) ^ η := (hT p hpT).2.2
      have hlog_hi : Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ η * Real.log (n : ℝ) := by
        have := Real.log_le_log (by linarith only [h3]) hle_nη
        rwa [Real.log_rpow hn_pos] at this
      have hlog_lo : (2 : ℝ) ^ (-(N_blocks : ℤ)) * (η * Real.log (n : ℝ)) <
          Real.log (Ideal.absNorm p.asIdeal : ℝ) := by
        have hNlt : (N_blocks : ℝ) < (2 : ℝ) ^ N_blocks := by
          exact_mod_cast (Nat.lt_two_pow_self : N_blocks < 2 ^ N_blocks)
        have hceil : η * Real.log (n : ℝ) / Real.log 3 < (N_blocks : ℝ) := by
          have := Nat.le_ceil (η * Real.log (n : ℝ) / Real.log 3)
          dsimp [N_blocks]; push_cast; linarith only [this]
        have hlt2 : η * Real.log (n : ℝ) / Real.log 3 < (2 : ℝ) ^ N_blocks := lt_trans hceil hNlt
        have hlt3 : η * Real.log (n : ℝ) < (2 : ℝ) ^ N_blocks * Real.log 3 :=
          (div_lt_iff₀ hlog3_pos).mp hlt2
        have hlog3_le : Real.log 3 ≤ Real.log (Ideal.absNorm p.asIdeal : ℝ) :=
          Real.log_le_log (by norm_num) h3
        have hlt4 : (2 : ℝ) ^ (-(N_blocks : ℤ)) * (η * Real.log (n : ℝ)) < Real.log 3 := by
          rw [zpow_neg, zpow_natCast, inv_mul_lt_iff₀ (by positivity)]
          exact hlt3
        exact lt_of_lt_of_le hlt4 hlog3_le
      rcases exists_dyadic_block hlog_lo hlog_hi with ⟨j, hjN, h1, h2⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjN, Finset.mem_filter.mpr ⟨hpT, h1, h2⟩⟩
    · intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hpB⟩
      exact hBsub j hj hpB
  -- Main term bounds from helper
  let U_main : ℕ → ℝ := fun j =>
    ∑ S ∈ (B j).powerset.filter (fun S => S.card ≤ 2 * (M₀ + j)),
      (-1 : ℝ) ^ S.card * (∏ p ∈ S, u p)
  let E_main : ℕ → ℝ := fun j =>
    ∑ S ∈ (B j).powerset.filter (fun S => S.card = 2 * (M₀ + j) + 1),
      ∏ p ∈ S, u p
  have hmain_bds := block_sieve_main_term_bounds K hconj T side₁ side₂ r₁ r₂
    (fun p hp => (hT p hp).2.1) ε C_M hε M₀ hM₀ N_blocks B hBsub hBdisj hT_eq_biUnion
    (fun j _ => hblock j)
  have hΩ_star_pos : 0 < Ω_star := hmain_bds.1
  have hU_prod_up : ∏ j ∈ Finset.range N_blocks, U_main j ≤ (1 + ε / 2) * Ω_star := hmain_bds.2.1
  have hU_prod_lo : (1 - ε / 8) * Ω_star ≤ ∏ j ∈ Finset.range N_blocks, U_main j := hmain_bds.2.2.1
  have hE_sum_up : ∑ j ∈ Finset.range N_blocks,
      E_main j * (∏ l ∈ (Finset.range N_blocks).erase j, U_main l) ≤ (ε / 4) * Ω_star := hmain_bds.2.2.2
  have hvol_pos : 0 < vol := by
    refine Finset.prod_pos fun i _ => ?_
    exact lt_of_lt_of_le (mul_pos hc_box (Real.rpow_pos_of_pos hn_pos _)) (hL i)
  have hNI_pos : (0 : ℝ) < (Ideal.absNorm I_extra : ℝ) :=
    Nat.cast_pos.mpr (absNorm_pos_of_ne_bot hI0)
  have hmain_pos : 0 < main := mul_pos (mul_pos hvol_pos (inv_pos.mpr hNI_pos)) hΩ_star_pos
  -- Error budget from helper
  let B_min : ℝ := c_box * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hBmin_pos : 0 < B_min := mul_pos hc_box (Real.rpow_pos_of_pos hn_pos _)
  let Q_max : ℝ := X ^ C_X * (n : ℝ) ^ ((1 : ℝ) / (4 * (d : ℝ)))
  have hu_bounds : ∀ p ∈ T, 0 ≤ u p ∧ u p ≤ 2 / (Ideal.absNorm p.asIdeal : ℝ) := by
    intro p hp
    have hb := localBadProb_bounds K hconj p (side₁ p) (side₂ p) (r₁ p) (r₂ p) (hT p hp).2.1
    exact ⟨hb.2.2.1, hb.2.1⟩
  have hprod_u_nn : 0 ≤ ∏ p ∈ T, (1 + u p) :=
    Finset.prod_nonneg fun p hp => by linarith only [(hu_bounds p hp).1]
  have hprod_u_le : ∏ p ∈ T, (1 + u p) ≤ (Real.log (2 * (n : ℝ))) ^ C_M := by
    calc ∏ p ∈ T, (1 + u p)
        ≤ ∏ p ∈ T, (1 + (2 : ℝ) / (Ideal.absNorm p.asIdeal : ℝ)) :=
          prod_le_prod_nn T _ _ (fun p hp => by linarith only [(hu_bounds p hp).1])
            (fun p hp => by linarith only [(hu_bounds p hp).2])
      _ ≤ (Real.log (2 * (n : ℝ))) ^ C_M := hprod_up
  have hbudget := block_sieve_error_budget d n N_blocks hd_pos hn2
    ε C_M C_X J η c_box X vol (Ideal.absNorm I_extra : ℝ)⁻¹ Ω_star (∏ p ∈ T, (1 + u p))
    hε hCM hCX hJ hη_pos (le_trans hη_le hη₀_le_one) hc_box hX2 hXJ
    hvol_pos (inv_pos.mpr hNI_pos) hΩ_star_pos hprod_u_nn hprod_u_le hΩ_inv
    rfl hlog_ge1 hA_bound
  have hQmax_le_B : Q_max ≤ B_min := hbudget.1
  let err_one : ℝ :=
    ((2 : ℝ) ^ d * (d : ℝ)) * (Q_max ^ 2 / B_min) *
      vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * ∏ p ∈ T, (1 + u p)
  have herr_tot : ((N_blocks : ℝ) + 1) * err_one ≤ (ε / 2) * main := hbudget.2
  have hBlog : ∀ j ∈ Finset.range N_blocks, ∀ p ∈ B j,
      Real.log (Ideal.absNorm p.asIdeal : ℝ) ≤ (2 : ℝ) ^ (-(j : ℤ)) * (η * Real.log (n : ℝ)) :=
    fun j _ p hp => (Finset.mem_filter.mp hp).2.2
  -- Pointwise block Bonferroni sandwich summed over intBox a L
  let f_pt : ℕ → (Fin d → ℤ) → ℝ := fun j v =>
    if ∀ p ∈ B j, ¬ bad p v then (1 : ℝ) else 0
  let U_pt : ℕ → (Fin d → ℤ) → ℝ := fun j v =>
    ∑ S ∈ (B j).powerset.filter (fun S => S.card ≤ 2 * (M₀ + j)),
      (-1 : ℝ) ^ S.card * (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0)
  let E_pt : ℕ → (Fin d → ℤ) → ℝ := fun j v =>
    ∑ S ∈ (B j).powerset.filter (fun S => S.card = 2 * (M₀ + j) + 1),
      (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0)
  have hsurv_eq : (surv.card : ℝ) =
      ∑ v ∈ intBox a L,
        (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.range N_blocks, f_pt j v := by
    have hpt : ∀ v : Fin d → ℤ,
        (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
          ∏ j ∈ Finset.range N_blocks, f_pt j v =
        if (boxElemOK K v - x₀) ∈ I_extra ∧ ∀ p ∈ T, ¬ bad p v then (1 : ℝ) else 0 := by
      intro v
      have hprod : ∏ j ∈ Finset.range N_blocks, f_pt j v =
          if ∀ p ∈ T, ¬ bad p v then (1 : ℝ) else 0 := by
        by_cases h : ∀ p ∈ T, ¬ bad p v
        · rw [if_pos h]
          exact Finset.prod_eq_one fun j hj => if_pos (fun p hp => h p (hBsub j hj hp))
        · rw [if_neg h]
          push_neg at h
          rcases h with ⟨p, hpT, hbp⟩
          rw [hT_eq_biUnion] at hpT
          rcases Finset.mem_biUnion.mp hpT with ⟨j, hj, hpB⟩
          refine Finset.prod_eq_zero hj ?_
          exact if_neg (fun hall => hall p hpB hbp)
      rw [hprod]
      by_cases h1 : (boxElemOK K v - x₀) ∈ I_extra <;>
        by_cases h2 : ∀ p ∈ T, ¬ bad p v <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun v _ => hpt v, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpt_sand : ∀ v : Fin d → ℤ,
      (∏ j ∈ Finset.range N_blocks, U_pt j v) -
        ∑ j ∈ Finset.range N_blocks,
          E_pt j v * (∏ l ∈ (Finset.range N_blocks).erase j, U_pt l v) ≤
      ∏ j ∈ Finset.range N_blocks, f_pt j v ∧
      ∏ j ∈ Finset.range N_blocks, f_pt j v ≤ ∏ j ∈ Finset.range N_blocks, U_pt j v := by
    intro v
    refine block_bonferroni_prod_bounds (Finset.range N_blocks)
      (fun j => f_pt j v) (fun j => U_pt j v) (fun j => E_pt j v)
      (fun j _ => by dsimp [f_pt]; split_ifs <;> norm_num)
      (fun j _ => (bonferroni_even_bounds (B j) (fun p => bad p v) (M₀ + j)).1)
      (fun j _ => Finset.sum_nonneg fun S _ => by split_ifs <;> norm_num)
      (fun j _ => (bonferroni_even_bounds (B j) (fun p => bad p v) (M₀ + j)).2.1)
      (fun j _ => (bonferroni_even_bounds (B j) (fun p => bad p v) (M₀ + j)).2.2)
  set U_sum : ℝ := ∑ v ∈ intBox a L,
    (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
      ∏ j ∈ Finset.range N_blocks, U_pt j v
  set E_sum : ℕ → ℝ := fun j => ∑ v ∈ intBox a L,
    (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
      (E_pt j v * ∏ l ∈ (Finset.range N_blocks).erase j, U_pt l v)
  have hsurv_le : (surv.card : ℝ) ≤ U_sum := by
    rw [hsurv_eq]
    refine Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_left (hpt_sand v).2 (by split_ifs <;> norm_num)
  have hsurv_ge : U_sum - ∑ j ∈ Finset.range N_blocks, E_sum j ≤ (surv.card : ℝ) := by
    rw [hsurv_eq]
    have hrew : U_sum - ∑ j ∈ Finset.range N_blocks, E_sum j =
        ∑ v ∈ intBox a L,
          (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
          ((∏ j ∈ Finset.range N_blocks, U_pt j v) -
            ∑ j ∈ Finset.range N_blocks,
              E_pt j v * (∏ l ∈ (Finset.range N_blocks).erase j, U_pt l v)) := by
      dsimp only [U_sum, E_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, mul_sub]
    rw [hrew]
    refine Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_left (hpt_sand v).1 (by split_ifs <;> norm_num)
  -- Apply block_prod_sieve_error to U_sum and each E_sum j
  have herr_one_nn : 0 ≤ err_one :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (le_of_lt hvol_pos)) (le_of_lt (inv_pos.mpr hNI_pos))) hprod_u_nn
  have hU_err : |U_sum - vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
      ∏ j ∈ Finset.range N_blocks, U_main j| ≤ err_one := by
    let ℱ_U := fun j => (B j).powerset.filter (fun S => S.card ≤ 2 * (M₀ + j))
    have hℱ_sub : ∀ j ∈ Finset.range N_blocks, ℱ_U j ⊆ (B j).powerset :=
      fun j _ => Finset.filter_subset _ _
    have hℱ_card : ∀ j ∈ Finset.range N_blocks, ∀ S ∈ ℱ_U j, S.card ≤ 2 * (M₀ + j) + 1 :=
      fun j _ S hS => le_trans (Finset.mem_filter.mp hS).2 (Nat.le_succ _)
    exact block_prod_sieve_error K hconj hnr a L T side₁ side₂ r₁ r₂ I_extra hI0 x₀
      (fun p hp => (hT p hp).1) (fun p hp => (hT p hp).2.1) hIcop
      N_blocks B hBsub hBdisj ℱ_U hℱ_sub (fun _ S => (-1 : ℝ) ^ S.card)
      (fun _ _ S _ => by simp)
      B_min Q_max hBmin_pos hL hQmax_le_B
      (fun g => block_sieve_Q_tuple_bound K n hn_pos hlogn_pos M₀ η η₀ hη_pos hη_le hη₀_bound
        X C_X hX_pos I_extra hI_norm T (fun p hp => (hT p hp).2.1) N_blocks B hBsub hBdisj hBlog
        ℱ_U hℱ_sub hℱ_card g)
  have hE_err : ∀ j ∈ Finset.range N_blocks,
      |E_sum j - vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        (E_main j * ∏ l ∈ (Finset.range N_blocks).erase j, U_main l)| ≤ err_one := by
    intro j hj
    let ℱ_E : ℕ → Finset (Finset (HeightOneSpectrum (𝓞 (realSubfield K)))) := fun i =>
      if i = j then (B i).powerset.filter (fun S => S.card = 2 * (M₀ + i) + 1)
      else (B i).powerset.filter (fun S => S.card ≤ 2 * (M₀ + i))
    let w_E : ℕ → Finset (HeightOneSpectrum (𝓞 (realSubfield K))) → ℝ := fun i S =>
      if i = j then 1 else (-1 : ℝ) ^ S.card
    have hℱ_sub : ∀ i ∈ Finset.range N_blocks, ℱ_E i ⊆ (B i).powerset := by
      intro i _; dsimp [ℱ_E]; split_ifs <;> exact Finset.filter_subset _ _
    have hℱ_card : ∀ i ∈ Finset.range N_blocks, ∀ S ∈ ℱ_E i, S.card ≤ 2 * (M₀ + i) + 1 := by
      intro i _ S hS; dsimp [ℱ_E] at hS; split_ifs at hS
      · exact le_of_eq (Finset.mem_filter.mp hS).2
      · exact le_trans (Finset.mem_filter.mp hS).2 (Nat.le_succ _)
    have hw_E : ∀ i ∈ Finset.range N_blocks, ∀ S ∈ ℱ_E i, |w_E i S| ≤ 1 := by
      intro i _ S _; dsimp [w_E]; split_ifs <;> simp
    have hE_act : E_sum j = ∑ v ∈ intBox a L,
        (if (boxElemOK K v - x₀) ∈ I_extra then (1 : ℝ) else 0) *
        ∏ i ∈ Finset.range N_blocks,
          ∑ S ∈ ℱ_E i, w_E i S * (if ∀ p ∈ S, bad p v then (1 : ℝ) else 0) := by
      dsimp only [E_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      rw [← Finset.mul_prod_erase (Finset.range N_blocks) _ hj]
      congr 1
      · dsimp only [E_pt, ℱ_E, w_E]
        rw [if_pos rfl]
        refine Finset.sum_congr rfl fun S _ => by rw [if_pos rfl, one_mul]
      · refine Finset.prod_congr rfl fun l hl => ?_
        have hne : l ≠ j := Finset.ne_of_mem_erase hl
        dsimp only [U_pt, ℱ_E, w_E]
        rw [if_neg hne]
        refine Finset.sum_congr rfl fun S _ => by rw [if_neg hne]
    have hE_exp : vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        (E_main j * ∏ l ∈ (Finset.range N_blocks).erase j, U_main l) =
        vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        ∏ i ∈ Finset.range N_blocks, ∑ S ∈ ℱ_E i, w_E i S * (∏ p ∈ S, u p) := by
      congr 1
      rw [← Finset.mul_prod_erase (Finset.range N_blocks) _ hj]
      congr 1
      · dsimp only [E_main, ℱ_E, w_E]
        rw [if_pos rfl]
        refine Finset.sum_congr rfl fun S _ => by rw [if_pos rfl, one_mul]
      · refine Finset.prod_congr rfl fun l hl => ?_
        have hne : l ≠ j := Finset.ne_of_mem_erase hl
        dsimp only [U_main, ℱ_E, w_E]
        rw [if_neg hne]
        refine Finset.sum_congr rfl fun S _ => by rw [if_neg hne]
    rw [hE_act, hE_exp]
    exact block_prod_sieve_error K hconj hnr a L T side₁ side₂ r₁ r₂ I_extra hI0 x₀
      (fun p hp => (hT p hp).1) (fun p hp => (hT p hp).2.1) hIcop
      N_blocks B hBsub hBdisj ℱ_E hℱ_sub w_E hw_E
      B_min Q_max hBmin_pos hL hQmax_le_B
      (fun g => block_sieve_Q_tuple_bound K n hn_pos hlogn_pos M₀ η η₀ hη_pos hη_le hη₀_bound
        X C_X hX_pos I_extra hI_norm T (fun p hp => (hT p hp).2.1) N_blocks B hBsub hBdisj hBlog
        ℱ_E hℱ_sub hℱ_card g)
  -- Final assembly
  have hεmain : 0 < ε * main := mul_pos hε hmain_pos
  have herr_one_le : err_one ≤ (ε / 2) * main := by
    have h1 : 1 ≤ (N_blocks : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) N_blocks]
    calc err_one = 1 * err_one := (one_mul _).symm
      _ ≤ ((N_blocks : ℝ) + 1) * err_one := mul_le_mul_of_nonneg_right h1 herr_one_nn
      _ ≤ (ε / 2) * main := herr_tot
  have hup_final : (surv.card : ℝ) - main ≤ ε * main := by
    have h1 : U_sum ≤ vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        (∏ j ∈ Finset.range N_blocks, U_main j) + err_one := by
      linarith only [(abs_le.mp hU_err).2]
    have h2 : vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        (∏ j ∈ Finset.range N_blocks, U_main j) ≤ (1 + ε / 2) * main := by
      calc vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * (∏ j ∈ Finset.range N_blocks, U_main j)
          ≤ vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * ((1 + ε / 2) * Ω_star) :=
            mul_le_mul_of_nonneg_left hU_prod_up
              (mul_nonneg (le_of_lt hvol_pos) (le_of_lt (inv_pos.mpr hNI_pos)))
        _ = (1 + ε / 2) * main := by dsimp only [main]; ring
    have hmul : (1 + ε / 2) * main = main + (ε / 2) * main := by ring
    have hsum : (ε / 2) * main + (ε / 2) * main = ε * main := by ring
    linarith only [hsurv_le, h1, h2, herr_one_le, hmul, hsum]
  have hlo_final : -(ε * main) ≤ (surv.card : ℝ) - main := by
    have h1 : vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        (∏ j ∈ Finset.range N_blocks, U_main j) - err_one ≤ U_sum := by
      linarith only [(abs_le.mp hU_err).1]
    have h2 : ∑ j ∈ Finset.range N_blocks, E_sum j ≤
        vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
          (∑ j ∈ Finset.range N_blocks,
            E_main j * ∏ l ∈ (Finset.range N_blocks).erase j, U_main l) +
        (N_blocks : ℝ) * err_one := by
      calc ∑ j ∈ Finset.range N_blocks, E_sum j
          ≤ ∑ j ∈ Finset.range N_blocks,
              (vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
                (E_main j * ∏ l ∈ (Finset.range N_blocks).erase j, U_main l) + err_one) :=
            Finset.sum_le_sum fun j hj => by linarith only [(abs_le.mp (hE_err j hj)).2]
        _ = vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
              (∑ j ∈ Finset.range N_blocks,
                E_main j * ∏ l ∈ (Finset.range N_blocks).erase j, U_main l) +
            (N_blocks : ℝ) * err_one := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : (1 - ε / 8) * main ≤
        vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * (∏ j ∈ Finset.range N_blocks, U_main j) := by
      calc (1 - ε / 8) * main
          = vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * ((1 - ε / 8) * Ω_star) := by
            dsimp only [main]; ring
        _ ≤ vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * (∏ j ∈ Finset.range N_blocks, U_main j) :=
            mul_le_mul_of_nonneg_left hU_prod_lo
              (mul_nonneg (le_of_lt hvol_pos) (le_of_lt (inv_pos.mpr hNI_pos)))
    have h4 : vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
        (∑ j ∈ Finset.range N_blocks,
          E_main j * ∏ l ∈ (Finset.range N_blocks).erase j, U_main l) ≤ (ε / 4) * main := by
      calc vol * (Ideal.absNorm I_extra : ℝ)⁻¹ *
            (∑ j ∈ Finset.range N_blocks,
              E_main j * ∏ l ∈ (Finset.range N_blocks).erase j, U_main l)
          ≤ vol * (Ideal.absNorm I_extra : ℝ)⁻¹ * ((ε / 4) * Ω_star) :=
            mul_le_mul_of_nonneg_left hE_sum_up
              (mul_nonneg (le_of_lt hvol_pos) (le_of_lt (inv_pos.mpr hNI_pos)))
        _ = (ε / 4) * main := by dsimp only [main]; ring
    have h5 : err_one + (N_blocks : ℝ) * err_one = ((N_blocks : ℝ) + 1) * err_one := by ring
    have h3' : (1 - ε / 8) * main = main - (ε / 8) * main := by ring
    have hεsum : (ε / 8) * main + (ε / 4) * main + (ε / 2) * main ≤ ε * main := by
      have : (ε / 8) * main + (ε / 4) * main + (ε / 2) * main = (7 / 8) * (ε * main) := by ring
      linarith only [this, hεmain]
    linarith only [hsurv_ge, h1, h2, h3, h3', h4, h5, herr_tot, hεsum]
  exact abs_le.mpr ⟨hlo_final, hup_final⟩

/-- Step 2 Cauchy–Schwarz deduction: if `f ≥ 0` on `𝒜` has mean `≥ (1 - ε) Ω` and
mean square `≤ (1 + ε)(1 + ε') Ω²`, and `U ⊆ 𝒜` has density `≥ c_U`, then for small `ε, ε'`
we have `∑_{x ∈ U} f(x) ≥ |U| Ω / 2`. -/
theorem cauchy_schwarz_survivors {α : Type*} [DecidableEq α]
    (𝒜 U : Finset α) (hUA : U ⊆ 𝒜) (hA : 𝒜.Nonempty) (f : α → ℝ)
    (Ω c_U ε ε' : ℝ) (hΩ : 0 < Ω) (hcU : 0 < c_U) (hε : 0 < ε) (hε' : 0 < ε')
    (hden : c_U * (𝒜.card : ℝ) ≤ (U.card : ℝ))
    (hsmall : 3 * ε + (1 + ε) * ε' ≤ c_U / 4)
    (hmean : (1 - ε) * (𝒜.card : ℝ) * Ω ≤ ∑ x ∈ 𝒜, f x)
    (hmsq : ∑ x ∈ 𝒜, (f x) ^ 2 ≤ (1 + ε) * (1 + ε') * (𝒜.card : ℝ) * Ω ^ 2) :
    (U.card : ℝ) * Ω / 2 ≤ ∑ x ∈ U, f x := by
  have hexp : ∑ x ∈ 𝒜, (f x - Ω) ^ 2 =
      (∑ x ∈ 𝒜, (f x) ^ 2) - 2 * Ω * (∑ x ∈ 𝒜, f x) + (𝒜.card : ℝ) * Ω ^ 2 := by
    calc ∑ x ∈ 𝒜, (f x - Ω) ^ 2
        = ∑ x ∈ 𝒜, ((f x) ^ 2 - 2 * Ω * f x + Ω ^ 2) :=
          Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x ∈ 𝒜, (f x) ^ 2) - (∑ x ∈ 𝒜, 2 * Ω * f x) + ∑ x ∈ 𝒜, Ω ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ x ∈ 𝒜, (f x) ^ 2) - 2 * Ω * (∑ x ∈ 𝒜, f x) + (𝒜.card : ℝ) * Ω ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hvarA : ∑ x ∈ 𝒜, (f x - Ω) ^ 2 ≤ (U.card : ℝ) * Ω ^ 2 / 4 := by
    have h1 : 2 * Ω * ((1 - ε) * (𝒜.card : ℝ) * Ω) ≤ 2 * Ω * (∑ x ∈ 𝒜, f x) :=
      mul_le_mul_of_nonneg_left hmean (by linarith)
    have h2 : ∑ x ∈ 𝒜, (f x - Ω) ^ 2 ≤
        (3 * ε + (1 + ε) * ε') * ((𝒜.card : ℝ) * Ω ^ 2) := by
      have hid : (1 + ε) * (1 + ε') * (𝒜.card : ℝ) * Ω ^ 2 -
          2 * Ω * ((1 - ε) * (𝒜.card : ℝ) * Ω) + (𝒜.card : ℝ) * Ω ^ 2 =
          (3 * ε + (1 + ε) * ε') * ((𝒜.card : ℝ) * Ω ^ 2) := by ring
      linarith
    have h3 : (3 * ε + (1 + ε) * ε') * ((𝒜.card : ℝ) * Ω ^ 2) ≤
        (c_U / 4) * ((𝒜.card : ℝ) * Ω ^ 2) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    have h4 : (c_U / 4) * ((𝒜.card : ℝ) * Ω ^ 2) = (c_U * (𝒜.card : ℝ)) * (Ω ^ 2 / 4) := by ring
    have h5 : (c_U * (𝒜.card : ℝ)) * (Ω ^ 2 / 4) ≤ (U.card : ℝ) * (Ω ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right hden (by positivity)
    have h6 : (U.card : ℝ) * (Ω ^ 2 / 4) = (U.card : ℝ) * Ω ^ 2 / 4 := by ring
    linarith
  have hvarU : ∑ x ∈ U, (f x - Ω) ^ 2 ≤ (U.card : ℝ) * Ω ^ 2 / 4 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hUA (fun x _ _ => sq_nonneg (f x - Ω))) hvarA
  have hpt : ∀ x ∈ U, (Ω - f x) * Ω ≤ (f x - Ω) ^ 2 + Ω ^ 2 / 4 := by
    intro x _
    have := sq_nonneg ((Ω - f x) - Ω / 2)
    nlinarith
  have hsum : (∑ x ∈ U, (Ω - f x)) * Ω ≤ (U.card : ℝ) * Ω ^ 2 / 2 := by
    calc (∑ x ∈ U, (Ω - f x)) * Ω
        = ∑ x ∈ U, (Ω - f x) * Ω := Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ U, ((f x - Ω) ^ 2 + Ω ^ 2 / 4) := Finset.sum_le_sum hpt
      _ = (∑ x ∈ U, (f x - Ω) ^ 2) + (U.card : ℝ) * (Ω ^ 2 / 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) * Ω ^ 2 / 4 + (U.card : ℝ) * Ω ^ 2 / 4 := by
          rw [mul_div_assoc]; linarith
      _ = (U.card : ℝ) * Ω ^ 2 / 2 := by ring
  have hsub : ∑ x ∈ U, (Ω - f x) = (U.card : ℝ) * Ω - ∑ x ∈ U, f x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsub] at hsum
  have hpos : ((U.card : ℝ) * Ω / 2 - ∑ x ∈ U, f x) * Ω ≤ 0 := by
    have hid : ((U.card : ℝ) * Ω - ∑ x ∈ U, f x) * Ω - (U.card : ℝ) * Ω ^ 2 / 2 =
        ((U.card : ℝ) * Ω / 2 - ∑ x ∈ U, f x) * Ω := by ring
    linarith
  by_contra hlt
  push_neg at hlt
  have : 0 < ((U.card : ℝ) * Ω / 2 - ∑ x ∈ U, f x) * Ω := mul_pos (by linarith) hΩ
  linarith

/-! ### Helper lemmas for `archimedean_slab_subbox_cover` -/

private lemma sigma_boxElemOK (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (σ : K →+* ℂ) (v : Fin (Module.finrank ℚ K) → ℤ) :
    σ (boxElemOK K v : K) =
      ∑ i : Fin (Module.finrank ℚ K), (v i : ℂ) * σ (basisOK K i : K) := by
  unfold boxElemOK
  rw [Module.Basis.equivFun_symm_apply]
  change σ (algebraMap (𝓞 K) K (∑ i, v i • basisOK K i)) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul, zsmul_eq_mul]

private lemma re_sigma_boxElemOK (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (σ : K →+* ℂ) (v : Fin (Module.finrank ℚ K) → ℤ) :
    (σ (boxElemOK K v : K)).re =
      ∑ i : Fin (Module.finrank ℚ K), (v i : ℝ) * (σ (basisOK K i : K)).re := by
  rw [sigma_boxElemOK, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]

private lemma exists_basisOK_re_ne_zero (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (σ : K →+* ℂ) :
    ∃ i : Fin (Module.finrank ℚ K), (σ (basisOK K i : K)).re ≠ 0 := by
  by_contra hall
  push_neg at hall
  let v₁ := (basisOK K).equivFun (1 : 𝓞 K)
  have h1 : boxElemOK K v₁ = 1 := (basisOK K).equivFun.symm_apply_apply 1
  have hre := re_sigma_boxElemOK K σ v₁
  rw [h1] at hre
  have hlhs : (σ ((1 : 𝓞 K) : K)).re = 1 := by simp
  have hrhs : ∑ i : Fin (Module.finrank ℚ K), (v₁ i : ℝ) * (σ (basisOK K i : K)).re = 0 := by
    refine Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
  linarith

/-- Step 3 Archimedean slab subbox cover: for any embedding `σ : K →+* ℂ` and `z : ℂ`,
the points `v` in the box `[-N_A, N_A]^d` (`N_A = ⌈C_A B⌉₊`) with `‖σ(boxElemOK K v) - z‖ < r B`
are covered by a finite collection `𝒞` of axis-aligned subboxes of side `∈ [⌊r B⌋₊, 2 r B]`
and total volume `≤ C_slab * r * B^d`. -/
theorem archimedean_slab_subbox_cover
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (C_A : ℝ) (hCA : 1 ≤ C_A) :
    ∃ C_slab : ℝ, 0 < C_slab ∧
      ∀ (r B : ℝ), 0 < r → r ≤ 1 → 2 / r ≤ B →
      ∀ (σ : K →+* ℂ) (z : ℂ),
        ∃ 𝒞 : Finset ((Fin (Module.finrank ℚ K) → ℤ) × (Fin (Module.finrank ℚ K) → ℕ)),
          (∀ b ∈ 𝒞, ∀ i, ⌊r * B⌋₊ ≤ b.2 i ∧ (b.2 i : ℝ) ≤ 2 * r * B) ∧
          (∑ b ∈ 𝒞, (∏ i : Fin (Module.finrank ℚ K), (b.2 i : ℝ))) ≤
            C_slab * r * B ^ Module.finrank ℚ K ∧
          (∀ v ∈ intBox (fun _ => -(⌈C_A * B⌉₊ : ℤ)) (fun _ => 2 * ⌈C_A * B⌉₊ + 1),
            ‖σ (boxElemOK K v : K) - z‖ < r * B →
            ∃ b ∈ 𝒞, v ∈ intBox b.1 b.2) := by
  set d : ℕ := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  let c : (K →+* ℂ) → Fin d → ℝ := fun σ i => (σ (basisOK K i : K)).re
  let i₀ : (K →+* ℂ) → Fin d := fun σ => Classical.choose (exists_basisOK_re_ne_zero K σ)
  have hi₀_ne : ∀ σ : K →+* ℂ, c σ (i₀ σ) ≠ 0 :=
    fun σ => Classical.choose_spec (exists_basisOK_re_ne_zero K σ)
  let M_c : (K →+* ℂ) → ℝ := fun σ => ∑ i : Fin d, |c σ i|
  let R₀ : (K →+* ℂ) → ℝ := fun σ => 2 * (M_c σ + 1) / |c σ (i₀ σ)|
  let N_int : (K →+* ℂ) → ℕ := fun σ => ⌊2 * R₀ σ⌋₊ + 2
  have hne_emb : (Finset.univ : Finset (K →+* ℂ)).Nonempty := ⟨K.val.toRingHom, Finset.mem_univ _⟩
  let N_max : ℝ := (Finset.univ : Finset (K →+* ℂ)).sup' hne_emb (fun σ => (N_int σ : ℝ))
  have hN_max_pos : 0 < N_max := by
    have hle := Finset.le_sup' (fun σ => (N_int σ : ℝ)) (Finset.mem_univ K.val.toRingHom)
    have hpos : (0 : ℝ) < (N_int K.val.toRingHom : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    exact lt_of_lt_of_le hpos hle
  let C_slab : ℝ := (11 * C_A) ^ (d - 1) * N_max
  have hC_slab_pos : 0 < C_slab := mul_pos (pow_pos (by linarith) _) hN_max_pos
  refine ⟨C_slab, hC_slab_pos, fun r B hr0 hr1 hB σ z => ?_⟩
  have hBpos : 0 < B := lt_of_lt_of_le (div_pos (by norm_num) hr0) hB
  have hrB2 : 2 ≤ r * B := by
    have := (div_le_iff₀ hr0).mp hB
    rwa [mul_comm] at this
  have hB2 : 2 ≤ B := by nlinarith
  let s : ℕ := ⌊r * B⌋₊
  have hs2 : 2 ≤ s := Nat.le_floor (by simpa using hrB2)
  have hs_pos : 0 < s := by omega
  have hs_le : (s : ℝ) ≤ r * B := Nat.floor_le (by positivity)
  have hs_ge_half : r * B / 2 ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (r * B)
    have hs2r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    linarith
  let N_A : ℕ := ⌈C_A * B⌉₊
  have hNA_le : (N_A : ℝ) ≤ 2 * C_A * B := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ C_A * B by positivity)
    have h1 : 1 ≤ C_A * B := by nlinarith
    linarith
  let K_grid : ℕ := N_A / s + 1
  have h2K_bound : (2 * K_grid + 1 : ℝ) ≤ 11 * C_A / r := by
    have hdiv : ((N_A / s : ℕ) : ℝ) ≤ (N_A : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hs_pos)]
      exact_mod_cast Nat.div_mul_le_self N_A s
    have hns : (N_A : ℝ) / (s : ℝ) ≤ 4 * C_A / r := by
      have h1 : (N_A : ℝ) / (s : ℝ) ≤ (2 * C_A * B) / (r * B / 2) :=
        calc (N_A : ℝ) / (s : ℝ)
            ≤ (2 * C_A * B) / (s : ℝ) := div_le_div_of_nonneg_right hNA_le (by positivity)
          _ ≤ (2 * C_A * B) / (r * B / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hs_ge_half
      have h2 : (2 * C_A * B) / (r * B / 2) = 4 * C_A / r := by
        rw [div_eq_div_iff (ne_of_gt (by positivity)) (ne_of_gt hr0)]
        ring
      linarith
    have h1_le : 1 ≤ C_A / r := by
      rw [one_le_div hr0]; linarith
    rw [mul_div_assoc] at hns ⊢
    dsimp [K_grid]
    push_cast
    linarith
  -- Construct the finite collection 𝒞 of subboxes
  let OtherIdx := {i : Fin d // i ≠ i₀ σ}
  let Q_other : Finset (OtherIdx → ℤ) :=
    Fintype.piFinset (fun _ : OtherIdx => Finset.Icc (-(K_grid : ℤ)) (K_grid : ℤ))
  let centerOf : (OtherIdx → ℤ) → ℝ := fun q_other =>
    (z.re - ∑ i : OtherIdx, (s : ℝ) * (q_other i : ℝ) * c σ i.1) / ((s : ℝ) * c σ (i₀ σ))
  let Q_pairs : Finset (Σ _ : OtherIdx → ℤ, ℤ) :=
    Q_other.sigma (fun q_other =>
      Finset.Ico ⌊centerOf q_other - R₀ σ⌋ (⌊centerOf q_other - R₀ σ⌋ + (N_int σ : ℤ)))
  let mkBox : (Σ _ : OtherIdx → ℤ, ℤ) → ((Fin d → ℤ) × (Fin d → ℕ)) := fun p =>
    (fun i => (s : ℤ) * (if h : i = i₀ σ then p.2 else p.1 ⟨i, h⟩), fun _ => s)
  let 𝒞 := Q_pairs.image mkBox
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · -- Side length bounds
    intro b hb i
    rcases Finset.mem_image.mp hb with ⟨p, _, rfl⟩
    exact ⟨le_rfl, by rw [mul_assoc]; linarith⟩
  · -- Total volume bound
    have hvol_eq : ∑ b ∈ 𝒞, (∏ i : Fin d, (b.2 i : ℝ)) = (𝒞.card : ℝ) * (s : ℝ) ^ d := by
      have hterm : ∀ b ∈ 𝒞, (∏ i : Fin d, (b.2 i : ℝ)) = (s : ℝ) ^ d := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨p, _, rfl⟩
        dsimp only [mkBox]
        rw [Finset.prod_const, Finset.card_fin]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_other_idx : Fintype.card OtherIdx = d - 1 := by
      rw [Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun i : Fin d => i ≠ i₀ σ) = Finset.univ.erase (i₀ σ) := by
        ext i; simp
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hcard_Q_other : Q_other.card = (2 * K_grid + 1) ^ (d - 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_other_idx]
      congr 1
      rw [Int.card_Icc]
      omega
    have hcard_Q_pairs : Q_pairs.card = (2 * K_grid + 1) ^ (d - 1) * N_int σ := by
      rw [Finset.card_sigma]
      have hico : ∀ q_other : OtherIdx → ℤ,
          (Finset.Ico ⌊centerOf q_other - R₀ σ⌋ (⌊centerOf q_other - R₀ σ⌋ + (N_int σ : ℤ))).card =
            N_int σ := fun q_other => by
        rw [Int.card_Ico]
        omega
      simp_rw [hico]
      rw [Finset.sum_const, smul_eq_mul, hcard_Q_other]
    have hcard_le : (𝒞.card : ℝ) ≤ (2 * K_grid + 1 : ℝ) ^ (d - 1) * (N_int σ : ℝ) := by
      have h1 : 𝒞.card ≤ Q_pairs.card := Finset.card_image_le
      have h2 : (𝒞.card : ℝ) ≤ (Q_pairs.card : ℝ) := Nat.cast_le.mpr h1
      rw [hcard_Q_pairs] at h2
      simpa using h2
    have hN_le : (N_int σ : ℝ) ≤ N_max :=
      Finset.le_sup' (fun τ => (N_int τ : ℝ)) (Finset.mem_univ σ)
    rw [hvol_eq]
    calc (𝒞.card : ℝ) * (s : ℝ) ^ d
        ≤ ((2 * K_grid + 1 : ℝ) ^ (d - 1) * (N_int σ : ℝ)) * (r * B) ^ d :=
          mul_le_mul hcard_le (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le d) (by positivity)
            (by positivity)
      _ ≤ ((11 * C_A / r) ^ (d - 1) * N_max) * (r * B) ^ d := by
          have hpow := pow_le_pow_left₀ (by positivity) h2K_bound (d - 1)
          have hmul := mul_le_mul hpow hN_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = C_slab * r * B ^ d := by
          have hrne : r ≠ 0 := ne_of_gt hr0
          have hrB_pow : (r * B) ^ d = (r * B) ^ (d - 1) * (r * B) := by
            rw [← pow_succ, Nat.sub_add_cancel hd_pos]
          have hB_pow : B ^ d = B ^ (d - 1) * B := by
            rw [← pow_succ, Nat.sub_add_cancel hd_pos]
          have hrpow : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hrne
          dsimp [C_slab]
          rw [hrB_pow, hB_pow, div_pow, mul_pow r B (d - 1)]
          calc ((11 * C_A) ^ (d - 1) / r ^ (d - 1) * N_max) * (r ^ (d - 1) * B ^ (d - 1) * (r * B))
              = (11 * C_A) ^ (d - 1) * N_max * r * (B ^ (d - 1) * B) *
                  (r ^ (d - 1) / r ^ (d - 1)) := by ring
            _ = (11 * C_A) ^ (d - 1) * N_max * r * (B ^ (d - 1) * B) := by
                rw [div_self hrpow, mul_one]
  · -- Covering property
    intro v hv hnorm
    let q : Fin d → ℤ := fun i => ⌊(v i : ℝ) / (s : ℝ)⌋
    let rem : Fin d → ℤ := fun i => v i - (s : ℤ) * q i
    have hdiv_mod : ∀ i, (s : ℤ) * q i + rem i = v i := fun i => by dsimp [rem]; ring
    have hrem_nn : ∀ i, 0 ≤ rem i := by
      intro i
      have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hfl : (q i : ℝ) ≤ (v i : ℝ) / (s : ℝ) := Int.floor_le _
      have hmul : (s : ℝ) * (q i : ℝ) ≤ (v i : ℝ) := by
        rw [mul_comm]
        exact (le_div_iff₀ hs_rpos).mp hfl
      have hsub : (0 : ℝ) ≤ ((rem i : ℤ) : ℝ) := by
        dsimp [rem]; push_cast; linarith only [hmul]
      exact_mod_cast hsub
    have hrem_lt : ∀ i, rem i < (s : ℤ) := by
      intro i
      have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hfl : (v i : ℝ) / (s : ℝ) < (q i : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : (v i : ℝ) < (s : ℝ) * (q i : ℝ) + (s : ℝ) := by
        have h1 := (div_lt_iff₀ hs_rpos).mp hfl
        rw [add_mul, one_mul, mul_comm (q i : ℝ) (s : ℝ)] at h1
        exact h1
      have hsub : ((rem i : ℤ) : ℝ) < ((s : ℤ) : ℝ) := by
        dsimp [rem]; push_cast; linarith only [hmul]
      exact_mod_cast hsub
    have hq_range : ∀ i, -(K_grid : ℤ) ≤ q i ∧ q i ≤ (K_grid : ℤ) := by
      intro i
      have hvi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hv i)
      dsimp only at hvi
      have hv_lo : -(N_A : ℤ) ≤ v i := hvi.1
      have hv_hi : v i ≤ (N_A : ℤ) := by
        have h2 := hvi.2
        dsimp [N_A] at h2 ⊢
        push_cast at h2
        omega
      have hNA_lt : (N_A : ℤ) < (s : ℤ) * (K_grid : ℤ) := by
        have h1 : N_A < s * (N_A / s + 1) := by
          have hdm := Nat.div_add_mod N_A s
          have hml := Nat.mod_lt N_A hs_pos
          rw [mul_add, mul_one]
          omega
        exact_mod_cast h1
      have hq_hi : q i ≤ (K_grid : ℤ) := by
        have h1 : (s : ℤ) * q i ≤ (N_A : ℤ) := by linarith [hdiv_mod i, hrem_nn i]
        have h2 : (s : ℤ) * q i < (s : ℤ) * (K_grid : ℤ) := lt_of_le_of_lt h1 hNA_lt
        have hs_int : (0 : ℤ) < (s : ℤ) := by omega
        nlinarith
      have hq_lo : -(K_grid : ℤ) ≤ q i := by
        have h1 : (s : ℤ) * (-(K_grid : ℤ)) < -(N_A : ℤ) := by
          rw [mul_neg]; linarith
        have h2 : -(N_A : ℤ) < (s : ℤ) * (q i + 1) := by
          rw [mul_add, mul_one]; linarith [hdiv_mod i, hrem_lt i]
        have hs_int : (0 : ℤ) < (s : ℤ) := by omega
        have hlt : -(K_grid : ℤ) < q i + 1 := by nlinarith
        omega
      exact ⟨hq_lo, hq_hi⟩
    let q_other : OtherIdx → ℤ := fun i => q i.1
    have hq_other_mem : q_other ∈ Q_other :=
      Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hq_range i.1)
    -- Slab inequality on q (i₀ σ)
    have hre_diff : |∑ i : Fin d, (v i : ℝ) * c σ i - z.re| < r * B := by
      have hre_eq : (σ (boxElemOK K v : K) - z).re = ∑ i : Fin d, (v i : ℝ) * c σ i - z.re := by
        rw [Complex.sub_re, re_sigma_boxElemOK]
      rw [← hre_eq]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm
    have hrem_sum : |∑ i : Fin d, (rem i : ℝ) * c σ i| ≤ (r * B) * M_c σ := by
      calc |∑ i : Fin d, (rem i : ℝ) * c σ i|
          ≤ ∑ i : Fin d, |(rem i : ℝ) * c σ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (r * B) * |c σ i| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have hr0' : (0 : ℝ) ≤ (rem i : ℝ) := by exact_mod_cast hrem_nn i
            have hr_le : (rem i : ℝ) ≤ (s : ℝ) := by
              have : rem i ≤ (s : ℤ) := le_of_lt (hrem_lt i)
              exact_mod_cast this
            rw [abs_of_nonneg hr0']
            exact mul_le_mul_of_nonneg_right (le_trans hr_le hs_le) (abs_nonneg _)
        _ = (r * B) * M_c σ := (Finset.mul_sum _ _ _).symm
    have hgrid_diff : |∑ i : Fin d, (s : ℝ) * (q i : ℝ) * c σ i - z.re| <
        (M_c σ + 1) * (r * B) := by
      have hsplit : ∑ i : Fin d, (v i : ℝ) * c σ i - z.re =
          (∑ i : Fin d, (s : ℝ) * (q i : ℝ) * c σ i - z.re) +
          ∑ i : Fin d, (rem i : ℝ) * c σ i := by
        have h1 : ∀ i : Fin d, (v i : ℝ) * c σ i =
            (s : ℝ) * (q i : ℝ) * c σ i + (rem i : ℝ) * c σ i := by
          intro i
          have hvm : (v i : ℝ) = (s : ℝ) * (q i : ℝ) + (rem i : ℝ) := by
            exact_mod_cast (hdiv_mod i).symm
          rw [hvm]; ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib]
        ring
      have htri : |∑ i : Fin d, (s : ℝ) * (q i : ℝ) * c σ i - z.re| ≤
          |∑ i : Fin d, (v i : ℝ) * c σ i - z.re| + |∑ i : Fin d, (rem i : ℝ) * c σ i| := by
        have h1 := le_abs_self (∑ i : Fin d, (v i : ℝ) * c σ i - z.re)
        have h2 := neg_le_abs (∑ i : Fin d, (v i : ℝ) * c σ i - z.re)
        have h3 := le_abs_self (∑ i : Fin d, (rem i : ℝ) * c σ i)
        have h4 := neg_le_abs (∑ i : Fin d, (rem i : ℝ) * c σ i)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hsum_split : ∑ i : Fin d, (s : ℝ) * (q i : ℝ) * c σ i =
        (s : ℝ) * (q (i₀ σ) : ℝ) * c σ (i₀ σ) +
        ∑ i : OtherIdx, (s : ℝ) * (q_other i : ℝ) * c σ i.1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i => (s : ℝ) * (q i : ℝ) * c σ i)
        (Finset.mem_univ (i₀ σ))]
      congr 1
      rw [← Finset.sum_coe_sort (Finset.univ.erase (i₀ σ)) (fun i => (s : ℝ) * (q i : ℝ) * c σ i)]
      let e : (Finset.univ.erase (i₀ σ) : Finset (Fin d)) ≃ OtherIdx :=
        Equiv.subtypeEquivRight fun i => by simp
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    have hqi0_dist : |(q (i₀ σ) : ℝ) - centerOf q_other| < R₀ σ := by
      have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have hc_pos : 0 < |c σ (i₀ σ)| := abs_pos.mpr (hi₀_ne σ)
      have hsc_ne : (s : ℝ) * c σ (i₀ σ) ≠ 0 := mul_ne_zero (ne_of_gt hs_rpos) (hi₀_ne σ)
      have hdiff_eq : (q (i₀ σ) : ℝ) - centerOf q_other =
          (∑ i : Fin d, (s : ℝ) * (q i : ℝ) * c σ i - z.re) / ((s : ℝ) * c σ (i₀ σ)) := by
        rw [hsum_split]
        dsimp [centerOf]
        rw [eq_div_iff hsc_ne, sub_mul, div_mul_cancel₀ _ hsc_ne]
        ring
      rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hs_rpos]
      have h1 : |∑ i : Fin d, (s : ℝ) * (q i : ℝ) * c σ i - z.re| / ((s : ℝ) * |c σ (i₀ σ)|) <
          ((M_c σ + 1) * (r * B)) / ((s : ℝ) * |c σ (i₀ σ)|) :=
        div_lt_div_of_pos_right hgrid_diff (mul_pos hs_rpos hc_pos)
      have hrB_div_s : r * B / (s : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hs_rpos]; linarith
      have hM_nn : 0 ≤ M_c σ + 1 := by
        have : 0 ≤ M_c σ := Finset.sum_nonneg fun i _ => abs_nonneg _
        linarith
      have h2 : ((M_c σ + 1) * (r * B)) / ((s : ℝ) * |c σ (i₀ σ)|) ≤ R₀ σ := by
        dsimp [R₀]
        have heq : ((M_c σ + 1) * (r * B)) / ((s : ℝ) * |c σ (i₀ σ)|) =
            (r * B / (s : ℝ)) * (M_c σ + 1) / |c σ (i₀ σ)| := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrB_div_s hM_nn) (le_of_lt hc_pos)
      exact lt_of_lt_of_le h1 h2
    have hqi0_mem : q (i₀ σ) ∈
        Finset.Ico ⌊centerOf q_other - R₀ σ⌋ (⌊centerOf q_other - R₀ σ⌋ + (N_int σ : ℤ)) := by
      rw [Finset.mem_Ico]
      have habs := abs_lt.mp hqi0_dist
      constructor
      · have hfl : (⌊centerOf q_other - R₀ σ⌋ : ℝ) ≤ centerOf q_other - R₀ σ := Int.floor_le _
        have : (⌊centerOf q_other - R₀ σ⌋ : ℝ) ≤ (q (i₀ σ) : ℝ) := by linarith
        exact_mod_cast this
      · have hfl := Int.lt_floor_add_one (centerOf q_other - R₀ σ)
        have hnfl := Nat.lt_floor_add_one (2 * R₀ σ)
        have hlt : (q (i₀ σ) : ℝ) <
            ((⌊centerOf q_other - R₀ σ⌋ + (N_int σ : ℤ) : ℤ) : ℝ) := by
          dsimp [N_int]
          push_cast
          linarith
        exact_mod_cast hlt
    have hpair_mem : (⟨q_other, q (i₀ σ)⟩ : Σ _ : OtherIdx → ℤ, ℤ) ∈ Q_pairs :=
      Finset.mem_sigma.mpr ⟨hq_other_mem, hqi0_mem⟩
    refine ⟨mkBox ⟨q_other, q (i₀ σ)⟩, Finset.mem_image.mpr ⟨_, hpair_mem, rfl⟩, ?_⟩
    rw [intBox, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    dsimp [mkBox]
    have hqi_eq : (if h : i = i₀ σ then q (i₀ σ) else q_other ⟨i, h⟩) = q i := by
      split_ifs with h
      · rw [h]
      · rfl
    rw [hqi_eq]
    constructor
    · linarith [hdiv_mod i, hrem_nn i]
    · linarith [hdiv_mod i, hrem_lt i]

end

end PlanarDistinctDistances
