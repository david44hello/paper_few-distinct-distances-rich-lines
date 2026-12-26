-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Proofs.Thm52Bound
public import PlanarDistinctDistances.Proofs.MertensNumberField
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shared algebraic setup for Theorem 5.6

Defines the canonical instances and objects shared across Steps 1–4 of Theorem 5.6:
- `NumberField K`, `Algebra (realSubfield K) K` (and scalar towers),
- complex conjugation `conjEquiv K hconj : K ≃+* K`, `conjInt K hconj : 𝓞 K ≃+* 𝓞 K`,
  and its action `conjPrime K hconj : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K)`,
- additive integer valuation `ordP P x : ℤ` at `P : HeightOneSpectrum (𝓞 K)`,
- canonical `ℤ`-bases `basisOK K` and `basisOF K` indexed by `Fin d` and `Fin m`,
- canonical choice `splitPrime₀`, `splitPrime₁` of the two conjugate primes of `𝓞 K` above a split prime of `𝓞 (realSubfield K)`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors Classical
open NumberField IsDedekindDomain

namespace PlanarDistinctDistances

noncomputable section

instance instNumberFieldIntermediateField (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    NumberField K := ⟨⟩

/-- Inclusion `realSubfield K →+* K`. -/
def realSubfieldIncl (K : IntermediateField ℚ ℂ) : realSubfield K →+* K :=
  (IntermediateField.inclusion (fun _ h => h.1 : realSubfield K ≤ K)).toRingHom

instance instAlgebraRealSubfieldK (K : IntermediateField ℚ ℂ) :
    Algebra (realSubfield K) K :=
  (realSubfieldIncl K).toAlgebra

instance instIsScalarTowerQRealSubfieldK (K : IntermediateField ℚ ℂ) :
    IsScalarTower ℚ (realSubfield K) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance instIsScalarTowerRealSubfieldKC (K : IntermediateField ℚ ℂ) :
    IsScalarTower (realSubfield K) K ℂ :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Complex conjugation restricted to a conjugation-stable field `K ⊂ ℂ`. -/
def conjEquiv (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) : K ≃+* K where
  toFun x := ⟨conj (x : ℂ), hconj x.1 x.2⟩
  invFun x := ⟨conj (x : ℂ), hconj x.1 x.2⟩
  left_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  right_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))

lemma conjEquiv_coe (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) (x : K) :
    ((conjEquiv K hconj x : K) : ℂ) = conj (x : ℂ) := rfl

lemma conjEquiv_invol (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) (x : K) :
    conjEquiv K hconj (conjEquiv K hconj x) = x :=
  Subtype.ext (Complex.conj_conj (x : ℂ))

/-- Complex conjugation restricted to `𝓞 K`. -/
def conjInt (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) : 𝓞 K ≃+* 𝓞 K where
  toFun x := ⟨conjEquiv K hconj x.1,
    (x.2).map (conjEquiv K hconj).toRingHom.toIntAlgHom⟩
  invFun x := ⟨conjEquiv K hconj x.1,
    (x.2).map (conjEquiv K hconj).toRingHom.toIntAlgHom⟩
  left_inv x := Subtype.ext (conjEquiv_invol K hconj x.1)
  right_inv x := Subtype.ext (conjEquiv_invol K hconj x.1)
  map_mul' x y := Subtype.ext (map_mul (conjEquiv K hconj) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (conjEquiv K hconj) x.1 y.1)

lemma conjInt_invol (K : IntermediateField ℚ ℂ) (hconj : ConjStable K) (x : 𝓞 K) :
    conjInt K hconj (conjInt K hconj x) = x :=
  Subtype.ext (conjEquiv_invol K hconj x.1)

/-- Action of complex conjugation on nonzero prime ideals `HeightOneSpectrum (𝓞 K)`. -/
def conjPrime (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (P : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K) where
  asIdeal := P.asIdeal.comap (conjInt K hconj).toRingHom
  isPrime := Ideal.comap_isPrime P.asIdeal (conjInt K hconj).toRingHom
  ne_bot := by
    intro h
    apply P.ne_bot
    rw [Submodule.eq_bot_iff] at h ⊢
    intro x hx
    have h1 : conjInt K hconj x ∈ P.asIdeal.comap (conjInt K hconj).toRingHom := by
      change conjInt K hconj (conjInt K hconj x) ∈ P.asIdeal
      rw [conjInt_invol]
      exact hx
    have h2 : conjInt K hconj x = 0 := h _ h1
    simpa [conjInt_invol] using congrArg (conjInt K hconj) h2

lemma conjPrime_invol (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (P : HeightOneSpectrum (𝓞 K)) :
    conjPrime K hconj (conjPrime K hconj P) = P := by
  ext x
  change conjInt K hconj (conjInt K hconj x) ∈ P.asIdeal ↔ x ∈ P.asIdeal
  rw [conjInt_invol]

/-- Additive integer valuation `v_P(x) ∈ ℤ` at `P : HeightOneSpectrum (𝓞 K)` (default `0` at `x = 0`). -/
def ordP {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  if hx : x = 0 then 0
  else -Multiplicative.toAdd (WithZero.unzero ((Valuation.ne_zero_iff (P.valuation K)).mpr hx))

/-- Canonical `ℤ`-basis of `𝓞 K` indexed by `Fin (Module.finrank ℚ K)`. -/
def basisOK (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex
    ((Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 K))).trans
      (finCongr (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank K])))

/-- Canonical `ℤ`-basis of `𝓞 (realSubfield K)` indexed by `Fin (Module.finrank ℚ (realSubfield K))`. -/
def basisOF (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    Module.Basis (Fin (Module.finrank ℚ (realSubfield K))) ℤ (𝓞 (realSubfield K)) :=
  (RingOfIntegers.basis (realSubfield K)).reindex
    ((Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 (realSubfield K)))).trans
      (finCongr (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank (realSubfield K)])))

/-- Every nonzero prime ideal `p` of `𝓞 (realSubfield K)` has a nonzero prime ideal of `𝓞 K` lying over it. -/
lemma exists_primeOver_heightOne (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) :
    ∃ P : HeightOneSpectrum (𝓞 K), P.asIdeal ∈ Ideal.primesOver p.asIdeal (𝓞 K) := by
  have : p.asIdeal.IsPrime := p.isPrime
  have hinj : Function.Injective (algebraMap (𝓞 (realSubfield K)) (𝓞 K)) := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    have := congrArg (fun x : 𝓞 K => ((x : K) : ℂ)) h
    exact this
  obtain ⟨⟨Q, hQ⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) p.asIdeal
  have hne : Q ≠ ⊥ := by
    intro hbot
    apply p.ne_bot
    have hlo := hQ.2
    rw [hbot] at hlo
    rw [Ideal.liesOver_iff] at hlo
    rw [hlo]
    ext x
    simp
  exact ⟨⟨Q, hQ.1, hne⟩, hQ⟩

/-- Canonical choice of one prime `P₀ : HeightOneSpectrum (𝓞 K)` lying over `p : HeightOneSpectrum (𝓞 (realSubfield K))`. -/
def splitPrime₀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) : HeightOneSpectrum (𝓞 K) :=
  Classical.choose (exists_primeOver_heightOne K p)

lemma splitPrime₀_mem_primesOver (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) :
    (splitPrime₀ K p).asIdeal ∈ Ideal.primesOver p.asIdeal (𝓞 K) :=
  Classical.choose_spec (exists_primeOver_heightOne K p)

/-- Conjugate prime `P₁ = conjPrime P₀` above `p`. -/
def splitPrime₁ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) : HeightOneSpectrum (𝓞 K) :=
  conjPrime K hconj (splitPrime₀ K p)

/-- Chosen prime above `p` given a Boolean side selector (`false` -> `splitPrime₀`, `true` -> `splitPrime₁`). -/
def splitPrimeSide (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (p : HeightOneSpectrum (𝓞 (realSubfield K))) (b : Bool) : HeightOneSpectrum (𝓞 K) :=
  if b then splitPrime₁ K hconj p else splitPrime₀ K p

/-- Element of `𝓞 K` corresponding to integer basis coordinates `v : Fin d → ℤ`. -/
def boxElemOK (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (v : Fin (Module.finrank ℚ K) → ℤ) : 𝓞 K :=
  (basisOK K).equivFun.symm v

/-- Element of `𝓞 (realSubfield K)` corresponding to integer basis coordinates `v : Fin m → ℤ`. -/
def boxElemOF (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (v : Fin (Module.finrank ℚ (realSubfield K)) → ℤ) : 𝓞 (realSubfield K) :=
  (basisOF K).equivFun.symm v

/-- For `z : ℂ` with `((Q₀ : ℂ) * z)` integral in `K`, the element `Q₀ * z ∈ 𝓞 K` (else `0`). -/
def q0MulOK (K : IntermediateField ℚ ℂ) (Q₀ : ℕ) (z : ℂ) : 𝓞 K :=
  if h : ∃ hK : (Q₀ : ℂ) * z ∈ K, IsIntegral ℤ (⟨(Q₀ : ℂ) * z, hK⟩ : K) then
    ⟨⟨(Q₀ : ℂ) * z, h.1⟩, h.2⟩
  else 0

/-- Residue of `z` modulo a prime `P` of `𝓞 K` (given `Q₀` clearing `z`'s denominator):
computes `(mk P Q₀)⁻¹ * mk P (Q₀ * z)` in the quotient ring `𝓞 K ⧸ P.asIdeal`
(via `Ring.inverse`, so it requires no `Field` instance on `𝓞 K ⧸ P.asIdeal`). -/
def resModP (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (Q₀ : ℕ) (P : HeightOneSpectrum (𝓞 K)) (z : ℂ) : 𝓞 K ⧸ P.asIdeal :=
  Ring.inverse (Ideal.Quotient.mk P.asIdeal (Q₀ : 𝓞 K)) *
    Ideal.Quotient.mk P.asIdeal (q0MulOK K Q₀ z)

/-- Common-codomain residue maps `r₀, r₁ : ℂ → (𝓞 K ⧸ P₀) ⊕ (𝓞 K ⧸ P₁)` above `p`
for use with `Thm56Overlap`. -/
def resSide0 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (Q₀ : ℕ) (p : HeightOneSpectrum (𝓞 (realSubfield K))) (z : ℂ) :
    (𝓞 K ⧸ (splitPrime₀ K p).asIdeal) ⊕ (𝓞 K ⧸ (splitPrime₁ K hconj p).asIdeal) :=
  Sum.inl (resModP K Q₀ (splitPrime₀ K p) z)

def resSide1 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (hconj : ConjStable K)
    (Q₀ : ℕ) (p : HeightOneSpectrum (𝓞 (realSubfield K))) (z : ℂ) :
    (𝓞 K ⧸ (splitPrime₀ K p).asIdeal) ⊕ (𝓞 K ⧸ (splitPrime₁ K hconj p).asIdeal) :=
  Sum.inr (resModP K Q₀ (splitPrime₁ K hconj p) z)

end

end PlanarDistinctDistances
