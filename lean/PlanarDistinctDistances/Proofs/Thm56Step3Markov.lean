-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PlanarDistinctDistances.Proofs.Thm56Setup

/-!
# Theorem 5.6 Step 3 — Small-Prime Truncated Valuation Markov Bound

Proves the three ingredients for the small-prime valuation discard (`eq:cover-small`) in Step 3:
1. `val_ge_iff_mem_pow_ideal`: for `x₀ : 𝓞 K` with `v_P(x₀ - z) ≥ e`, any `x : 𝓞 K` satisfies
   `v_P(x - z) ≥ e ↔ (x - x₀) ∈ P^e`.
2. `markov_truncated_val_sum`: truncating each positive valuation at `⌈κ log X / log N(P)⌉`
   and applying Markov + the per-congruence sieve bound `≤ B_sieve / N(P)^e` yields
   `#{x ∈ S : ∑_{P ∈ 𝒟} max(0, v_P(x - z)) log N(P) > κ log X} ≤ (B_sieve / (κ log X)) * ∑_{P ∈ 𝒟} log N(P) / (N(P) - 1)`.
3. `sum_log_div_pred_small_and_Q0`: bounds `∑_{P ∈ 𝒟} log N(P) / (N(P) - 1)` over all primes `P`
   with `N(P) ≤ X^δ` or `P ∣ Q₀` (`Q₀ < 2 X`) by `C_K * (δ log X + 1) + 2 d * X^{-δ} * log(2 X)`
   using `MertensNumberField.sum_log_absNorm_div_pred_le`.
-/

@[expose] public section

open scoped ComplexConjugate nonZeroDivisors Classical
open NumberField IsDedekindDomain

namespace PlanarDistinctDistances

noncomputable section

private lemma le_ofAdd_iff (u : Multiplicative ℤ) (b : ℤ) :
    u ≤ Multiplicative.ofAdd b ↔ Multiplicative.toAdd u ≤ b := by
  first
  | exact Iff.rfl
  | generalize ha : Multiplicative.toAdd u = a
    have hu' : u = Multiplicative.ofAdd a := by
      rw [← ha]
      simp
    rw [hu']
    simp

private lemma le_ordP_iff_valuation_le {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) (m : ℤ) :
    m ≤ ordP P y ↔ P.valuation K y ≤ WithZero.exp (-m) := by
  have hval : P.valuation K y ≠ 0 := (Valuation.ne_zero_iff (P.valuation K)).mpr hy
  let u : Multiplicative ℤ := WithZero.unzero hval
  have hu : (u : WithZero (Multiplicative ℤ)) = P.valuation K y := WithZero.coe_unzero hval
  rw [ordP, dif_neg hy]
  change m ≤ -Multiplicative.toAdd u ↔ P.valuation K y ≤ WithZero.exp (-m)
  have hrhs : (P.valuation K y ≤ WithZero.exp (-m)) ↔ u ≤ Multiplicative.ofAdd (-m) := by
    rw [← hu, WithZero.exp_eq_coe_ofAdd, WithZero.coe_le_coe]
  rw [hrhs, le_ofAdd_iff]
  constructor <;> intro h <;> omega

private lemma two_le_absNorm_prime {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm P.asIdeal := by
  have h0 : Ideal.absNorm P.asIdeal ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact P.ne_bot
  have h1 : Ideal.absNorm P.asIdeal ≠ 1 := by
    rw [ne_eq, Ideal.absNorm_eq_one_iff]
    exact P.isPrime.ne_top
  omega

private lemma coe_toNat_eq_max_zero (n : ℤ) :
    ((n.toNat : ℕ) : ℝ) = (max (0 : ℤ) n : ℝ) := by
  rcases le_or_gt 0 n with hn | hn
  · have h1 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have h : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      exact_mod_cast h
    have h2 : ((0 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [h1, max_eq_right h2]
  · have h1 : n.toNat = 0 := Int.toNat_of_nonpos (le_of_lt hn)
    have h2 : (n : ℝ) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast le_of_lt hn
    rw [h1, max_eq_left h2]
    simp

private lemma layer_cake_nat (n : ℤ) (M : ℕ) :
    ((min n.toNat M : ℕ) : ℝ) =
      ∑ e ∈ Finset.Icc 1 M, if (e : ℤ) ≤ n then (1 : ℝ) else 0 := by
  have hfilt : (Finset.Icc 1 M).filter (fun e : ℕ => (e : ℤ) ≤ n) =
      Finset.Icc 1 (min n.toNat M) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases le_or_gt 0 n with hn | hn
    · have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
      omega
    · have hto : n.toNat = 0 := Int.toNat_of_nonpos (le_of_lt hn)
      omega
  rw [Finset.sum_boole, hfilt, Nat.card_Icc, Nat.add_sub_cancel]

private lemma geom_sum_Icc_mul {q : ℝ} (hq : 2 ≤ q) (M : ℕ) :
    (q - 1) * ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / q ^ e = 1 - 1 / q ^ M := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext e
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : M + 1 ∉ Finset.Icc 1 M := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem]
    have hq0 : q ≠ 0 := by linarith
    have hqM : q ^ M ≠ 0 := pow_ne_zero M hq0
    calc (q - 1) * ((1 : ℝ) / q ^ (M + 1) + ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / q ^ e)
        = (q - 1) * ((1 : ℝ) / q ^ (M + 1)) +
            (q - 1) * ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / q ^ e := by ring
      _ = (q - 1) * ((1 : ℝ) / q ^ (M + 1)) + (1 - 1 / q ^ M) := by rw [ih]
      _ = 1 - 1 / q ^ (M + 1) := by
          rw [pow_succ]
          field_simp [hq0, hqM]
          ring

private lemma geom_sum_Icc_le {q : ℝ} (hq : 2 ≤ q) (M : ℕ) :
    ∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / q ^ e ≤ 1 / (q - 1) := by
  have hq1 : 0 < q - 1 := by linarith
  rw [le_div_iff₀ hq1, mul_comm, geom_sum_Icc_mul hq M]
  have hnn : (0 : ℝ) ≤ 1 / q ^ M := div_nonneg zero_le_one (pow_nonneg (by linarith) M)
  linarith

private lemma sup_eq_top_of_ne_prime {K : Type*} [Field K] [NumberField K]
    {P Q : HeightOneSpectrum (𝓞 K)} (hPQ : P ≠ Q) :
    P.asIdeal ⊔ Q.asIdeal = ⊤ := by
  have hPmax : P.asIdeal.IsMaximal := P.isPrime.isMaximal P.ne_bot
  have hQmax : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal Q.ne_bot
  by_contra hne
  have hle : P.asIdeal = P.asIdeal ⊔ Q.asIdeal := hPmax.eq_of_le hne le_sup_left
  have hQP : Q.asIdeal ≤ P.asIdeal := hle ▸ le_sup_right
  have heq : Q.asIdeal = P.asIdeal := hQmax.eq_of_le hPmax.ne_top hQP
  exact hPQ (HeightOneSpectrum.ext heq.symm)

private lemma sup_mul_eq_top {R : Type*} [CommRing R] {I J₁ J₂ : Ideal R}
    (h1 : I ⊔ J₁ = ⊤) (h2 : I ⊔ J₂ = ⊤) :
    I ⊔ (J₁ * J₂) = ⊤ := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at h1 h2 ⊢
  obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := h1
  obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂⟩ := h2
  refine ⟨x₁ * x₂ + x₁ * y₂ + y₁ * x₂, ?_, y₁ * y₂, Ideal.mul_mem_mul hy₁ hy₂, ?_⟩
  · exact I.add_mem (I.add_mem (I.mul_mem_right _ hx₁) (I.mul_mem_right _ hx₁))
      (I.mul_mem_left _ hx₂)
  · calc x₁ * x₂ + x₁ * y₂ + y₁ * x₂ + y₁ * y₂
        = (x₁ + y₁) * (x₂ + y₂) := by ring
      _ = 1 * 1 := by rw [hxy₁, hxy₂]
      _ = 1 := one_mul 1

private lemma inf_le_mul_of_sup_eq_top {R : Type*} [CommRing R] {I J : Ideal R}
    (h : I ⊔ J = ⊤) : I ⊓ J ≤ I * J := by
  intro z hz
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  have h1 : x * z ∈ I * J := Ideal.mul_mem_mul hx hz.2
  have h2 : z * y ∈ I * J := Ideal.mul_mem_mul hz.1 hy
  have h3 : z = x * z + z * y := by
    calc z = z * 1 := (mul_one z).symm
      _ = z * (x + y) := by rw [hxy]
      _ = x * z + z * y := by ring
  rw [h3]
  exact (I * J).add_mem h1 h2

private lemma sup_prod_primes_eq_top {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) (s : Finset (HeightOneSpectrum (𝓞 K))) (hPs : P ∉ s) :
    P.asIdeal ⊔ ∏ Q ∈ s, Q.asIdeal = ⊤ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, sup_top_eq]
  | insert Q t hQt ih =>
    rw [Finset.mem_insert, not_or] at hPs
    rw [Finset.prod_insert hQt]
    exact sup_mul_eq_top (sup_eq_top_of_ne_prime hPs.1) (ih hPs.2)

private lemma span_le_prod_primes {K : Type*} [Field K] [NumberField K]
    (a : 𝓞 K) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : ∀ P ∈ s, a ∈ P.asIdeal) :
    Ideal.span {a} ≤ ∏ P ∈ s, P.asIdeal := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact le_top
  | insert P t hPt ih =>
    rw [Finset.prod_insert hPt]
    have h1 : Ideal.span {a} ≤ P.asIdeal := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hs P (Finset.mem_insert_self P t)
    have h2 : Ideal.span {a} ≤ ∏ Q ∈ t, Q.asIdeal :=
      ih (fun Q hQ => hs Q (Finset.mem_insert_of_mem hQ))
    exact (le_inf h1 h2).trans (inf_le_mul_of_sup_eq_top (sup_prod_primes_eq_top P t hPt))

private lemma mem_primesLE_of_absNorm_le (K : Type*) [Field K] [NumberField K]
    {x : ℝ} (hx : 1 ≤ x) {P : HeightOneSpectrum (𝓞 K)}
    (hle : (Ideal.absNorm P.asIdeal : ℝ) ≤ x) :
    P ∈ TauCeti.primesLE K x := by
  simpa [TauCeti.primesLE, Nat.le_floor_iff (le_trans zero_le_one hx)] using hle

/-- Congruence characterization of `v_P(x - z) ≥ e`: if one witness `x₀ : 𝓞 K` satisfies
`e ≤ ordP P (x₀ - z)`, then for every `x : 𝓞 K`, `e ≤ ordP P (x - z)` iff `x - x₀ ∈ P^e`
(assuming `x ≠ z` and `x₀ ≠ z`). -/
theorem val_ge_iff_mem_pow_ideal
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (P : HeightOneSpectrum (𝓞 K)) (z : K) (e : ℕ) (he : 1 ≤ e)
    (x₀ : 𝓞 K) (hx₀z : (x₀ : K) ≠ z) (hx₀ : (e : ℤ) ≤ ordP P ((x₀ : K) - z))
    (x : 𝓞 K) (hxz : (x : K) ≠ z) :
    (e : ℤ) ≤ ordP P ((x : K) - z) ↔ (x - x₀) ∈ P.asIdeal ^ e := by
  have _ := he
  have hx₀z' : (x₀ : K) - z ≠ 0 := sub_ne_zero.mpr hx₀z
  have hxz' : (x : K) - z ≠ 0 := sub_ne_zero.mpr hxz
  rw [le_ordP_iff_valuation_le P hxz']
  rw [le_ordP_iff_valuation_le P hx₀z'] at hx₀
  rw [← P.intValuation_le_pow_iff_mem]
  have hval_diff : P.intValuation (x - x₀) = P.valuation K (((x : K) - z) - ((x₀ : K) - z)) := by
    rw [← P.valuation_of_algebraMap (K := K)]
    congr 1
    show (algebraMap (𝓞 K) K (x - x₀) : K) = ((x : K) - z) - ((x₀ : K) - z)
    rw [map_sub]
    change (x : K) - (x₀ : K) = ((x : K) - z) - ((x₀ : K) - z)
    ring
  rw [hval_diff]
  have hadd_eq : (x : K) - z = (((x : K) - z) - ((x₀ : K) - z)) + ((x₀ : K) - z) := by ring
  constructor
  · intro hx
    rw [sub_eq_add_neg]
    exact (Valuation.map_add (P.valuation K) _ _).trans
      (max_le hx (by rw [Valuation.map_neg]; exact hx₀))
  · intro hd
    rw [hadd_eq]
    exact (Valuation.map_add (P.valuation K) _ _).trans (max_le hd hx₀)

/-- Markov bound on the truncated valuation sum over `𝒟`:
if every nonempty congruence event `{x ∈ S : ordP P (x - z) ≥ e}` for `P ∈ 𝒟` and
`1 ≤ e ≤ ⌈κ log X / log N(P)⌉₊` has cardinality at most `B_sieve / N(P)^e`, then the number of
`x ∈ S` with `∑_{P ∈ 𝒟} max(0, ordP P (x - z)) * log N(P) > κ log X` is at most
`(B_sieve / (κ log X)) * ∑_{P ∈ 𝒟} log N(P) / (N(P) - 1)`. -/
theorem markov_truncated_val_sum
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (κ X B_sieve : ℝ) (hκ : 0 < κ) (hX : 2 ≤ X) (hB : 0 ≤ B_sieve)
    (z : K) (𝒟 : Finset (HeightOneSpectrum (𝓞 K))) (S : Finset (𝓞 K))
    (hS_bound : ∀ P ∈ 𝒟, ∀ e : ℕ, 1 ≤ e →
      e ≤ ⌈κ * Real.log X / Real.log (Ideal.absNorm P.asIdeal : ℝ)⌉₊ →
      ((S.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - z))).card : ℝ) ≤
        B_sieve / ((Ideal.absNorm P.asIdeal : ℝ) ^ e)) :
    ((S.filter (fun x : 𝓞 K =>
        κ * Real.log X <
          ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - z)) : ℝ) *
            Real.log (Ideal.absNorm P.asIdeal : ℝ))).card : ℝ) ≤
      (B_sieve / (κ * Real.log X)) *
        ∑ P ∈ 𝒟, Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) := by
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hκlogX_pos : 0 < κ * Real.log X := mul_pos hκ hlogX_pos
  have hlogN_pos : ∀ P : HeightOneSpectrum (𝓞 K), 0 < Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
    intro P
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by exact_mod_cast two_le_absNorm_prime P
    exact Real.log_pos (by linarith)
  let E : HeightOneSpectrum (𝓞 K) → ℕ :=
    fun P => ⌈κ * Real.log X / Real.log (Ideal.absNorm P.asIdeal : ℝ)⌉₊
  let truncVal : HeightOneSpectrum (𝓞 K) → 𝓞 K → ℕ :=
    fun P x => min (ordP P ((x : K) - z)).toNat (E P)
  let Bad : Finset (𝓞 K) :=
    S.filter (fun x : 𝓞 K =>
      κ * Real.log X <
        ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - z)) : ℝ) *
          Real.log (Ideal.absNorm P.asIdeal : ℝ))
  have htrunc_ge : ∀ x ∈ Bad,
      κ * Real.log X ≤
        ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
    intro x hx
    have hlt : κ * Real.log X <
        ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - z)) : ℝ) *
          Real.log (Ideal.absNorm P.asIdeal : ℝ) := (Finset.mem_filter.mp hx).2
    by_cases hbig : ∃ P₀ ∈ 𝒟, E P₀ ≤ (ordP P₀ ((x : K) - z)).toNat
    · obtain ⟨P₀, hP₀, hge⟩ := hbig
      have hmin : truncVal P₀ x = E P₀ := min_eq_right hge
      have hceil : κ * Real.log X ≤ (E P₀ : ℝ) * Real.log (Ideal.absNorm P₀.asIdeal : ℝ) := by
        exact (div_le_iff₀ (hlogN_pos P₀)).mp (Nat.le_ceil _)
      have hsingle : (truncVal P₀ x : ℝ) * Real.log (Ideal.absNorm P₀.asIdeal : ℝ) ≤
          ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
        Finset.single_le_sum
          (f := fun P => (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ))
          (fun P _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hlogN_pos P))) hP₀
      rw [hmin] at hsingle
      exact hceil.trans hsingle
    · push_neg at hbig
      have heq : ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) =
          ∑ P ∈ 𝒟, (max (0 : ℤ) (ordP P ((x : K) - z)) : ℝ) *
            Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
        apply Finset.sum_congr rfl
        intro P hP
        have hmin : truncVal P x = (ordP P ((x : K) - z)).toNat :=
          min_eq_left (le_of_lt (hbig P hP))
        rw [hmin, coe_toNat_eq_max_zero]
      rw [heq]
      exact le_of_lt hlt
  have h1 : (Bad.card : ℝ) * (κ * Real.log X) ≤
      ∑ x ∈ Bad, ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
    calc (Bad.card : ℝ) * (κ * Real.log X)
        = ∑ _x ∈ Bad, (κ * Real.log X) := by simp
      _ ≤ ∑ x ∈ Bad, ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
          Finset.sum_le_sum htrunc_ge
  have h2 : ∑ x ∈ Bad, ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤
      ∑ x ∈ S, ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ =>
      Finset.sum_nonneg fun P _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hlogN_pos P)))
  have h3 : ∑ x ∈ S, ∑ P ∈ 𝒟, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) =
      ∑ P ∈ 𝒟, Real.log (Ideal.absNorm P.asIdeal : ℝ) *
        ∑ e ∈ Finset.Icc 1 (E P),
          ((S.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - z))).card : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P _
    have hinner : ∀ x ∈ S, (truncVal P x : ℝ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) =
        Real.log (Ideal.absNorm P.asIdeal : ℝ) *
          ∑ e ∈ Finset.Icc 1 (E P), if (e : ℤ) ≤ ordP P ((x : K) - z) then (1 : ℝ) else 0 := by
      intro x _
      rw [mul_comm]
      congr 1
      exact layer_cake_nat (ordP P ((x : K) - z)) (E P)
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    simp [Finset.sum_boole]
  have h4 : ∑ P ∈ 𝒟, Real.log (Ideal.absNorm P.asIdeal : ℝ) *
        ∑ e ∈ Finset.Icc 1 (E P),
          ((S.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - z))).card : ℝ) ≤
      B_sieve * ∑ P ∈ 𝒟,
        Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro P hP
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by exact_mod_cast two_le_absNorm_prime P
    have hsum_e : ∑ e ∈ Finset.Icc 1 (E P),
          ((S.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - z))).card : ℝ) ≤
        B_sieve / ((Ideal.absNorm P.asIdeal : ℝ) - 1) := by
      calc ∑ e ∈ Finset.Icc 1 (E P),
              ((S.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - z))).card : ℝ)
          ≤ ∑ e ∈ Finset.Icc 1 (E P), B_sieve / ((Ideal.absNorm P.asIdeal : ℝ) ^ e) := by
            apply Finset.sum_le_sum
            intro e he
            rw [Finset.mem_Icc] at he
            exact hS_bound P hP e he.1 he.2
        _ = B_sieve * ∑ e ∈ Finset.Icc 1 (E P), (1 : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) ^ e) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            ring
        _ ≤ B_sieve * (1 / ((Ideal.absNorm P.asIdeal : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (geom_sum_Icc_le hN2 (E P)) hB
        _ = B_sieve / ((Ideal.absNorm P.asIdeal : ℝ) - 1) := by ring
    calc Real.log (Ideal.absNorm P.asIdeal : ℝ) *
            ∑ e ∈ Finset.Icc 1 (E P),
              ((S.filter (fun x : 𝓞 K => (e : ℤ) ≤ ordP P ((x : K) - z))).card : ℝ)
        ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) *
            (B_sieve / ((Ideal.absNorm P.asIdeal : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hsum_e (le_of_lt (hlogN_pos P))
      _ = B_sieve *
            (Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1)) := by
          ring
  have htotal : (Bad.card : ℝ) * (κ * Real.log X) ≤
      B_sieve * ∑ P ∈ 𝒟,
        Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) :=
    h1.trans (h2.trans (h3.le.trans h4))
  change (Bad.card : ℝ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hκlogX_pos]
  exact htotal

/-- Bound on `∑_{P ∈ 𝒟} log N(P) / (N(P) - 1)` when every `P ∈ 𝒟` satisfies either
`N(P) ≤ X^δ` or `(Q₀ : 𝓞 K) ∈ P.asIdeal` (`1 ≤ Q₀ < 2 X`):
uses `MertensNumberField.sum_log_absNorm_div_pred_le K` for the small primes and the
norm bound `∏_{P ∣ Q₀} N(P) ≤ Q₀^d` for the divisors of `Q₀` above `X^δ`. -/
theorem sum_log_div_pred_small_and_Q0
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (δ X : ℝ), 0 < δ → 2 ≤ X →
      ∀ (Q₀ : ℕ), 1 ≤ Q₀ → (Q₀ : ℝ) < 2 * X →
      ∀ (𝒟 : Finset (HeightOneSpectrum (𝓞 K))),
        (∀ P ∈ 𝒟, (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ δ ∨ (Q₀ : 𝓞 K) ∈ P.asIdeal) →
        ∑ P ∈ 𝒟, Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
          C_K * (δ * Real.log X + 1) +
            2 * (Module.finrank ℚ K : ℝ) * X ^ (-δ) * Real.log (2 * X) := by
  obtain ⟨C_K, hCK_pos, hCK⟩ := sum_log_absNorm_div_pred_le K
  refine ⟨C_K, hCK_pos, fun δ X hδ hX Q₀ hQ₀ hQ₀X 𝒟 h𝒟 => ?_⟩
  have hX_pos : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hXδ : (1 : ℝ) ≤ X ^ δ := Real.one_le_rpow hX1 (le_of_lt hδ)
  have hXδ_pos : (0 : ℝ) < X ^ δ := lt_of_lt_of_le zero_lt_one hXδ
  have hX_negδ_nn : (0 : ℝ) ≤ X ^ (-δ) := Real.rpow_nonneg (le_of_lt hX_pos) (-δ)
  have hterm_nn : ∀ P : HeightOneSpectrum (𝓞 K),
      0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) := by
    intro P
    have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by exact_mod_cast two_le_absNorm_prime P
    exact div_nonneg (le_of_lt (Real.log_pos (by linarith))) (by linarith)
  let 𝒟_small := 𝒟.filter (fun P => (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ δ)
  let 𝒟_big := 𝒟.filter (fun P => ¬ (Ideal.absNorm P.asIdeal : ℝ) ≤ X ^ δ)
  have hsmall : ∑ P ∈ 𝒟_small,
        Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
      C_K * (δ * Real.log X + 1) := by
    have hsub : 𝒟_small ⊆ TauCeti.primesLE K (X ^ δ) := by
      intro P hP
      exact mem_primesLE_of_absNorm_le K hXδ (Finset.mem_filter.mp hP).2
    calc ∑ P ∈ 𝒟_small,
            Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1)
        ≤ ∑ P ∈ TauCeti.primesLE K (X ^ δ),
            Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun P _ _ => hterm_nn P)
      _ ≤ C_K * (Real.log (X ^ δ) + 1) := hCK (X ^ δ) hXδ
      _ = C_K * (δ * Real.log X + 1) := by rw [Real.log_rpow hX_pos δ]
  have hbig : ∑ P ∈ 𝒟_big,
        Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
      2 * (Module.finrank ℚ K : ℝ) * X ^ (-δ) * Real.log (2 * X) := by
    have hmem_Q0 : ∀ P ∈ 𝒟_big, (Q₀ : 𝓞 K) ∈ P.asIdeal := by
      intro P hP
      have hP' := Finset.mem_filter.mp hP
      rcases h𝒟 P hP'.1 with hle | hmem
      · exact absurd hle hP'.2
      · exact hmem
    have hterm_big : ∀ P ∈ 𝒟_big,
        Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) ≤
          2 * X ^ (-δ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
      intro P hP
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
        exact_mod_cast two_le_absNorm_prime P
      have hgt : X ^ δ < (Ideal.absNorm P.asIdeal : ℝ) :=
        not_le.mp (Finset.mem_filter.mp hP).2
      have hlog_nn : 0 ≤ Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
        le_of_lt (Real.log_pos (by linarith))
      have h1 : 1 ≤ 2 * X ^ (-δ) * ((Ideal.absNorm P.asIdeal : ℝ) - 1) := by
        rw [Real.rpow_neg (le_of_lt hX_pos)]
        have h2 : X ^ δ / 2 ≤ (Ideal.absNorm P.asIdeal : ℝ) - 1 := by linarith
        have h4 : 2 * (X ^ δ)⁻¹ * (X ^ δ / 2) = 1 := by
          field_simp [ne_of_gt hXδ_pos]
        calc (1 : ℝ) = 2 * (X ^ δ)⁻¹ * (X ^ δ / 2) := h4.symm
          _ ≤ 2 * (X ^ δ)⁻¹ * ((Ideal.absNorm P.asIdeal : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (inv_nonneg.mpr (le_of_lt hXδ_pos)))
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) - 1)]
      calc Real.log (Ideal.absNorm P.asIdeal : ℝ)
          = 1 * Real.log (Ideal.absNorm P.asIdeal : ℝ) := (one_mul _).symm
        _ ≤ (2 * X ^ (-δ) * ((Ideal.absNorm P.asIdeal : ℝ) - 1)) *
              Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hlog_nn
        _ = 2 * X ^ (-δ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) *
              ((Ideal.absNorm P.asIdeal : ℝ) - 1) := by ring
    have hle_ideal : Ideal.span {(Q₀ : 𝓞 K)} ≤ ∏ P ∈ 𝒟_big, P.asIdeal :=
      span_le_prod_primes (Q₀ : 𝓞 K) 𝒟_big hmem_Q0
    have hdvd : ∏ P ∈ 𝒟_big, Ideal.absNorm P.asIdeal ∣ Q₀ ^ Module.finrank ℚ K := by
      have hd := Ideal.absNorm_dvd_absNorm_of_le hle_ideal
      rw [map_prod Ideal.absNorm (fun P => P.asIdeal) 𝒟_big] at hd
      have hnorm_Q0 : Ideal.absNorm (Ideal.span {(Q₀ : 𝓞 K)}) = Q₀ ^ Module.finrank ℚ K := by
        rw [Ideal.absNorm_span_singleton]
        have hcast : (Q₀ : 𝓞 K) = algebraMap ℤ (𝓞 K) (Q₀ : ℤ) := by simp
        rw [hcast, Algebra.norm_algebraMap, RingOfIntegers.rank K,
          Int.natAbs_pow, Int.natAbs_natCast]
      rwa [hnorm_Q0] at hd
    have hprod_le : (∏ P ∈ 𝒟_big, (Ideal.absNorm P.asIdeal : ℝ)) ≤
        (Q₀ : ℝ) ^ Module.finrank ℚ K := by
      have hnat : ∏ P ∈ 𝒟_big, Ideal.absNorm P.asIdeal ≤ Q₀ ^ Module.finrank ℚ K :=
        Nat.le_of_dvd (pow_pos (by omega : 0 < Q₀) _) hdvd
      rw [← Nat.cast_prod, ← Nat.cast_pow]
      exact_mod_cast hnat
    have hprod_pos : (0 : ℝ) < ∏ P ∈ 𝒟_big, (Ideal.absNorm P.asIdeal : ℝ) :=
      Finset.prod_pos fun P _ => by
        have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
          exact_mod_cast two_le_absNorm_prime P
        linarith
    have hlog_sum : ∑ P ∈ 𝒟_big, Real.log (Ideal.absNorm P.asIdeal : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * Real.log (2 * X) := by
      have hlog_prod : Real.log (∏ P ∈ 𝒟_big, (Ideal.absNorm P.asIdeal : ℝ)) =
          ∑ P ∈ 𝒟_big, Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
        Real.log_prod fun P _ => by
          have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) := by
            exact_mod_cast two_le_absNorm_prime P
          linarith
      have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
      calc ∑ P ∈ 𝒟_big, Real.log (Ideal.absNorm P.asIdeal : ℝ)
          = Real.log (∏ P ∈ 𝒟_big, (Ideal.absNorm P.asIdeal : ℝ)) := hlog_prod.symm
        _ ≤ Real.log ((Q₀ : ℝ) ^ Module.finrank ℚ K) := Real.log_le_log hprod_pos hprod_le
        _ = (Module.finrank ℚ K : ℝ) * Real.log (Q₀ : ℝ) := Real.log_pow (Q₀ : ℝ) _
        _ ≤ (Module.finrank ℚ K : ℝ) * Real.log (2 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hQ0_pos (le_of_lt hQ₀X)) (Nat.cast_nonneg _)
    calc ∑ P ∈ 𝒟_big,
            Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1)
        ≤ ∑ P ∈ 𝒟_big, 2 * X ^ (-δ) * Real.log (Ideal.absNorm P.asIdeal : ℝ) :=
          Finset.sum_le_sum hterm_big
      _ = 2 * X ^ (-δ) * ∑ P ∈ 𝒟_big, Real.log (Ideal.absNorm P.asIdeal : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * X ^ (-δ) * ((Module.finrank ℚ K : ℝ) * Real.log (2 * X)) :=
          mul_le_mul_of_nonneg_left hlog_sum (mul_nonneg zero_le_two hX_negδ_nn)
      _ = 2 * (Module.finrank ℚ K : ℝ) * X ^ (-δ) * Real.log (2 * X) := by ring
  calc ∑ P ∈ 𝒟, Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1)
      = ∑ P ∈ 𝒟_small,
            Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) +
          ∑ P ∈ 𝒟_big,
            Real.log (Ideal.absNorm P.asIdeal : ℝ) / ((Ideal.absNorm P.asIdeal : ℝ) - 1) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ C_K * (δ * Real.log X + 1) +
          2 * (Module.finrank ℚ K : ℝ) * X ^ (-δ) * Real.log (2 * X) :=
        add_le_add hsmall hbig

end

end PlanarDistinctDistances
