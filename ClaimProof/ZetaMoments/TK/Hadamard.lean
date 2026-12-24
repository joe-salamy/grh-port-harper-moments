/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
# Entire functions of order at most one: sums over the zero set

Consequences of the Hadamard factorisation of PrimeNumberTheoremAnd
(`Complex.Hadamard.hadamard_factorization_of_order`) for an entire function `f` of order at most
one with `f 0 ≠ 0`, written as sums over the zero set `{ρ // f ρ = 0}` with each zero weighted by
its multiplicity `analyticOrderNatAt f ρ` (PNT+ sums over an index type that repeats each zero):

* `summable_zeroMult_mul_norm_rpow_neg`: `∑ m(ρ) ‖ρ‖^(-σ)` converges for every `σ > 1`;
* `exists_logDeriv_eq_add_tsum_zeros`: `f'/f (z) = B + ∑ m(ρ) (1/(z - ρ) + 1/ρ)`;
* `analyticOrderNatAt_pos_of_eq_zero`, `countable_zeros_of_order_le_one`.
-/

namespace ZetaMoments.TK

open Complex Complex.Hadamard

/-- The point of a PNT+ divisor index of an entire function is a zero of the function. -/
theorem apply_divisorZeroIndex₀_val_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) : f (divisorZeroIndex₀_val p) = 0 := by
  have hsupp := divisorZeroIndex₀_val_mem_divisor_support p
  rw [divisor_univ_eq_analyticOrderNatAt_int hf] at hsupp
  have hord : analyticOrderNatAt f (divisorZeroIndex₀_val p) ≠ 0 := by exact_mod_cast hsupp
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hord

/-- A summable family indexed by PNT+'s multiplicity index, depending only on the point, is a
multiplicity-weighted family over the zero set, with the same sum. -/
theorem summable_and_tsum_zeros {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (F : ℂ → E)
    (hF : Summable fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) => F (divisorZeroIndex₀_val p)) :
    Summable (fun ρ : {ρ : ℂ // f ρ = 0} => analyticOrderNatAt f ρ • F ρ) ∧
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), F (divisorZeroIndex₀_val p)
        = ∑' ρ : {ρ : ℂ // f ρ = 0}, analyticOrderNatAt f ρ • F ρ := by
  classical
  let π : divisorZeroIndex₀ f (Set.univ : Set ℂ) → {ρ : ℂ // f ρ = 0} :=
    fun p => ⟨divisorZeroIndex₀_val p, apply_divisorZeroIndex₀_val_eq_zero hf p⟩
  let e := Equiv.sigmaFiberEquiv π
  let G : divisorZeroIndex₀ f (Set.univ : Set ℂ) → E := fun p => F (divisorZeroIndex₀_val p)
  have hS : Summable (G ∘ e) := (e.summable_iff (f := G)).mpr hF
  have hfib : ∀ ρ : {ρ : ℂ // f ρ = 0},
      ∑' c : {p // π p = ρ}, (G ∘ e) ⟨ρ, c⟩ = analyticOrderNatAt f ρ • F ρ := by
    intro ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h
      have h' := ρ.2
      rw [h] at h'
      exact hf0 h'
    have hval : ∀ c : {p // π p = ρ}, (G ∘ e) ⟨ρ, c⟩ = F ρ := by
      intro c
      have hc : divisorZeroIndex₀_val (c : divisorZeroIndex₀ f (Set.univ : Set ℂ)) = ρ :=
        congrArg Subtype.val c.2
      change F (divisorZeroIndex₀_val (c : divisorZeroIndex₀ f (Set.univ : Set ℂ))) = F ρ
      rw [hc]
    have hcard : Nat.card {p // π p = ρ} = analyticOrderNatAt f ρ := by
      rw [← divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hf hρ0,
        ← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by
        simp only [mem_divisorZeroIndex₀_fiberFinset]
        exact Subtype.ext_iff)
    rw [tsum_congr hval, tsum_const, hcard]
  refine ⟨?_, ?_⟩
  · exact hS.sigma.congr hfib
  · calc ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), F (divisorZeroIndex₀_val p)
        = ∑' x, (G ∘ e) x := (e.tsum_eq G).symm
      _ = ∑' ρ : {ρ : ℂ // f ρ = 0}, ∑' c : {p // π p = ρ}, (G ∘ e) ⟨ρ, c⟩ := hS.tsum_sigma
      _ = ∑' ρ : {ρ : ℂ // f ρ = 0}, analyticOrderNatAt f ρ • F ρ := tsum_congr hfib

/-- A zero of an entire function that is not identically zero has positive multiplicity. -/
theorem analyticOrderNatAt_pos_of_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {ρ : ℂ} (hρ : f ρ = 0) : 0 < analyticOrderNatAt f ρ := by
  have hana : ∀ z : ℂ, AnalyticAt ℂ f z := fun z => hf.analyticAt z
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hana z
  have hfin0 : analyticOrderAt f 0 ≠ ⊤ := by
    intro h
    rw [(hana 0).analyticOrderAt_eq_zero.mpr h0] at h
    exact ENat.zero_ne_top h
  have htop : analyticOrderAt f ρ ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
      (Set.mem_univ ρ) hfin0
  have hne : analyticOrderAt f ρ ≠ 0 := fun h => (hana ρ).analyticOrderAt_eq_zero.mp h hρ
  refine Nat.pos_of_ne_zero fun h => ?_
  unfold analyticOrderNatAt at h
  rcases ENat.toNat_eq_zero.mp h with h | h
  · exact hne h
  · exact htop h

/-- The zeros of an entire function of order at most one have convergence exponent at most one:
`∑_ρ m(ρ) ‖ρ‖^(-σ) < ∞` for every `σ > 1`. -/
theorem summable_zeroMult_mul_norm_rpow_neg {f : ℂ → ℂ} (hord : EntireOfOrderAtMost 1 f)
    (h0 : f 0 ≠ 0) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun ρ : {ρ : ℂ // f ρ = 0} =>
      (analyticOrderNatAt f ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-σ) := by
  have hf : Differentiable ℂ f := hord.differentiable
  have hnot : ∃ z : ℂ, f z ≠ 0 := ⟨0, h0⟩
  obtain ⟨C, hC, hgr⟩ := hord.exists_log_growth (τ := (1 + σ) / 2) (by linarith) (by linarith)
  have hS := summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (ρ := (1 + σ) / 2) (τ := σ)
    (by linarith) (by linarith) hf hnot ⟨C, hC, hgr⟩
  refine (summable_and_tsum_zeros hf h0 (fun w : ℂ => ‖w‖⁻¹ ^ σ) hS).1.congr fun ρ => ?_
  simp only [nsmul_eq_mul, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]

/-- The zero set of an entire function of order at most one is countable. -/
theorem countable_zeros_of_order_le_one {f : ℂ → ℂ} (hord : EntireOfOrderAtMost 1 f)
    (h0 : f 0 ≠ 0) : Countable {ρ : ℂ // f ρ = 0} := by
  have hS := summable_zeroMult_mul_norm_rpow_neg hord h0 (σ := 2) one_lt_two
  have hsupp := hS.countable_support
  have huniv : Function.support (fun ρ : {ρ : ℂ // f ρ = 0} =>
      (analyticOrderNatAt f ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(2 : ℝ))) = Set.univ := by
    ext ρ
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    have hρ0 : (ρ : ℂ) ≠ 0 := by
      intro h
      have h' := ρ.2
      rw [h] at h'
      exact h0 h'
    have hm : (analyticOrderNatAt f ρ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (analyticOrderNatAt_pos_of_eq_zero hord.differentiable h0 ρ.2).ne'
    exact mul_ne_zero hm (Real.rpow_pos_of_pos (norm_pos_iff.mpr hρ0) _).ne'
  rw [huniv] at hsupp
  exact Set.countable_univ_iff.mp hsupp

/-- Partial fractions of the logarithmic derivative of an entire function of order at most one
with `f 0 ≠ 0`: there is a constant `B` with
`f'/f (z) = B + ∑_ρ m(ρ) (1/(z - ρ) + 1/ρ)` at every `z` with `f z ≠ 0`, the sum over the zero set
converging absolutely. -/
theorem exists_logDeriv_eq_add_tsum_zeros {f : ℂ → ℂ} (hord : EntireOfOrderAtMost 1 f)
    (h0 : f 0 ≠ 0) :
    ∃ B : ℂ, ∀ z : ℂ, f z ≠ 0 →
      Summable (fun ρ : {ρ : ℂ // f ρ = 0} =>
        (analyticOrderNatAt f ρ : ℂ) * ((z - ρ)⁻¹ + (ρ : ℂ)⁻¹)) ∧
      logDeriv f z = B + ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * ((z - ρ)⁻¹ + (ρ : ℂ)⁻¹) := by
  have hf : Differentiable ℂ f := hord.differentiable
  have hnot : ∃ z : ℂ, f z ≠ 0 := ⟨0, h0⟩
  have hsq : Summable fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ 2 := by
    have h := hord.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hnot
    rw [Nat.floor_one] at h
    exact h
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order (by norm_num) hnot hord
  rw [Nat.floor_one] at hdeg
  have hdeg1 : P.degree ≤ 1 := by simpa using hdeg
  have hord0 : analyticOrderNatAt f 0 = 0 :=
    not_not.mp fun hne => h0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero hne)
  have hfun : f = (fun w : ℂ => Complex.exp (Polynomial.eval w P)) *
      divisorCanonicalProduct 1 f (Set.univ : Set ℂ) := by
    funext w
    have h := hfac w
    rw [hord0, pow_zero, mul_one, Nat.floor_one] at h
    exact h
  refine ⟨P.coeff 1, ?_⟩
  intro z hz
  have hzne : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p := by
    intro p h
    apply hz
    rw [h]
    exact apply_divisorZeroIndex₀_val_eq_zero hf p
  have hsum := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsq hzne
  obtain ⟨hZ, htsum⟩ :=
    summable_and_tsum_zeros hf h0 (fun w : ℂ => 1 / (z - w) + 1 / w) hsum
  have hcongr : ∀ ρ : {ρ : ℂ // f ρ = 0},
      analyticOrderNatAt f ρ • (1 / (z - (ρ : ℂ)) + 1 / (ρ : ℂ))
        = (analyticOrderNatAt f ρ : ℂ) * ((z - ρ)⁻¹ + (ρ : ℂ)⁻¹) := fun ρ => by
    rw [nsmul_eq_mul, one_div, one_div]
  refine ⟨hZ.congr hcongr, ?_⟩
  have hG_ne := divisorCanonicalProduct_ne_zero_of_forall_ne 1 f hsq hzne
  have hG_diff := differentiableAt_divisorCanonicalProduct_univ 1 f hsq z
  have hE_diff : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Polynomial.eval w P)) z :=
    P.differentiableAt.cexp
  have hder : Polynomial.eval z (Polynomial.derivative P) = P.coeff 1 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg1]
    simp
  have hlog : logDeriv f z = P.coeff 1 +
      logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z := by
    have h1 : logDeriv f z = logDeriv ((fun w : ℂ => Complex.exp (Polynomial.eval w P)) *
        divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z := congrArg (fun g => logDeriv g z) hfun
    rw [h1, logDeriv_mul (f := fun w : ℂ => Complex.exp (Polynomial.eval w P))
        (g := divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z (Complex.exp_ne_zero _) hG_ne
        hE_diff hG_diff,
      Polynomial.logDeriv_exp_eval, hder]
  rw [hlog, logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hsq hzne, htsum]
  exact congrArg _ (tsum_congr hcongr)

end ZetaMoments.TK
