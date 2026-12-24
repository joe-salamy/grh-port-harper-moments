/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
public import ClaimProof.ZetaMoments.TK.Xi
public import ClaimProof.ZetaMoments.TK.Hadamard
public import ClaimProof.ZetaMoments.TK.GammaFactor

@[expose] public section

/-!
# Analytic toolkit for ξ on Mathlib and PrimeNumberTheoremAnd

What the project needs about Riemann's `ξ` (`Complex.riemannXi` of PrimeNumberTheoremAnd), in
the namespace `ZetaMoments.TK`:

* the zeros of `ξ` are the zeros of `ζ` in the open critical strip (`TK/Xi.lean`);
* `∑_ρ m(ρ) ‖ρ‖^(-σ)` converges for `σ > 1`, the zero set is countable, and
  `ξ'/ξ (z) = B + ∑_ρ m(ρ) (1/(z - ρ) + 1/ρ)` (this file, from `TK/Hadamard.lean` and PNT+'s
  `riemannXi_entireOfOrderAtMost_one`);
* `ζ'/ζ` in terms of `ξ'/ξ`, the pole terms and the Gamma factor (this file, with
  `TK/GammaFactor.lean`).
-/

namespace ZetaMoments.TK

open Complex

/-- A zero of `ξ` has positive multiplicity. -/
theorem analyticOrderNatAt_riemannXi_pos {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    0 < analyticOrderNatAt riemannXi ρ :=
  analyticOrderNatAt_pos_of_eq_zero differentiable_riemannXi riemannXi_zero_ne_zero hρ

/-- `∑_ρ m(ρ) ‖ρ‖^(-σ)` over the zeros of `ξ` converges for every `σ > 1`. -/
theorem summable_riemannXi_zeroMult_mul_norm_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      (analyticOrderNatAt riemannXi ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-σ) :=
  summable_zeroMult_mul_norm_rpow_neg riemannXi_entireOfOrderAtMost_one riemannXi_zero_ne_zero hσ

/-- `ξ` has countably many zeros. -/
theorem countable_riemannXi_zeros : Countable {ρ : ℂ // riemannXi ρ = 0} :=
  countable_zeros_of_order_le_one riemannXi_entireOfOrderAtMost_one riemannXi_zero_ne_zero

/-- Hadamard's partial fractions for `ξ'/ξ` over the zeros of `ξ`. -/
theorem exists_logDeriv_riemannXi_eq_add_tsum_zeros :
    ∃ B : ℂ, ∀ z : ℂ, riemannXi z ≠ 0 →
      Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        (analyticOrderNatAt riemannXi ρ : ℂ) * ((z - ρ)⁻¹ + (ρ : ℂ)⁻¹)) ∧
      logDeriv riemannXi z = B + ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * ((z - ρ)⁻¹ + (ρ : ℂ)⁻¹) :=
  exists_logDeriv_eq_add_tsum_zeros riemannXi_entireOfOrderAtMost_one riemannXi_zero_ne_zero

/-- `ζ'/ζ` in terms of `ξ'/ξ`, the pole terms and the Gamma factor, on `Re s > 0`, `s ≠ 1`,
`ζ(s) ≠ 0`. -/
theorem logDeriv_riemannZeta_eq_of_re_pos {s : ℂ} (hs0 : 0 < s.re) (hne1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    riemannXi s ≠ 0 ∧ logDeriv riemannZeta s
      = logDeriv riemannXi s - 1 / s - 1 / (s - 1)
          + (1 / 2) * (Real.log Real.pi : ℂ) - (1 / 2) * digamma (s / 2) := by
  have hmul : ∀ w : ℂ, 0 < w.re → w ≠ 1 →
      riemannXi w = w * (w - 1) * (Gammaℝ w * riemannZeta w) / 2 := by
    intro w hw hw1
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [riemannZeta_def_of_ne_zero hw0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hw)]
    exact riemannXi_eq_mul_completedRiemannZeta hw0 hw1
  have hs0' : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs0
    exact lt_irrefl _ hs0
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have hξ : riemannXi s ≠ 0 := by
    rw [hmul s hs0 hne1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hs0' hs1') (mul_ne_zero hG hζ)) two_ne_zero
  refine ⟨hξ, ?_⟩
  have hopen : IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hnhds : {w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1} ∈ nhds s := hopen.mem_nhds ⟨hs0, hne1⟩
  have heq : Set.EqOn riemannXi (fun w => w * (w - 1) * (Gammaℝ w * riemannZeta w) / 2)
      ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1}) := fun w hw => hmul w hw.1 hw.2
  have hZ : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hne1).hasDerivAt
  obtain ⟨hΓd, hΓl⟩ := differentiableAt_Gammaℝ_and_logDeriv_eq hs0
  have hΓ : HasDerivAt Gammaℝ
      (Gammaℝ s * ((digamma (s / 2) - (Real.log Real.pi : ℂ)) / 2)) s := by
    have hval : Gammaℝ s * ((digamma (s / 2) - (Real.log Real.pi : ℂ)) / 2)
        = deriv Gammaℝ s := by
      rw [← hΓl, logDeriv_apply]
      field_simp
    rw [hval]
    exact hΓd.hasDerivAt
  have hprod : HasDerivAt (fun w : ℂ => w * (w - 1) * (Gammaℝ w * riemannZeta w) / 2) _ s :=
    (((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).mul (hΓ.mul hZ)).div_const 2
  have hd : deriv riemannXi s = ((1 * (s - 1) + s * 1) * (Gammaℝ s * riemannZeta s) +
      s * (s - 1) * (Gammaℝ s * ((digamma (s / 2) - (Real.log Real.pi : ℂ)) / 2)
        * riemannZeta s + Gammaℝ s * deriv riemannZeta s)) / 2 :=
    (Filter.eventuallyEq_of_mem hnhds heq).deriv_eq.trans hprod.deriv
  rw [logDeriv_apply, logDeriv_apply, hd, hmul s hs0 hne1]
  field_simp
  ring

end ZetaMoments.TK
