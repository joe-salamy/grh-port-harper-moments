/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries

@[expose] public section

/-!
# The logarithmic derivative of the Gamma factor

`Γ_ℝ(w) = π^(-w/2) Γ(w/2)` (Mathlib's `Complex.Gammaℝ`) is differentiable on `Re w > 0`, with
`Γ_ℝ'/Γ_ℝ (w) = (ψ(w/2) - log π) / 2`, where `ψ` is Mathlib's `Complex.digamma`.
-/

namespace ZetaMoments.TK

open Complex

/-- On `Re w > 0` the Gamma factor `Γ_ℝ` is differentiable and
`Γ_ℝ'/Γ_ℝ (w) = (ψ(w/2) - log π) / 2`. -/
theorem differentiableAt_Gammaℝ_and_logDeriv_eq {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ Gammaℝ w ∧
      logDeriv Gammaℝ w = (digamma (w / 2) - (Real.log Real.pi : ℂ)) / 2 := by
  have hw2 : 0 < (w / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hΓne : Gamma (w / 2) ≠ 0 := Gamma_ne_zero_of_re_pos hw2
  have hΓd : DifferentiableAt ℂ Gamma (w / 2) := by
    refine differentiableAt_Gamma _ fun m h => ?_
    rw [h, Complex.neg_re, Complex.natCast_re] at hw2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdig : deriv Gamma (w / 2) = digamma (w / 2) * Gamma (w / 2) := by
    rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ hΓne]
  have hlin : HasDerivAt (fun s : ℂ => s / 2) (1 / 2 : ℂ) w := (hasDerivAt_id w).div_const 2
  have hlin' : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2 : ℂ) w :=
    (hasDerivAt_id w).neg.div_const 2
  have h1 : HasDerivAt (fun s : ℂ => Gamma (s / 2)) (deriv Gamma (w / 2) * (1 / 2)) w :=
    hΓd.hasDerivAt.comp w hlin
  have h2 : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
      ((Real.pi : ℂ) ^ (-w / 2) * Complex.log Real.pi * (-1 / 2)) w :=
    hlin'.const_cpow (Or.inl hπ)
  have h3 := h2.mul h1
  have hfun : Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) := funext Gammaℝ_def
  have hG : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos hw
  have hd : HasDerivAt Gammaℝ
      ((Real.pi : ℂ) ^ (-w / 2) * Gamma (w / 2)
        * ((digamma (w / 2) - (Real.log Real.pi : ℂ)) / 2)) w := by
    rw [hfun]
    convert h3 using 1
    rw [hdig, Complex.ofReal_log Real.pi_pos.le]
    ring
  refine ⟨hd.differentiableAt, ?_⟩
  rw [logDeriv_apply, hd.deriv, ← Gammaℝ_def w, mul_div_cancel_left₀ _ hG]

end ZetaMoments.TK
