/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Soundararajan
public import ClaimProof.ZetaMoments.HMc.Main
public import ClaimProof.ZetaMoments.HDa.Main
public import ClaimProof.ZetaMoments.HBd.Main

@[expose] public section

/-!
# Harper's sharp bound for the moments of the Riemann zeta function (no ε)

A. J. Harper, *Sharp conditional bounds for moments of the Riemann zeta function*, arXiv:1305.4618.

Under RH, for every real k > 0, the integral of |ζ(1/2+it)|^(2k) over [0, T] is at most
C_k · T · (log T)^(k²).

Theorems named ..._of_RH take RiemannHypothesis as an explicit hypothesis and use no axiom beyond
Lean's three standard ones. The versions without hypothesis use the single axiom
riemannHypothesis of Upstream.lean.
-/

namespace ZetaMoments

open Complex

/-- Mean value of products of truncated exponentials of prime Dirichlet polynomials
(unconditional). -/
theorem harperMeanValue : HarperMeanValue := HMc.harperMeanValue

theorem harperDyadic_of_RH (hRH : RiemannHypothesis) : HarperDyadic :=
  HDa.harperDyadic (logZetaUpperBound_of_RH hRH) soundPolySplit mertensUpper primeRecipInterval
    dirichletPolyMoment (momentBound_of_RH hRH) harperMeanValue

theorem harperBound_of_RH (hRH : RiemannHypothesis) : HarperBound :=
  HBd.harperBound (harperDyadic_of_RH hRH)

/-- **Harper's moment bound, assuming RH as a hypothesis.** -/
theorem harper_moment_bound_of_RH (hRH : RiemannHypothesis) (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k) ≤ C * T * Real.log T ^ (k ^ 2) :=
  harperBound_of_RH hRH k hk

/-- Harper's bound on dyadic intervals [T, 2T]. -/
theorem harper_moment_bound_dyadic (k : ℝ) (hk : 0 < k) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T * Real.log T ^ (k ^ 2) :=
  harperDyadic_of_RH riemannHypothesis k hk

/-- **Harper's moment bound** (main theorem): for every real k > 0 there is C such that for all
T ≥ 2 the integral of |ζ(1/2+it)|^(2k) over [0, T] is at most C · T · (log T)^(k²). -/
theorem harper_moment_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k) ≤ C * T * Real.log T ^ (k ^ 2) :=
  harper_moment_bound_of_RH riemannHypothesis k hk

/-- The same for integer k, in the normalisation of formal-conjectures
(FormalConjectures/Paper/RiemannZetaMoments.lean: moment k T is the left-hand side). -/
theorem harper_moment_nat_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)
        ≤ C * Real.log T ^ ((k : ℝ) ^ 2) :=
  HBd.harper_moment_nat_bound (harperBound_of_RH riemannHypothesis) k hk

/-- Soundararajan's bound for integer k, in the normalisation of formal-conjectures. -/
theorem soundararajan_moment_nat_bound (k : ℕ) (ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)
        ≤ C * Real.log T ^ ((k : ℝ) ^ 2 + ε) :=
  MB.moment_nat_bound (momentBound_of_RH riemannHypothesis) k ε hk hε

end ZetaMoments

#print axioms ZetaMoments.harperMeanValue
#print axioms ZetaMoments.harper_moment_bound_of_RH
#print axioms ZetaMoments.harper_moment_bound_dyadic
#print axioms ZetaMoments.harper_moment_bound
#print axioms ZetaMoments.harper_moment_nat_bound
#print axioms ZetaMoments.soundararajan_moment_nat_bound
