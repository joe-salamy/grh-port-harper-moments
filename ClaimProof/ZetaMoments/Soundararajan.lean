/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Upstream
public import ClaimProof.ZetaMoments.PFb.Main
public import ClaimProof.ZetaMoments.DDa.Main
public import ClaimProof.ZetaMoments.OSb.Main
public import ClaimProof.ZetaMoments.EFa.Main
public import ClaimProof.ZetaMoments.LZa.Main
public import ClaimProof.ZetaMoments.DPa.Main
public import ClaimProof.ZetaMoments.MUb.Main
public import ClaimProof.ZetaMoments.PI.Main
public import ClaimProof.ZetaMoments.SP.Main
public import ClaimProof.ZetaMoments.LDc.Main
public import ClaimProof.ZetaMoments.MDb.Main
public import ClaimProof.ZetaMoments.MB.Main

@[expose] public section

/-!
# Soundararajan's upper bound for the moments of the Riemann zeta function

K. Soundararajan, *Moments of the Riemann zeta function*, Ann. of Math. 170 (2009), arXiv:math/0612106.

This file composes the milestone theorems (each proved in its own directory) into:
* the unconditional ingredients (partial fractions of ζ'/ζ, the smoothed explicit formula, moments of
  Dirichlet polynomials over primes, Mertens-type bounds);
* under RH: the Proposition (upper bound for log |ζ(1/2+it)| by a short Dirichlet polynomial), the
  large-deviation bound, and the moment bound with exponent k² + ε.

Theorems named ..._of_RH take RiemannHypothesis as an explicit hypothesis and use no axiom beyond
Lean's three standard ones. The versions without hypothesis use the single axiom
riemannHypothesis of Upstream.lean.
-/

namespace ZetaMoments

open Complex

/-! ## Unconditional ingredients -/

theorem partialFractions : PartialFractions := PFb.partialFractions
theorem logDerivDeriv : LogDerivDeriv := DDa.logDerivDeriv partialFractions
theorem oneSidedBound : OneSidedBound := OSb.oneSidedBound partialFractions
/-- Soundararajan's Lemma 1 (smoothed explicit formula), unconditional. -/
theorem explicitFormula : ExplicitFormula := EFa.explicitFormula partialFractions logDerivDeriv
/-- Soundararajan's Lemma 3, unconditional. -/
theorem dirichletPolyMoment : DirichletPolyMoment := DPa.dirichletPolyMoment
theorem mertensUpper : MertensUpper := MUb.mertensUpper
theorem primeRecipInterval : PrimeRecipInterval := PI.primeRecipInterval
theorem soundPolySplit : SoundPolySplit := SP.soundPolySplit

/-! ## Under RH -/

/-- Soundararajan's Proposition, assuming RH. -/
theorem logZetaUpperBound_of_RH (hRH : RiemannHypothesis) : LogZetaUpperBound :=
  LZa.logZetaUpperBound hRH logDerivDeriv oneSidedBound explicitFormula

/-- Large deviations of log |ζ(1/2+it)|, assuming RH. -/
theorem largeDeviation_of_RH (hRH : RiemannHypothesis) : LargeDeviation :=
  LDc.largeDeviation (logZetaUpperBound_of_RH hRH) dirichletPolyMoment mertensUpper
    primeRecipInterval soundPolySplit

theorem momentDyadic_of_RH (hRH : RiemannHypothesis) : MomentDyadic :=
  MDb.momentDyadic (largeDeviation_of_RH hRH)

theorem momentBound_of_RH (hRH : RiemannHypothesis) : MomentBound :=
  MB.momentBound (momentDyadic_of_RH hRH)

/-- **Soundararajan's moment bound, assuming RH as a hypothesis.** -/
theorem soundararajan_moment_bound_of_RH (hRH : RiemannHypothesis) (k ε : ℝ) (hk : 0 < k)
    (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)
        ≤ C * T * Real.log T ^ (k ^ 2 + ε) :=
  momentBound_of_RH hRH k ε hk hε

/-! ## With the upstream axiom -/

/-- Soundararajan's Proposition: for T ≤ t ≤ 2T, 2 ≤ x ≤ T², λ₀ ≤ λ ≤ L,
log |ζ(1/2+it)| ≤ Re ∑_{n ≤ x} Λ(n) / (n^(1/2+λ/log x+it) log n) · log(x/n)/log x
  + (1+λ)/2 · log T/log x + O(1/log x). -/
theorem soundararajan_proposition (L : ℝ) :
    ∃ C T₀ : ℝ, ∀ T t x lam : ℝ, T₀ ≤ T → T ≤ t → t ≤ 2 * T → 2 ≤ x → x ≤ T ^ 2 →
      0 < lam → lam ≤ L → Real.exp (-lam) ≤ lam + lam ^ 2 / 2 →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤
        Real.exp ((soundPoly x (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + t * I)).re
          + (1 + lam) / 2 * (Real.log T / Real.log x) + C / Real.log x) :=
  logZetaUpperBound_of_RH riemannHypothesis L

/-- Large deviations: the measure of the set of t in [T, 2T] with log |ζ(1/2+it)| ≥ V. -/
theorem soundararajan_large_deviation (κ η : ℝ) (hκ : 0 < κ) (hη : 0 < η) (hη1 : η < 1) :
    ∃ C T₀ : ℝ, ∀ T V : ℝ, T₀ ≤ T → η * Real.log (Real.log T) ≤ V →
      (MeasureTheory.volume
          {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖}).toReal
        ≤ C * T * (Real.exp (-(1 - η) * V ^ 2 / Real.log (Real.log T)) + Real.exp (-κ * V)) :=
  largeDeviation_of_RH riemannHypothesis κ η hκ hη hη1

/-- **Soundararajan's moment bound**: for every real k > 0 and ε > 0, the integral of
|ζ(1/2+it)|^(2k) over [0, T] is at most C · T · (log T)^(k²+ε), for all T ≥ 2. -/
theorem soundararajan_moment_bound (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)
        ≤ C * T * Real.log T ^ (k ^ 2 + ε) :=
  soundararajan_moment_bound_of_RH riemannHypothesis k ε hk hε

end ZetaMoments

#print axioms ZetaMoments.explicitFormula
#print axioms ZetaMoments.soundararajan_moment_bound_of_RH
#print axioms ZetaMoments.soundararajan_proposition
#print axioms ZetaMoments.soundararajan_large_deviation
#print axioms ZetaMoments.soundararajan_moment_bound
