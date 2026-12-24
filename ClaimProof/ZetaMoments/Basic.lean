/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.TK.Toolkit

@[expose] public section

/-!
# Soundararajan's moment bound: shared definitions and milestone statements

This file contains only definitions and `Prop`-valued milestone statements (no proofs).
Each milestone is proved in its own file; the main theorem composes them.

Notation: `riemannXi s = s (s - 1) π^{-s/2} Γ(s/2) ζ(s) / 2` is Riemann's entire function `ξ`
(`Complex.riemannXi` of PrimeNumberTheoremAnd); its zeros are exactly the nontrivial zeros of `ζ`.
-/

namespace ZetaMoments

open Complex ZetaMoments.TK

/-- The nontrivial zeros of `ζ`: the zeros of the entire function `ξ`. -/
abbrev XiZero : Type := {ρ : ℂ // riemannXi ρ = 0}

/-- Multiplicity of a nontrivial zero. -/
noncomputable def xiMult (ρ : XiZero) : ℕ := analyticOrderNatAt riemannXi (ρ : ℂ)

/-- The term of the trivial zero `-2(k+1)` in the partial fraction expansion of `ζ'/ζ`. -/
noncomputable def trivTerm (s : ℂ) (k : ℕ) : ℂ :=
  1 / (2 * ((k : ℂ) + 1)) - 1 / (2 * ((k : ℂ) + 1) + s)

/-- `F(s) = ∑_ρ m_ρ Re (1 / (s - ρ))`. Under RH this is `∑_ρ m_ρ (σ - 1/2) / |s - ρ|²`. -/
noncomputable def zeroSumRe (s : ℂ) : ℝ :=
  ∑' ρ : XiZero, (xiMult ρ : ℝ) * (1 / (s - (ρ : ℂ))).re

/-- The primes `p ≤ x`. -/
noncomputable def primesUpTo (x : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime

/-- Soundararajan's Dirichlet polynomial
`∑_{n ≤ x} Λ(n) / (n^s log n) · log(x/n) / log x`. -/
noncomputable def soundPoly (x : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log n : ℂ)) *
      ((Real.log (x / n) / Real.log x : ℝ) : ℂ)

/-- The part of `soundPoly` coming from primes. -/
noncomputable def primePart (x : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primesUpTo x, (p : ℂ) ^ (-s) * ((Real.log (x / p) / Real.log x : ℝ) : ℂ)

/-- The part of `soundPoly` coming from squares of primes. -/
noncomputable def squarePart (x : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primesUpTo (Real.sqrt x),
    (1 / 2 : ℂ) * (p : ℂ) ^ (-(2 * s)) * ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ)

/-! ## Milestone statements -/

/-- (M) Partial fractions of `ζ'/ζ` over all zeros (Hadamard). -/
def PartialFractions : Prop :=
  ∃ K : ℂ, ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 →
    Summable (fun ρ : XiZero => (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) ∧
    Summable (trivTerm s) ∧
    logDeriv riemannZeta s = K - 1 / (s - 1)
      + ∑' ρ : XiZero, (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))
      - ∑' k : ℕ, trivTerm s k

/-- (M') The derivative of `ζ'/ζ` as a sum over zeros. -/
def LogDerivDeriv : Prop :=
  ∀ s : ℂ, 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 →
    DifferentiableAt ℂ (logDeriv riemannZeta) s ∧
    Summable (fun ρ : XiZero => (xiMult ρ : ℂ) / (s - (ρ : ℂ)) ^ 2) ∧
    Summable (fun k : ℕ => 1 / (2 * ((k : ℂ) + 1) + s) ^ 2) ∧
    deriv (logDeriv riemannZeta) s = 1 / (s - 1) ^ 2
      - ∑' ρ : XiZero, (xiMult ρ : ℂ) / (s - (ρ : ℂ)) ^ 2
      - ∑' k : ℕ, 1 / (2 * ((k : ℂ) + 1) + s) ^ 2

/-- (A) One-sided bound for `-Re ζ'/ζ` near the critical line (uses RH). -/
def OneSidedBound : Prop :=
  ∀ σmax : ℝ, ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ σmax → 1 ≤ |s.im| → riemannZeta s ≠ 0 →
    -(logDeriv riemannZeta s).re ≤ 1 / 2 * Real.log |s.im| + C - zeroSumRe s

/-- (B) Soundararajan's Lemma 1: the smoothed explicit formula (unconditional). -/
def ExplicitFormula : Prop :=
  ∀ (x : ℝ) (s : ℂ), 1 ≤ x → 0 < s.re → s ≠ 1 → riemannZeta s ≠ 0 →
    Summable (fun ρ : XiZero =>
      (xiMult ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - s) / ((ρ : ℂ) - s) ^ 2) ∧
    Summable (fun k : ℕ =>
      (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (2 * ((k : ℂ) + 1) + s) ^ 2) ∧
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x / n) : ℂ)
      = -(logDeriv riemannZeta s) * (Real.log x : ℂ) - deriv (logDeriv riemannZeta) s
        - ∑' ρ : XiZero, (xiMult ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - s) / ((ρ : ℂ) - s) ^ 2
        + (x : ℂ) ^ (1 - s) / (1 - s) ^ 2
        - ∑' k : ℕ, (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (2 * ((k : ℂ) + 1) + s) ^ 2

/-- (P) Soundararajan's Proposition: `log |ζ(1/2+it)|` is bounded above by a short Dirichlet
polynomial over prime powers (uses RH). Stated in exponentiated form so that it is also
meaningful at zeros of `ζ`. The condition `exp (-λ) ≤ λ + λ²/2` is `λ ≥ λ₀ = 0.4912…`. -/
def LogZetaUpperBound : Prop :=
  ∀ L : ℝ, ∃ C T₀ : ℝ, ∀ T t x lam : ℝ, T₀ ≤ T → T ≤ t → t ≤ 2 * T → 2 ≤ x → x ≤ T ^ 2 →
    0 < lam → lam ≤ L → Real.exp (-lam) ≤ lam + lam ^ 2 / 2 →
    ‖riemannZeta (1 / 2 + t * I)‖ ≤
      Real.exp ((soundPoly x (((1 / 2 + lam / Real.log x : ℝ) : ℂ) + t * I)).re
        + (1 + lam) / 2 * (Real.log T / Real.log x) + C / Real.log x)

/-- (D) Soundararajan's Lemma 3 (moments of Dirichlet polynomials over primes), in the form
with `x^(2k)` in place of `x^k log(x^k)`. -/
def DirichletPolyMoment : Prop :=
  ∀ (k : ℕ) (x a b : ℝ) (S : Finset ℕ) (c : ℕ → ℂ), a ≤ b →
    (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ x) →
    ∫ t in a..b, ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * k)
      ≤ ((b - a) * (k.factorial : ℝ) + 2 * x ^ (2 * k)) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k

/-- Mertens' second theorem, upper bound. -/
def MertensUpper : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + C

/-- Reciprocals of primes in `(y, y^M]` have bounded sum. -/
def PrimeRecipInterval : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y →
    ∑ p ∈ (primesUpTo (y ^ M)).filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p ≤ C

/-- `soundPoly` is the prime part plus the prime-square part, up to a bounded error. -/
def SoundPolySplit : Prop :=
  ∃ C : ℝ, ∀ (x : ℝ) (s : ℂ), 2 ≤ x → 1 / 2 ≤ s.re →
    ‖soundPoly x s - primePart x s - squarePart x s‖ ≤ C

/-- (T) Large deviations of `log |ζ(1/2+it)|` (a form of Soundararajan's Theorem sufficient
for the moment bound): Gaussian decay with variance `(1/2 + o(1)) log log T` up to a factor
`1 - η` in the exponent, and exponential decay `exp (-κ V)` for every `κ` beyond. -/
def LargeDeviation : Prop :=
  ∀ κ η : ℝ, 0 < κ → 0 < η → η < 1 → ∃ C T₀ : ℝ, ∀ T V : ℝ, T₀ ≤ T →
    η * Real.log (Real.log T) ≤ V →
    (MeasureTheory.volume
        {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖}).toReal
      ≤ C * T * (Real.exp (-(1 - η) * V ^ 2 / Real.log (Real.log T)) + Real.exp (-κ * V))

/-- Moment bound on dyadic intervals. -/
def MomentDyadic : Prop :=
  ∀ k ε : ℝ, 0 < k → 0 < ε → ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)
      ≤ C * T * Real.log T ^ (k ^ 2 + ε)

/-- Soundararajan's Corollary A: for every real `k > 0` and `ε > 0`,
`∫₀ᵀ |ζ(1/2+it)|^{2k} dt ≪ T (log T)^{k²+ε}`. -/
def MomentBound : Prop :=
  ∀ k ε : ℝ, 0 < k → 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)
      ≤ C * T * Real.log T ^ (k ^ 2 + ε)

end ZetaMoments
