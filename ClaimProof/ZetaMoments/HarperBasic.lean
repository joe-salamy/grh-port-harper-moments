/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# Harper's sharp bound (no ε): additional definitions and milestone statements

Target: under RH, the 2k-th moment of zeta on the critical line over [0, T] is at most
C_k T (log T)^(k^2), for every real k > 0
(A. J. Harper, *Sharp conditional bounds for moments of the Riemann zeta function*, arXiv:1305.4618).
See HARPER.md for the plan. Statements only; no proofs here.
-/

namespace ZetaMoments

open Complex

/-- A Dirichlet polynomial over the primes of S and their squares:
the sum over p in S of a_p p^(-it) + b_p p^(-2it). -/
noncomputable def blockPoly (S : Finset ℕ) (a b : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ p ∈ S, ((a p : ℂ) * (p : ℂ) ^ (-(t * I)) + (b p : ℂ) * (p : ℂ) ^ (-(2 * t * I)))

/-- The Taylor polynomial of exp of degree J. -/
noncomputable def expTrunc (J : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J + 1), z ^ j / (j.factorial : ℂ)

/-- (HM) Mean value of a product of truncated exponentials of Dirichlet polynomials supported on
pairwise disjoint sets of primes (and their squares), times a power of one more prime polynomial.
The main term is the "random model" value: exp (k² ∑ a_p²) up to the convergent correction
exp (C ∑ (a_p² b_p + b_p²)), times the d!-diagonal bound of Soundararajan's Lemma 3. -/
def HarperMeanValue : Prop :=
  ∀ k : ℝ, 0 < k → ∃ C : ℝ, ∀ (r d : ℕ) (S : ℕ → Finset ℕ) (S' : Finset ℕ) (y : ℕ → ℝ) (y' : ℝ)
    (J : ℕ → ℕ) (a b : ℕ → ℝ) (c : ℕ → ℂ) (A B : ℝ), A ≤ B →
    (∀ i < r, 1 ≤ y i ∧
      ∀ p ∈ S i, p.Prime ∧ (p : ℝ) ≤ y i ∧ 0 ≤ a p ∧ a p ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 1) →
    (∀ i < r, ∀ i' < r, i ≠ i' → Disjoint (S i) (S i')) →
    1 ≤ y' → (∀ p ∈ S', p.Prime ∧ (p : ℝ) ≤ y') → (∀ i < r, Disjoint (S i) S') →
    ∫ t in A..B,
        (∏ i ∈ Finset.range r, ‖expTrunc (J i) ((k : ℂ) * blockPoly (S i) a b t)‖ ^ 2) *
          ‖∑ p ∈ S', c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * d)
      ≤ ((B - A) *
            Real.exp (k ^ 2 * ∑ i ∈ Finset.range r, ∑ p ∈ S i, a p ^ 2
              + C * ∑ i ∈ Finset.range r, ∑ p ∈ S i, (a p ^ 2 * b p + b p ^ 2)) *
            (d.factorial : ℝ)
          + 2 * Real.exp (4 * k * r) * (∏ i ∈ Finset.range r, y i ^ (4 * J i)) * y' ^ (2 * d))
        * (∑ p ∈ S', ‖c p‖ ^ 2) ^ d

/-- Harper's theorem on dyadic intervals. -/
def HarperDyadic : Prop :=
  ∀ k : ℝ, 0 < k → ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T * Real.log T ^ (k ^ 2)

/-- Harper's theorem: for every real k > 0, the 2k-th moment over [0, T] is ≪ T (log T)^(k²). -/
def HarperBound : Prop :=
  ∀ k : ℝ, 0 < k → ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k) ≤ C * T * Real.log T ^ (k ^ 2)

end ZetaMoments
