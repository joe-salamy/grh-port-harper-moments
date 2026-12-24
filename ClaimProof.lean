module

public import Mathlib
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
public import ClaimProof.ZetaMoments.Harper

@[expose] public section

/-! Proofs of the declarations of `Claim.lean`, ported from Touko Ursin's `zeta-moments`
repository, which proves Harper's theorem with RH as an explicit hypothesis. Here RH is
discharged by `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`. -/

/-- Harper's sharp moment bound on `[0, T]`. -/
theorem harper_zeta_moment_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * k)
        ≤ C * T * Real.log T ^ (k ^ 2) :=
  ZetaMoments.harper_moment_bound_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis k hk

/-- Harper's sharp moment bound on the dyadic interval `[T, 2T]`. -/
theorem harper_zeta_moment_bound_dyadic (k : ℝ) (hk : 0 < k) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ (2 * k)
        ≤ C * T * Real.log T ^ (k ^ 2) :=
  ZetaMoments.harperDyadic_of_RH
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis k hk
