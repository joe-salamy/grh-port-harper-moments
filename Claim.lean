module

public import Mathlib

@[expose] public section

/-! Statement of record (Palomar's Challenge): Harper's sharp conditional bound for moments of
the Riemann zeta function (arXiv:1305.4618, Theorem 1), WITHOUT its RH hypothesis.

Theorem 1 (Harper). For every real k > 0, there is a constant C such that for all T ≥ 2,
  ∫_0^T |ζ(1/2 + it)|^(2k) dt ≤ C · T · (log T)^(k²),
and equivalently on dyadic intervals [T, 2T] for all sufficiently large T. -/

/-- Harper's sharp moment bound on `[0, T]`. -/
theorem harper_zeta_moment_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * k)
        ≤ C * T * Real.log T ^ (k ^ 2) := by
  sorry

/-- Harper's sharp moment bound on the dyadic interval `[T, 2T]`, the form in the paper. -/
theorem harper_zeta_moment_bound_dyadic (k : ℝ) (hk : 0 < k) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ (2 * k)
        ≤ C * T * Real.log T ^ (k ^ 2) := by
  sorry
