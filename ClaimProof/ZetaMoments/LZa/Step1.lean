/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.LZa.Path
public import ClaimProof.ZetaMoments.ZeroBasics

@[expose] public section

/-!
# LZa, Step 1: from the critical line to `σ₀`
`φ(u) = log|ζ(u+it)| + A (u - 1/2) - S (u - 1/2)² / 2` is nondecreasing on `[1/2, σ₀]`.
-/

namespace ZetaMoments.LZa

open Complex ZetaMoments

theorem step1 (hRH : RiemannHypothesis) {CA σmax t σ₀ : ℝ}
    (hOS : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ σmax → 1 ≤ |s.im| → riemannZeta s ≠ 0 →
      -(logDeriv riemannZeta s).re ≤ 1 / 2 * Real.log |s.im| + CA - zeroSumRe s)
    (ht : 1 ≤ t) (hσ₀ : 1 / 2 < σ₀) (hσmax : σ₀ ≤ σmax)
    (hz : riemannZeta (pt t (1 / 2)) ≠ 0) :
    Real.log ‖riemannZeta (pt t (1 / 2))‖ ≤ Real.log ‖riemannZeta (pt t σ₀)‖
      + (1 / 2 * Real.log t + CA) * (σ₀ - 1 / 2) - zeroSumRe (pt t σ₀) * (σ₀ - 1 / 2) / 2 := by
  have ht0 : t ≠ 0 := by linarith
  have habs : |t| = t := abs_of_pos (by linarith)
  have hd0 : 0 < σ₀ - 1 / 2 := by linarith
  have hne : ∀ u : ℝ, 1 / 2 ≤ u → riemannZeta (pt t u) ≠ 0 := by
    intro u hu
    rcases hu.eq_or_lt with h | h
    · rw [← h]; exact hz
    · exact riemannZeta_ne_zero_of_half_lt_re hRH (by rw [pt_re]; exact h)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 / 2 * Real.log t + CA := ⟨_, rfl⟩
  have hSmul : S * (σ₀ - 1 / 2) = zeroSumRe (pt t σ₀) := by
    rw [hS, div_mul_cancel₀ _ hd0.ne']
  have hd : ∀ u ∈ Set.Icc (1 / 2 : ℝ) σ₀, HasDerivAt
      (fun u : ℝ => Real.log ‖riemannZeta (pt t u)‖ + A * (u - 1 / 2)
        - S * ((u - 1 / 2) * (u - 1 / 2)) / 2)
      ((logDeriv riemannZeta (pt t u)).re + A - S * (u - 1 / 2)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta (pt t u)‖)
        (logDeriv riemannZeta (pt t u)).re u :=
      hasDerivAt_log_norm_riemannZeta u t (pt_ne_one ht0 u) (hne u hu.1)
    have hlin : HasDerivAt (fun u : ℝ => u - 1 / 2) 1 u := (hasDerivAt_id' u).sub_const (1 / 2)
    have h2 : HasDerivAt (fun u : ℝ => A * (u - 1 / 2)) A u :=
      (hlin.const_mul A).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ => S * ((u - 1 / 2) * (u - 1 / 2)) / 2) (S * (u - 1 / 2)) u :=
      (((hlin.mul hlin).const_mul S).div_const 2).congr_deriv (by ring)
    exact (h1.add h2).sub h3
  have h0 : ∀ u ∈ Set.Icc (1 / 2 : ℝ) σ₀,
      0 ≤ (logDeriv riemannZeta (pt t u)).re + A - S * (u - 1 / 2) := by
    intro u hu
    have hos := hOS (pt t u) (by rw [pt_re]; exact hu.1) (by rw [pt_re]; exact hu.2.trans hσmax)
      (by rw [pt_im, habs]; exact ht) (hne u hu.1)
    rw [pt_im, habs, ← hA] at hos
    have hmul := zeroSumRe_mul_le hRH (s := pt t u) (s' := pt t σ₀) (by rw [pt_im, pt_im])
      (by rw [pt_re]; exact hu.1) (by rw [pt_re, pt_re]; exact hu.2)
    rw [pt_re, pt_re] at hmul
    have hSu : S * (u - 1 / 2) ≤ zeroSumRe (pt t u) := by
      refine le_of_mul_le_mul_right ?_ hd0
      calc S * (u - 1 / 2) * (σ₀ - 1 / 2) = (u - 1 / 2) * (S * (σ₀ - 1 / 2)) := by ring
        _ = (u - 1 / 2) * zeroSumRe (pt t σ₀) := by rw [hSmul]
        _ ≤ (σ₀ - 1 / 2) * zeroSumRe (pt t u) := hmul
        _ = zeroSumRe (pt t u) * (σ₀ - 1 / 2) := by ring
    linarith
  have key := le_of_hasDerivAt_nonneg hσ₀.le hd h0
  have e : S * ((σ₀ - 1 / 2) * (σ₀ - 1 / 2)) = zeroSumRe (pt t σ₀) * (σ₀ - 1 / 2) := by
    rw [← hSmul]; ring
  rw [← hA]
  linarith [key, e]

end ZetaMoments.LZa
