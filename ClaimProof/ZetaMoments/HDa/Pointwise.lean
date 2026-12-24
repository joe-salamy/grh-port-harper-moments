/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Trunc

@[expose] public section

namespace ZetaMoments.HDa

open Complex

theorem exp_neg_one_le : Real.exp (-1) ≤ (1 : ℝ) + 1 ^ 2 / 2 := by
  have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

/-- (★) in logarithmic form. -/
theorem pointwise (hLZ : LogZetaUpperBound) (hSP : SoundPolySplit) :
    ∃ C₁ T₁ : ℝ, 0 ≤ C₁ ∧ ∀ T t y : ℝ, T₁ ≤ T → T ≤ t → t ≤ 2 * T → 2 ≤ y → y ≤ T ^ 2 →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (
        (primePart y (((1 / 2 + 1 / Real.log y : ℝ) : ℂ) + t * I)
          + squarePart y (((1 / 2 + 1 / Real.log y : ℝ) : ℂ) + t * I)).re
        + (Real.log T / Real.log y + C₁)) := by
  obtain ⟨C, T₁, h⟩ := hLZ 1
  obtain ⟨C', h'⟩ := hSP
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨|C| / Real.log 2 + |C'|, T₁, by positivity, ?_⟩
  intro T t x hT ht1 ht2 hx2' hx2
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx2'
  have hlx0 : 0 < Real.log x := lt_of_lt_of_le hl2 hlx
  have h1 := h T t x 1 hT ht1 ht2 hx2' hx2 one_pos le_rfl exp_neg_one_le
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hsre : 1 / 2 ≤ ((((1 / 2 + 1 / Real.log x : ℝ) : ℂ)) + t * I).re := by
    have : 0 ≤ 1 / Real.log x := by positivity
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_self, add_zero]
    linarith
  have h3 := h' x _ hx2' hsre
  have h4 := Complex.re_le_norm (soundPoly x (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + t * I)
    - primePart x (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + t * I)
    - squarePart x (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + t * I))
  simp only [Complex.sub_re] at h4
  have h5 : C / Real.log x ≤ |C| / Real.log 2 := by
    calc C / Real.log x ≤ |C| / Real.log x := by gcongr; exact le_abs_self C
      _ ≤ |C| / Real.log 2 := by gcongr
  have h6 : (1 + 1) / 2 * (Real.log T / Real.log x) = Real.log T / Real.log x := by ring
  have h7 := le_abs_self C'
  rw [Complex.add_re]
  linarith

/-- Exponentiated form of (★) for a block decomposition. -/
theorem zeta_pow_le {k R t : ℝ} (hk : 0 < k) (n : ℕ) (G : ℕ → ℂ) (Q : ℂ)
    (h : ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp ((∑ i ∈ Finset.range n, G i + Q).re + R)) :
    ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)
      ≤ Real.exp (2 * k * R) * (∏ i ∈ Finset.range n, Real.exp (2 * k * (G i).re))
          * Real.exp (2 * k * ‖Q‖) := by
  have h1 : ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)
      ≤ Real.exp ((∑ i ∈ Finset.range n, G i + Q).re + R) ^ (2 * k) :=
    Real.rpow_le_rpow (norm_nonneg _) h (by positivity)
  rw [← Real.exp_mul] at h1
  refine h1.trans ?_
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Complex.add_re, Complex.re_sum, ← Finset.mul_sum]
  have hQ : k * Q.re ≤ k * ‖Q‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm Q) hk.le
  nlinarith

/-- (★) with the truncated exponentials, on the set where all block polynomials are small. -/
theorem zeta_pow_le_trunc {k R t : ℝ} (hk : 0 < k) (n : ℕ) (G : ℕ → ℂ) (Q : ℂ)
    (θ : ℕ → ℝ) (J : ℕ → ℕ)
    (h : ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp ((∑ i ∈ Finset.range n, G i + Q).re + R))
    (hG : ∀ i < n, ‖G i‖ ≤ θ i) (hJ : ∀ i < n, 100 * k * θ i ≤ J i) (hQ : ‖Q‖ ≤ 1) :
    ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)
      ≤ Real.exp (2 * k * (R + 1)) * (∏ i ∈ Finset.range n, (1 + Real.exp (-(J i : ℝ))) ^ 2)
          * ∏ i ∈ Finset.range n, ‖expTrunc (J i) ((k : ℂ) * G i)‖ ^ 2 := by
  refine (zeta_pow_le hk n G Q h).trans ?_
  have h1 : ∏ i ∈ Finset.range n, Real.exp (2 * k * (G i).re)
      ≤ (∏ i ∈ Finset.range n, (1 + Real.exp (-(J i : ℝ))) ^ 2)
          * ∏ i ∈ Finset.range n, ‖expTrunc (J i) ((k : ℂ) * G i)‖ ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
    intro i hi
    rw [Finset.mem_range] at hi
    exact exp_re_le_trunc hk.le (J i) (G i) (hG i hi) (hJ i hi)
  have h2 : Real.exp (2 * k * ‖Q‖) ≤ Real.exp (2 * k) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h0 : 0 ≤ ∏ i ∈ Finset.range n, Real.exp (2 * k * (G i).re) :=
    Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le)
  have e : Real.exp (2 * k * (R + 1)) = Real.exp (2 * k * R) * Real.exp (2 * k) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  calc Real.exp (2 * k * R) * (∏ i ∈ Finset.range n, Real.exp (2 * k * (G i).re))
          * Real.exp (2 * k * ‖Q‖)
      ≤ Real.exp (2 * k * R) * ((∏ i ∈ Finset.range n, (1 + Real.exp (-(J i : ℝ))) ^ 2)
          * ∏ i ∈ Finset.range n, ‖expTrunc (J i) ((k : ℂ) * G i)‖ ^ 2) * Real.exp (2 * k) := by
        gcongr
    _ = _ := by ring

end ZetaMoments.HDa
