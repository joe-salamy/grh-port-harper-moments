/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# OSb: the estimate Re ∑_k trivTerm s k ≤ (1/2) log |t| + C

Termwise Re trivTerm s k ≤ σ/(4(k+1)²) + t²/(a(a²+t²)), a = 2(k+1), and the second part is
majorised by the telescoping differences of H t x = (1/4)(log (x²+t²) - 2 log x) (mean value theorem).
-/

namespace ZetaMoments.OSb

open ZetaMoments Complex

/-- Telescoping potential: H t x = (1/4) log (1 + t²/x²). -/
noncomputable def H (t x : ℝ) : ℝ := 1 / 4 * (Real.log (x ^ 2 + t ^ 2) - 2 * Real.log x)

lemma H_nonneg (t x : ℝ) (hx : 0 < x) : 0 ≤ H t x := by
  unfold H
  have h : Real.log (x ^ 2) ≤ Real.log (x ^ 2 + t ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg t])
  rw [Real.log_pow] at h
  push_cast at h
  linarith

lemma hasDerivAt_H (t x : ℝ) (hx : 0 < x) :
    HasDerivAt (H t) (-(1 / 2) * (t ^ 2 / (x * (x ^ 2 + t ^ 2)))) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (t ^ 2))
  have hpos : 0 < x ^ 2 + t ^ 2 := by positivity
  have h2 := h1.log hpos.ne'
  have h3 := Real.hasDerivAt_log hx.ne'
  have h4 : HasDerivAt (fun y : ℝ => 1 / 4 * (Real.log (y ^ 2 + t ^ 2) - 2 * Real.log y))
      (1 / 4 * (2 * x / (x ^ 2 + t ^ 2) - 2 * x⁻¹)) x :=
    (h2.sub (h3.const_mul 2)).const_mul (1 / 4)
  have hx' : x ≠ 0 := hx.ne'
  have hH : H t = fun y : ℝ => 1 / 4 * (Real.log (y ^ 2 + t ^ 2) - 2 * Real.log y) := rfl
  rw [hH]
  refine h4.congr_deriv ?_
  field_simp
  ring

/-- Mean value step: the term at x + 2 is at most H t x - H t (x + 2). -/
lemma step_le (t x : ℝ) (hx : 0 < x) :
    t ^ 2 / ((x + 2) * ((x + 2) ^ 2 + t ^ 2)) ≤ H t x - H t (x + 2) := by
  have hab : x < x + 2 := by linarith
  have hd : ∀ y ∈ Set.Ioo x (x + 2),
      HasDerivAt (H t) (-(1 / 2) * (t ^ 2 / (y * (y ^ 2 + t ^ 2)))) y :=
    fun y hy => hasDerivAt_H t y (hx.trans hy.1)
  have hc : ContinuousOn (H t) (Set.Icc x (x + 2)) :=
    fun y hy => (hasDerivAt_H t y (hx.trans_le hy.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hcI, hceq⟩ := exists_hasDerivAt_eq_slope (H t)
    (fun y => -(1 / 2) * (t ^ 2 / (y * (y ^ 2 + t ^ 2)))) hab hc hd
  have hc0 : 0 < c := hx.trans hcI.1
  have hval : H t x - H t (x + 2) = t ^ 2 / (c * (c ^ 2 + t ^ 2)) := by
    have h2 : x + 2 - x = 2 := by ring
    rw [h2] at hceq
    linarith
  rw [hval]
  have hcpos : 0 < c * (c ^ 2 + t ^ 2) := by positivity
  apply div_le_div_of_nonneg_left (sq_nonneg t) hcpos
  have hc2 : c ≤ x + 2 := hcI.2.le
  have : c ^ 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h3 : c ^ 2 + t ^ 2 ≤ (x + 2) ^ 2 + t ^ 2 := by linarith
  exact mul_le_mul hc2 h3 (by positivity) (by linarith)

/-- Real part of trivTerm. -/
lemma re_trivTerm (s : ℂ) (k : ℕ) :
    (trivTerm s k).re = 1 / (2 * ((k : ℝ) + 1))
      - (2 * ((k : ℝ) + 1) + s.re) / ((2 * ((k : ℝ) + 1) + s.re) ^ 2 + s.im ^ 2) := by
  have h1 : (1 / (2 * ((k : ℂ) + 1))).re = 1 / (2 * ((k : ℝ) + 1)) := by
    have : (1 / (2 * ((k : ℂ) + 1))) = ((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  have h2 : (1 / (2 * ((k : ℂ) + 1) + s)).re
      = (2 * ((k : ℝ) + 1) + s.re) / ((2 * ((k : ℝ) + 1) + s.re) ^ 2 + s.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hre : (2 * ((k : ℂ) + 1) + s).re = 2 * ((k : ℝ) + 1) + s.re := by simp
    have him : (2 * ((k : ℂ) + 1) + s).im = s.im := by simp
    rw [hre, him]
    congr 1
    ring
  unfold trivTerm
  rw [Complex.sub_re, h1, h2]

/-- Termwise majorant. -/
lemma re_trivTerm_le (s : ℂ) (k : ℕ) (hσ : 0 ≤ s.re) :
    (trivTerm s k).re ≤ s.re / (4 * ((k : ℝ) + 1) ^ 2)
      + s.im ^ 2 / ((2 * ((k : ℝ) + 1)) * ((2 * ((k : ℝ) + 1)) ^ 2 + s.im ^ 2)) := by
  rw [re_trivTerm]
  set a : ℝ := 2 * ((k : ℝ) + 1) with ha
  set σ : ℝ := s.re
  set t : ℝ := s.im
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < a + σ := by linarith
  have hbt : 0 < (a + σ) ^ 2 + t ^ 2 := by positivity
  have hEq : 1 / a - (a + σ) / ((a + σ) ^ 2 + t ^ 2)
      = σ / (a * (a + σ)) + t ^ 2 / ((a + σ) * ((a + σ) ^ 2 + t ^ 2)) := by
    field_simp
    ring
  rw [hEq]
  have h1 : σ / (a * (a + σ)) ≤ σ / (4 * ((k : ℝ) + 1) ^ 2) := by
    apply div_le_div_of_nonneg_left hσ (by positivity)
    rw [ha]; nlinarith [mul_nonneg ha0.le hσ]
  have h2 : t ^ 2 / ((a + σ) * ((a + σ) ^ 2 + t ^ 2)) ≤ t ^ 2 / (a * (a ^ 2 + t ^ 2)) := by
    apply div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
    have h3 : a ^ 2 ≤ (a + σ) ^ 2 := by nlinarith
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  linarith

/-- Partial sums, by telescoping. -/
lemma sum_re_trivTerm_le (s : ℂ) (M : ℝ) (hσ : 0 ≤ s.re) (hM : s.re ≤ M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (trivTerm s k).re
      ≤ M / 4 + 1 / 2 + M / 4 * (1 - 1 / ((n : ℝ) + 1)) + H s.im 2 - H s.im (2 * ((n : ℝ) + 1)) := by
  have hM0 : 0 ≤ M := hσ.trans hM
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have h := re_trivTerm_le s 0 hσ
    have h1 : s.re / (4 * (((0 : ℕ) : ℝ) + 1) ^ 2) ≤ M / 4 := by
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
      linarith
    have h2 : s.im ^ 2 / ((2 * (((0 : ℕ) : ℝ) + 1)) * ((2 * (((0 : ℕ) : ℝ) + 1)) ^ 2 + s.im ^ 2))
        ≤ 1 / 2 := by
      simp only [Nat.cast_zero, zero_add, mul_one]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg s.im]
    simp only [Nat.cast_zero, zero_add, mul_one, div_one, sub_self, mul_zero] at h h1 h2 ⊢
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := re_trivTerm_le s (n + 1) hσ
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : s.re / (4 * (((n + 1 : ℕ) : ℝ) + 1) ^ 2)
        ≤ M / 4 * (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      have e : M / 4 * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1))
          = M / (4 * (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1))) := by
        field_simp
        ring
      rw [e]
      calc s.re / (4 * ((n : ℝ) + 1 + 1) ^ 2) ≤ M / (4 * ((n : ℝ) + 1 + 1) ^ 2) := by
            apply div_le_div_of_nonneg_right hM (by positivity)
        _ ≤ M / (4 * (((n : ℝ) + 1) * ((n : ℝ) + 1 + 1))) := by
            apply div_le_div_of_nonneg_left hM0 (by positivity)
            nlinarith
    have h2 := step_le s.im (2 * ((n : ℝ) + 1)) (by positivity)
    have e2 : 2 * ((n : ℝ) + 1) + 2 = 2 * (((n + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
    rw [e2] at h2
    have e3 : M / 4 * (1 - 1 / (((n + 1 : ℕ) : ℝ) + 1))
        = M / 4 * (1 - 1 / ((n : ℝ) + 1))
          + M / 4 * (1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by ring
    rw [e3]
    linarith

lemma H_two_le (t : ℝ) (ht : 1 ≤ |t|) : H t 2 ≤ 1 / 2 * Real.log |t| + 1 / 4 * Real.log 5 := by
  unfold H
  have ht2 : 1 ≤ t ^ 2 := by
    have := sq_abs t
    nlinarith [abs_nonneg t]
  have h1 : Real.log ((2 : ℝ) ^ 2 + t ^ 2) ≤ Real.log (5 * t ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h2 : Real.log (5 * t ^ 2) = Real.log 5 + 2 * Real.log |t| := by
    rw [Real.log_mul (by norm_num) (by positivity), ← sq_abs t, Real.log_pow]
    push_cast; ring
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have key : Real.log ((2 : ℝ) ^ 2 + t ^ 2) ≤ Real.log 5 + 2 * Real.log |t| := h1.trans h2.le
  generalize Real.log ((2 : ℝ) ^ 2 + t ^ 2) = X at key ⊢
  linarith

/-- The key estimate. -/
theorem re_tsum_trivTerm_le (s : ℂ) (M : ℝ) (hσ : 0 ≤ s.re) (hM : s.re ≤ M) (ht : 1 ≤ |s.im|)
    (hsum : Summable (trivTerm s)) :
    (∑' k : ℕ, trivTerm s k).re ≤ 1 / 2 * Real.log |s.im| + (M / 2 + 1 / 2 + 1 / 4 * Real.log 5) := by
  have hM0 : 0 ≤ M := hσ.trans hM
  have hs : HasSum (fun k => (trivTerm s k).re) (∑' k : ℕ, trivTerm s k).re :=
    Complex.hasSum_re hsum.hasSum
  have ht' := (hs.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
  refine le_of_tendsto' ht' fun n => ?_
  have h1 := sum_re_trivTerm_le s M hσ hM n
  have h2 := H_nonneg s.im (2 * ((n : ℝ) + 1)) (by positivity)
  have h3 := H_two_le s.im ht
  have h4 : M / 4 * (1 - 1 / ((n : ℝ) + 1)) ≤ M / 4 := by
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith
  simp only [Function.comp]
  linarith

end ZetaMoments.OSb
