/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.LZa.Path

@[expose] public section

/-!
# LZa: limits as `σ → ∞` along `σ + i t`
`ζ → 1`, `ζ'/ζ → 0`, `soundPoly → 0`.
-/

namespace ZetaMoments.LZa

open Complex Filter Topology ArithmeticFunction ZetaMoments

private lemma div_bound_aux (a b c y : ℝ) (ha : 0 < a) (hc : 0 < c) (hcb : c ≤ b) (hy : 0 ≤ y) :
    y / (a * b) ≤ c⁻¹ * (y / a) := by
  have hane : a ≠ 0 := ha.ne'
  have hcne : c ≠ 0 := hc.ne'
  calc y / (a * b) ≤ y / (a * c) :=
        div_le_div_of_nonneg_left hy (mul_pos ha hc) (mul_le_mul_of_nonneg_left hcb ha.le)
    _ = c⁻¹ * (y / a) := by field_simp

/-- A Dirichlet series with vanishing first coefficient decays like `2^{-σ}`. -/
lemma norm_LSeries_le {f : ℕ → ℂ} (hf1 : f 1 = 0) (hf : LSeriesSummable f 2) {s : ℂ}
    (hs : 2 ≤ s.re) :
    ‖LSeries f s‖ ≤ (2 : ℝ) ^ (2 - s.re) * ∑' n, ‖LSeries.term f 2 n‖ := by
  have hsum : HasSum (fun n => (2 : ℝ) ^ (2 - s.re) * ‖LSeries.term f 2 n‖)
      ((2 : ℝ) ^ (2 - s.re) * ∑' n, ‖LSeries.term f 2 n‖) :=
    (hf.norm.hasSum).mul_left _
  refine tsum_of_norm_bounded hsum fun n => ?_
  have h2re : (2 : ℂ).re = 2 := by simp
  rw [LSeries.norm_term_eq f s n, LSeries.norm_term_eq f 2 n, h2re]
  rcases Nat.eq_zero_or_pos n with h0 | hn0
  · subst h0; simp
  rcases (show 1 ≤ n from hn0).eq_or_lt with h1 | h2
  · rw [← h1, hf1]
    simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have hnpos : (0 : ℝ) < n := by linarith
    have e1 : (n : ℝ) ^ s.re = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (s.re - 2) := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    have e2 : (2 : ℝ) ^ (2 - s.re) = ((2 : ℝ) ^ (s.re - 2))⁻¹ := by
      rw [← Real.rpow_neg (show (0 : ℝ) ≤ 2 by norm_num)]; congr 1; ring
    have h3 : (2 : ℝ) ^ (s.re - 2) ≤ (n : ℝ) ^ (s.re - 2) :=
      Real.rpow_le_rpow (by norm_num) hn2 (by linarith)
    have h4 : (0 : ℝ) < (2 : ℝ) ^ (s.re - 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h5 : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := Real.rpow_pos_of_pos hnpos _
    rw [if_neg hn0.ne', if_neg hn0.ne', e1, e2]
    exact div_bound_aux _ _ _ _ h5 h4 h3 (norm_nonneg _)

lemma tendsto_LSeries_pt {f : ℕ → ℂ} (hf1 : f 1 = 0) (hf : LSeriesSummable f 2) (t : ℝ) :
    Tendsto (fun σ : ℝ => LSeries f (pt t σ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun σ : ℝ => (2 : ℝ) ^ (2 - σ) * ∑' n, ‖LSeries.term f 2 n‖) atTop (𝓝 0) := by
    have h := (tendsto_rpow_const_sub (by norm_num : (1 : ℝ) < 2) 2).mul_const
      (∑' n, ‖LSeries.term f 2 n‖)
    rw [zero_mul] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun σ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with σ hσ
  have h := norm_LSeries_le hf1 hf (s := pt t σ) (by rw [pt_re]; exact hσ)
  rw [pt_re] at h
  exact h

lemma tendsto_zeta_pt (t : ℝ) :
    Tendsto (fun σ : ℝ => riemannZeta (pt t σ)) atTop (𝓝 1) := by
  have hδb : ∀ n : ℕ, n ≠ 0 → ‖LSeries.delta n‖ ≤ 1 := by
    intro n _
    by_cases h : n = 1 <;> simp [LSeries.delta, h]
  have hfb : ∀ n : ℕ, n ≠ 0 → ‖((1 : ℕ → ℂ) - LSeries.delta) n‖ ≤ 1 := by
    intro n _
    by_cases h : n = 1 <;> simp [LSeries.delta, h]
  have hf1 : ((1 : ℕ → ℂ) - LSeries.delta) 1 = 0 := by simp [LSeries.delta]
  have hf : LSeriesSummable ((1 : ℕ → ℂ) - LSeries.delta) 2 :=
    LSeriesSummable_of_bounded_of_one_lt_re hfb (by simp)
  have h := (tendsto_LSeries_pt hf1 hf t).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
  have hs : 1 < (pt t σ).re := by rw [pt_re]; exact hσ
  rw [LSeries_sub (LSeriesSummable_one_iff.2 hs) (LSeriesSummable_of_bounded_of_one_lt_re hδb hs),
    LSeries_one_eq_riemannZeta hs, LSeries_delta]
  simp

lemma tendsto_log_norm_zeta_pt (t : ℝ) :
    Tendsto (fun σ : ℝ => Real.log ‖riemannZeta (pt t σ)‖) atTop (𝓝 0) := by
  have h := (Real.continuousAt_log (x := ‖(1 : ℂ)‖) (by simp)).tendsto.comp (tendsto_zeta_pt t).norm
  rw [norm_one, Real.log_one] at h
  exact h

lemma tendsto_logDeriv_zeta_pt (t : ℝ) :
    Tendsto (fun σ : ℝ => logDeriv riemannZeta (pt t σ)) atTop (𝓝 0) := by
  have hf1 : (fun n : ℕ => (Λ n : ℂ)) 1 = 0 := by simp
  have hf : LSeriesSummable (fun n : ℕ => (Λ n : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp)
  have h := (tendsto_LSeries_pt hf1 hf t).neg
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
  have hs : 1 < (pt t σ).re := by rw [pt_re]; exact hσ
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, logDeriv_apply]
  ring

lemma tendsto_re_zero {f : ℝ → ℂ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun u => (f u).re) atTop (𝓝 0) := by
  have h' := (Complex.continuous_re.tendsto 0).comp h
  rw [Complex.zero_re] at h'
  exact h'

lemma tendsto_soundPoly_pt (x t : ℝ) :
    Tendsto (fun σ : ℝ => soundPoly x (pt t σ)) atTop (𝓝 0) := by
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, Tendsto (fun σ : ℝ =>
      (Λ n : ℂ) / ((n : ℂ) ^ (pt t σ) * (Real.log n : ℂ)) *
        ((Real.log (x / n) / Real.log x : ℝ) : ℂ)) atTop (𝓝 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    rcases hn1.eq_or_lt with h | h
    · have e1 : (Λ n : ℂ) = 0 := by rw [← h]; simp
      simp only [e1, zero_div, zero_mul]
      exact tendsto_const_nhds
    · have hcpow : Tendsto (fun σ : ℝ => ((n : ℂ) ^ (pt t σ))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hn2 : (1 : ℝ) < n := by exact_mod_cast h
        refine (tendsto_rpow_const_sub hn2 0).congr fun σ => ?_
        rw [norm_inv, Complex.norm_natCast_cpow_of_pos (by omega), pt_re, zero_sub,
          Real.rpow_neg (Nat.cast_nonneg n)]
      have h' := hcpow.const_mul
        ((Λ n : ℂ) / (Real.log n : ℂ) * ((Real.log (x / n) / Real.log x : ℝ) : ℂ))
      rw [mul_zero] at h'
      refine h'.congr fun σ => ?_
      ring
  have h := tendsto_finsetSum (Finset.Icc 1 ⌊x⌋₊) hterm
  rw [Finset.sum_const_zero] at h
  exact h

end ZetaMoments.LZa
