/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.LDc.Analytic
public import ClaimProof.ZetaMoments.LDc.Coeff

@[expose] public section

/-!
# LDc: pointwise consequences of the Proposition (hLZ) and the splitting (hSP)
-/

namespace ZetaMoments.LDc
open Complex

lemma soundPoly_two (s : ℂ) : soundPoly 2 s = 0 := by
  unfold soundPoly
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_Icc] at hn
  have h2 : ⌊(2:ℝ)⌋₊ = 2 := by norm_num
  rw [h2] at hn
  obtain ⟨h1, h2'⟩ := hn
  interval_cases n
  · simp
  · simp

/-- For large `T`, `|ζ(1/2+it)| < T²` on `[T, 2T]`. -/
lemma zeta_lt_of_large (hLZ : LogZetaUpperBound) :
    ∃ L₂ T₂ : ℝ, ∀ T t : ℝ, T₂ ≤ T → L₂ ≤ Real.log T → T ≤ t → t ≤ 2 * T →
      ‖riemannZeta (1 / 2 + t * I)‖ < Real.exp (2 * Real.log T) := by
  obtain ⟨C, T₁, h⟩ := hLZ 1
  have hl2 : (0.69:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hd : 0 < 2 * Real.log 2 - 1 := by linarith
  refine ⟨|C| / (2 * Real.log 2 - 1) + 1, max T₁ 2, ?_⟩
  intro T t hT hL ht1 ht2
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT2 : (2:ℝ) ≤ T := (le_max_right _ _).trans hT
  have hexp : Real.exp (-1) ≤ (1:ℝ) + 1 ^ 2 / 2 := by
    have : Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.2 (by norm_num)
    rw [Real.exp_zero] at this; linarith
  have h1 := h T t 2 1 hT1 ht1 ht2 le_rfl (by nlinarith) one_pos le_rfl hexp
  rw [soundPoly_two] at h1
  refine lt_of_le_of_lt h1 (Real.exp_lt_exp.2 ?_)
  have h3 : (2 * Real.log 2 - 1) * (|C| / (2 * Real.log 2 - 1) + 1)
      = |C| + (2 * Real.log 2 - 1) := by field_simp
  have h4 := mul_le_mul_of_nonneg_left hL hd.le
  rw [h3] at h4
  have h5 : (0:ℂ).re + (1 + 1) / 2 * (Real.log T / Real.log 2) + C / Real.log 2
      = (Real.log T + C) / Real.log 2 := by
    simp only [Complex.zero_re]; ring
  rw [h5, div_lt_iff₀ (by linarith)]
  nlinarith [le_abs_self C]

/-- The pointwise inequality behind the union bound. -/
lemma pointwise (hLZ : LogZetaUpperBound) (hSP : SoundPolySplit) :
    ∃ C₀ T₁ : ℝ, 0 ≤ C₀ ∧ ∀ T t x V : ℝ, T₁ ≤ T → T ≤ t → t ≤ 2 * T → 2 ≤ x → x ≤ T ^ 2 →
      Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖ →
      V ≤ (dpoly (primesUpTo x) (cP x (1 / 2 + 1 / Real.log x)) t).re
        + (dpoly (primesUpTo (Real.sqrt x)) (cQ x (1 / 2 + 1 / Real.log x)) (2 * t)).re
        + Real.log T / Real.log x + C₀ := by
  obtain ⟨C, T₁, h⟩ := hLZ 1
  obtain ⟨Cs, hs⟩ := hSP
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨|C| / Real.log 2 + |Cs|, T₁, by positivity, ?_⟩
  intro T t x V hT ht1 ht2 hx hx2 hV
  have hexp : Real.exp (-1) ≤ (1:ℝ) + 1 ^ 2 / 2 := by
    have : Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.2 (by norm_num)
    rw [Real.exp_zero] at this; linarith
  have h1 := Real.exp_le_exp.1 (hV.trans (h T t x 1 hT ht1 ht2 hx hx2 one_pos le_rfl hexp))
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx0 : 0 < Real.log x := lt_of_lt_of_le hl2 hlx
  have hre : ((((1 / 2 + 1 / Real.log x : ℝ)) : ℂ) + t * I).re = 1 / 2 + 1 / Real.log x := by
    simp
  have hs' := hs x ((((1 / 2 + 1 / Real.log x : ℝ)) : ℂ) + t * I) hx (by
    rw [hre]; have : 0 ≤ 1 / Real.log x := by positivity
    linarith)
  rw [primePart_eq x _ t (by linarith), squarePart_eq x _ t] at hs'
  have h2 := (Complex.re_le_norm _).trans hs'
  simp only [Complex.sub_re] at h2
  have h3 : C / Real.log x ≤ |C| / Real.log 2 :=
    (div_le_div_of_nonneg_right (le_abs_self C) hlx0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg C) hl2 hlx)
  have h4 : (1 + 1) / 2 * (Real.log T / Real.log x) = Real.log T / Real.log x := by ring
  rw [h4] at h1
  linarith [le_abs_self Cs]

end ZetaMoments.LDc
