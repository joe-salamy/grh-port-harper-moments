/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic

@[expose] public section

namespace ZetaMoments.HDa

open Complex

/-- Truncation: if |z| ≤ J/100 then |exp z| ≤ (1 + e^{-J}) |expTrunc J z|. -/
theorem norm_exp_le_trunc (J : ℕ) (z : ℂ) (h : ‖z‖ ≤ (J : ℝ) / 100) :
    ‖Complex.exp z‖ ≤ (1 + Real.exp (-(J : ℝ))) * ‖expTrunc J z‖ := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have h1 : ‖Complex.exp z - expTrunc J z‖ ≤ ‖z‖ ^ (J+1) / ((J+1).factorial : ℝ) * 2 := by
    unfold expTrunc
    apply Complex.exp_bound'
    rw [div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have h2 : ‖z‖ ^ (J+1) / ((J+1).factorial : ℝ) ≤ Real.exp J / 100 ^ (J+1) := by
    have h3 := Real.pow_div_factorial_le_exp (100 * ‖z‖) (by positivity) (J+1)
    have h4 : Real.exp (100 * ‖z‖) ≤ Real.exp J := Real.exp_le_exp.mpr (by linarith)
    rw [le_div_iff₀ (by positivity)]
    calc ‖z‖ ^ (J+1) / ((J+1).factorial : ℝ) * 100 ^ (J+1)
        = (100 * ‖z‖) ^ (J+1) / ((J+1).factorial : ℝ) := by rw [mul_pow]; ring
      _ ≤ Real.exp (100 * ‖z‖) := h3
      _ ≤ Real.exp J := h4
  have ha3 : Real.exp (J:ℝ) ≤ 3 ^ J := by
    have e : Real.exp (J:ℝ) = Real.exp 1 ^ J := by rw [← Real.exp_nat_mul, mul_one]
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) J
  have hb3 : Real.exp ((J:ℝ) / 100) ≤ 3 ^ J :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) ha3
  have hapos : 0 < Real.exp (J:ℝ) := Real.exp_pos _
  have hbpos : 0 < Real.exp ((J:ℝ) / 100) := Real.exp_pos _
  have hab : 4 * Real.exp (J:ℝ) * Real.exp (J:ℝ) * Real.exp ((J:ℝ) / 100) ≤ 100 ^ (J+1) := by
    have h27 : (3:ℝ) ^ J * 3 ^ J * 3 ^ J = 27 ^ J := by rw [← mul_pow, ← mul_pow]; norm_num
    have h100 : (27:ℝ) ^ J ≤ 100 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) J
    have h3J : (0:ℝ) < 3 ^ J := by positivity
    have hmul : Real.exp (J:ℝ) * Real.exp (J:ℝ) * Real.exp ((J:ℝ) / 100) ≤ 3 ^ J * 3 ^ J * 3 ^ J := by
      gcongr
    have h100pos : (0:ℝ) < 100 ^ J := by positivity
    rw [pow_succ]
    nlinarith
  have hnum : 2 * (Real.exp J / 100 ^ (J+1) * 2)
      ≤ Real.exp (-(J:ℝ)) * Real.exp (-((J:ℝ) / 100)) := by
    rw [Real.exp_neg, Real.exp_neg, ← mul_inv, ← one_div, le_div_iff₀ (by positivity)]
    calc 2 * (Real.exp J / 100 ^ (J+1) * 2) * (Real.exp J * Real.exp ((J:ℝ) / 100))
        = (4 * Real.exp (J:ℝ) * Real.exp (J:ℝ) * Real.exp ((J:ℝ) / 100)) / 100 ^ (J+1) := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact hab
  have hm : Real.exp (-((J:ℝ) / 100)) ≤ ‖Complex.exp z‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h5 := Complex.abs_re_le_norm z
    have h6 := neg_abs_le z.re
    linarith
  have hε0 : 0 < Real.exp (-(J:ℝ)) := Real.exp_pos _
  have hε1 : Real.exp (-(J:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ : ‖Complex.exp z‖ - ‖expTrunc J z‖ ≤ ‖Complex.exp z - expTrunc J z‖ := norm_sub_norm_le _ _
  have hδ0 : 0 ≤ ‖Complex.exp z - expTrunc J z‖ := norm_nonneg _
  have hY0 : 0 ≤ ‖expTrunc J z‖ := norm_nonneg _
  have e1 : Real.exp (-(J:ℝ)) * Real.exp (-((J:ℝ) / 100)) ≤ Real.exp (-(J:ℝ)) * ‖Complex.exp z‖ :=
    mul_le_mul_of_nonneg_left hm hε0.le
  have e2 : Real.exp (-(J:ℝ)) * ‖Complex.exp z - expTrunc J z‖ ≤ 1 * ‖Complex.exp z - expTrunc J z‖ :=
    mul_le_mul_of_nonneg_right hε1 hδ0
  have e3 : Real.exp (-(J:ℝ)) * (‖Complex.exp z‖ - ‖Complex.exp z - expTrunc J z‖)
      ≤ Real.exp (-(J:ℝ)) * ‖expTrunc J z‖ := mul_le_mul_of_nonneg_left (by linarith) hε0.le
  have e4 : ‖Complex.exp z - expTrunc J z‖ ≤ Real.exp J / 100 ^ (J+1) * 2 := by linarith
  linarith

/-- exp(2k Re G) ≤ (1+e^{-J})² |expTrunc J (kG)|² when |G| ≤ θ and 100kθ ≤ J. -/
theorem exp_re_le_trunc {k θ : ℝ} (hk : 0 ≤ k) (J : ℕ) (G : ℂ) (hG : ‖G‖ ≤ θ)
    (hJ : 100 * k * θ ≤ J) :
    Real.exp (2 * k * G.re) ≤ (1 + Real.exp (-(J : ℝ))) ^ 2 * ‖expTrunc J ((k : ℂ) * G)‖ ^ 2 := by
  have hz : ‖(k:ℂ) * G‖ ≤ (J:ℝ) / 100 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk]
    have := mul_le_mul_of_nonneg_left hG hk
    linarith
  have h := norm_exp_le_trunc J _ hz
  have e : Real.exp (2 * k * G.re) = ‖Complex.exp ((k:ℂ) * G)‖ ^ 2 := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul, Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  rw [e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem continuous_expTrunc (J : ℕ) : Continuous (expTrunc J) := by
  unfold expTrunc
  exact continuous_finsetSum _ (fun j _ => (continuous_pow j).div_const _)

end ZetaMoments.HDa
