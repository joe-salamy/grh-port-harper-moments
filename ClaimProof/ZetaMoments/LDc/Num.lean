/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# LDc: elementary real-analysis estimates (factorial / exponential bounds)
-/

namespace ZetaMoments.LDc
open Real

/-- `e ≤ (1+1/m)^(m+1)` in the form `e * m^(m+1) ≤ (m+1)^(m+1)`. -/
lemma exp_one_mul_pow_le (m : ℕ) (hm : 1 ≤ m) :
    exp 1 * (m : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) ^ (m + 1) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : (1:ℝ) / (m + 1) ≤ Real.log (((m:ℝ) + 1) / m) := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < m / (m + 1) by positivity)
    have h2 : Real.log (((m:ℝ) + 1) / m) = - Real.log ((m:ℝ) / (m + 1)) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : (m:ℝ) / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
    linarith
  have h4 : exp 1 ≤ (((m:ℝ) + 1) / m) ^ (m + 1) := by
    have h5 : (1:ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log (((m:ℝ) + 1) / m) := by
      have h6 : (1:ℝ) = ((m + 1 : ℕ) : ℝ) * (1 / ((m:ℝ) + 1)) := by push_cast; field_simp
      calc (1:ℝ) = ((m + 1 : ℕ) : ℝ) * (1 / ((m:ℝ) + 1)) := h6
        _ ≤ _ := by gcongr
    calc exp 1 ≤ exp (((m + 1 : ℕ) : ℝ) * Real.log (((m:ℝ) + 1) / m)) := exp_le_exp.2 h5
      _ = (((m:ℝ) + 1) / m) ^ (m + 1) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [div_pow, le_div_iff₀ (by positivity)] at h4
  exact h4

/-- Stirling-type upper bound `m! ≤ e m (m/e)^m`. -/
lemma factorial_le_stirling (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) * exp m ≤ exp 1 * m * (m : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h := exp_one_mul_pow_le m hm
    rw [Nat.factorial_succ]; push_cast
    rw [Real.exp_add]
    calc ((m:ℝ) + 1) * m.factorial * (exp m * exp 1)
        = (m + 1) * exp 1 * (m.factorial * exp m) := by ring
      _ ≤ (m + 1) * exp 1 * (exp 1 * m * (m:ℝ)^m) := by gcongr
      _ = (m + 1) * exp 1 * (exp 1 * (m:ℝ)^(m+1)) := by ring
      _ ≤ (m + 1) * exp 1 * ((m:ℝ) + 1)^(m+1) := by gcongr
      _ = _ := by ring

/-- Gaussian-regime bound: with `m = ⌊ν'⌋`, `ν' ≤ ν`: `m!/ν^m ≤ (e²/δ) e^{-(1-δ)ν'}`. -/
lemma gauss_bound {ν ν' δ : ℝ} (hν' : 0 ≤ ν') (hνν' : ν' ≤ ν) (hν : 0 < ν) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ((⌊ν'⌋₊).factorial : ℝ) / ν ^ ⌊ν'⌋₊ ≤ exp 2 / δ * exp (-(1 - δ) * ν') := by
  set m := ⌊ν'⌋₊ with hm
  have hmle : (m:ℝ) ≤ ν' := Nat.floor_le hν'
  have hlt : ν' < m + 1 := Nat.lt_floor_add_one ν'
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]
    have hν1 : ν' < 1 := by simpa [h0] using hlt
    have h1 : exp (-(1:ℝ)) ≤ exp (-(1 - δ) * ν') := exp_le_exp.2 (by nlinarith)
    have h2 : exp 2 ≤ exp 2 / δ := by rw [le_div_iff₀ hδ]; nlinarith [exp_pos 2]
    have h3 : (1:ℝ) ≤ exp 2 / δ * exp (-(1 - δ) * ν') :=
      calc (1:ℝ) = exp 0 := by simp
        _ ≤ exp (2 + -1) := exp_le_exp.2 (by norm_num)
        _ = exp 2 * exp (-1) := exp_add _ _
        _ ≤ exp 2 / δ * exp (-(1 - δ) * ν') := by gcongr
    simpa using h3
  · have hst := factorial_le_stirling m hpos
    have hm0 : (0:ℝ) < m := by exact_mod_cast hpos
    have h1 : (m.factorial : ℝ) ≤ exp 1 * m * (m:ℝ)^m * exp (-(m:ℝ)) := by
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]; exact hst
    have h3 : (m.factorial:ℝ) / ν^m ≤ exp 1 * m * exp (-(m:ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      calc (m.factorial:ℝ) ≤ exp 1 * m * (m:ℝ)^m * exp (-(m:ℝ)) := h1
        _ ≤ exp 1 * m * ν^m * exp (-(m:ℝ)) := by gcongr; linarith
        _ = _ := by ring
    have h4 : exp (-(m:ℝ)) ≤ exp (1 - ν') := exp_le_exp.2 (by linarith)
    have h5 : ν' ≤ exp (δ * ν') / δ := by
      rw [le_div_iff₀ hδ]; have := add_one_le_exp (δ * ν'); nlinarith
    have h6 : exp 2 * exp (-(1 - δ) * ν') = exp 1 * exp (δ * ν') * exp (1 - ν') := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
    calc (m.factorial:ℝ) / ν^m ≤ exp 1 * m * exp (-(m:ℝ)) := h3
      _ ≤ exp 1 * (exp (δ * ν') / δ) * exp (1 - ν') := by gcongr; linarith
      _ = (exp 1 * exp (δ * ν') * exp (1 - ν')) / δ := by ring
      _ = exp 2 / δ * exp (-(1 - δ) * ν') := by rw [← h6]; ring

/-- Exponential-regime bound: with `m = ⌊V/(2A)⌋` and small variance `D`,
`m! D^m / (η'V)^{2m} ≤ e^{2Aκ} e^{-κV}`. -/
lemma expo_bound {κ A V η' D : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hV : 0 < V) (hη' : 0 < η')
    (hD : 0 ≤ D) (hDV : D ≤ 2 * A * η' ^ 2 * V * exp (-(2 * A * κ))) :
    ((⌊V / (2 * A)⌋₊).factorial : ℝ) * D ^ ⌊V / (2 * A)⌋₊ / (η' * V) ^ (2 * ⌊V / (2 * A)⌋₊)
      ≤ exp (2 * A * κ) * exp (-κ * V) := by
  set m := ⌊V / (2 * A)⌋₊ with hm
  have hmle : (m:ℝ) ≤ V / (2 * A) := Nat.floor_le (by positivity)
  have hlt : V / (2 * A) < m + 1 := Nat.lt_floor_add_one _
  have hfac : (m.factorial : ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  have hU : 0 < η' * V := by positivity
  have hr : (m:ℝ) * D / (η' * V)^2 ≤ exp (-(2 * A * κ)) := by
    rw [div_le_iff₀ (by positivity)]
    calc (m:ℝ) * D ≤ V / (2 * A) * (2 * A * η' ^ 2 * V * exp (-(2 * A * κ))) := by gcongr
      _ = exp (-(2 * A * κ)) * (η' * V)^2 := by field_simp
  have hV2 : V < (m + 1) * (2 * A) := (div_lt_iff₀ (by positivity)).1 hlt
  calc (m.factorial : ℝ) * D ^ m / (η' * V) ^ (2 * m)
      ≤ (m:ℝ)^m * D^m / (η' * V)^(2*m) := by gcongr
    _ = ((m:ℝ) * D / (η' * V)^2)^m := by rw [pow_mul, div_pow, mul_pow (m:ℝ) D m]
    _ ≤ (exp (-(2 * A * κ)))^m := by gcongr
    _ = exp ((m:ℝ) * (-(2 * A * κ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ exp (2 * A * κ + -κ * V) := exp_le_exp.2 (by nlinarith [mul_lt_mul_of_pos_left hV2 hκ])
    _ = _ := exp_add _ _

/-- Combined bound for the small-prime polynomial: one moment order
`m = ⌊min(ν, BV)⌋`, `ν = (θV)²/W⁺`, yields the Gaussian plus the exponential term. -/
lemma gauss_final {η δ θ κ B V W Wp : ℝ} {m : ℕ} (hV : 0 < V) (hW : 0 < W) (hWp : 0 < Wp)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) (hB : 0 < B)
    (h1 : (1 - η) * Wp ≤ (1 - δ) * θ ^ 2 * W) (h2 : κ ≤ (1 - δ) * B)
    (hm : m = ⌊min ((θ * V) ^ 2 / Wp) (B * V)⌋₊) :
    (m.factorial : ℝ) * Wp ^ m / (θ * V) ^ (2 * m)
      ≤ exp 2 / δ * (exp (-(1 - η) * V ^ 2 / W) + exp (-κ * V)) := by
  set ν := (θ * V) ^ 2 / Wp with hν
  have hνpos : 0 < ν := by positivity
  have hν'0 : 0 ≤ min ν (B * V) := le_min hνpos.le (by positivity)
  have hgb := gauss_bound hν'0 (min_le_left _ _) hνpos hδ hδ1
  rw [← hm] at hgb
  have heq : (m.factorial : ℝ) * Wp ^ m / (θ * V) ^ (2 * m) = (m.factorial : ℝ) / ν ^ m := by
    rw [hν, div_pow, pow_mul]; field_simp
  rw [heq]
  refine hgb.trans ?_
  have hc : 0 ≤ exp 2 / δ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hc
  rcases le_total ν (B * V) with h | h
  · rw [min_eq_left h]
    have : exp (-(1 - δ) * ν) ≤ exp (-(1 - η) * V ^ 2 / W) := by
      apply exp_le_exp.2
      have h3 : (1 - η) * V ^ 2 / W ≤ (1 - δ) * ν := by
        rw [hν, div_le_iff₀ hW]
        have h4 : (1 - δ) * ((θ * V) ^ 2 / Wp) * W = ((1 - δ) * θ ^ 2 * W) * V ^ 2 / Wp := by
          field_simp
        rw [h4, le_div_iff₀ hWp]
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg V)]
      have h5 : -(1 - η) * V ^ 2 / W = -((1 - η) * V ^ 2 / W) := by ring
      rw [h5]; linarith
    linarith [exp_pos (-κ * V)]
  · rw [min_eq_right h]
    have : exp (-(1 - δ) * (B * V)) ≤ exp (-κ * V) := by
      apply exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_right h2 hV.le]
    linarith [exp_pos (-(1 - η) * V ^ 2 / W)]

end ZetaMoments.LDc
