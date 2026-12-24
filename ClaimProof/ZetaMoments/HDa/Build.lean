/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Ctx

@[expose] public section

namespace ZetaMoments.HDa

/-- The threshold constant K. -/
theorem exists_K (k : ℝ) {P : ℝ} (hP : 0 ≤ P) : ∃ K : ℝ, 2 ≤ K ∧
    8 ≤ K ^ 2 * Real.exp (-(4 * k ^ 2 + 2)) ∧
    P ≤ 8 * K ^ 2 * Real.exp (-(16 * (8 * k + 1))) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = 2 + 8 * Real.exp (4 * k ^ 2 + 2) + P * Real.exp (16 * (8 * k + 1)) := ⟨_, rfl⟩
  have hD0 := Real.exp_pos (4 * k ^ 2 + 2)
  have hPe : 0 ≤ P * Real.exp (16 * (8 * k + 1)) := mul_nonneg hP (Real.exp_pos _).le
  have hK2 : 2 ≤ K := by rw [hK]; linarith
  have hKsq : K ≤ K ^ 2 := by nlinarith
  have hK8a : 8 * Real.exp (4 * k ^ 2 + 2) ≤ K := by rw [hK]; linarith
  have hKPa : P * Real.exp (16 * (8 * k + 1)) ≤ K := by rw [hK]; linarith
  refine ⟨K, hK2, ?_, ?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hD0]
    linarith
  · rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    linarith

/-- The small constant c₀. -/
theorem exists_c0 {k K : ℝ} (hk : 0 < k) (hK : 0 < K) : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 8 ∧
    3200 * k * K * c₀ ≤ 1 ∧ c₀ ≤ 50 * k * K := by
  refine ⟨min (1 / 8) (min (1 / (3200 * k * K)) (50 * k * K)),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_,
    (min_le_right _ _).trans (min_le_right _ _)⟩
  have h : min (1 / 8) (min (1 / (3200 * k * K)) (50 * k * K)) ≤ 1 / (3200 * k * K) :=
    (min_le_right _ _).trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at h
  linarith

theorem asymp {k W L : ℝ} (hk : 0 < k) (hW5 : 5 ≤ W) (hWa : 24 * (4 * k ^ 2 + 2) ≤ W)
    (hWb : 96 * (1 + 8 * k) ≤ W) (hLW : L = Real.exp W) :
    W ^ 2 ≤ L ∧ (4 * k ^ 2 + 2) * W ^ 3 ≤ L ∧ Real.log 2 + 4 * k * (W + 1) ≤ L / 4 := by
  have hW0 : 0 ≤ W := by linarith
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have hexp : W ^ 4 / 24 ≤ L := by
    have h := Real.pow_div_factorial_le_exp W hW0 4
    rw [h24] at h
    rw [hLW]
    exact h
  have hW2 : 24 ≤ W ^ 2 := by nlinarith
  have hW21 : 0 ≤ W ^ 2 - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hW2 (sq_nonneg W)
    have e : W ^ 2 * W ^ 2 = W ^ 4 := by ring
    linarith
  · have h := mul_le_mul_of_nonneg_right hWa (pow_nonneg hW0 3)
    have e : W * W ^ 3 = W ^ 4 := by ring
    linarith
  · have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h0 := mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ W - 1)
    have h1 : 4 * k * (W + 1) ≤ 8 * k * W := by linarith
    have h3 := mul_nonneg hW0 hW21
    have hW3 : W ≤ W ^ 3 := by
      have e : W * (W ^ 2 - 1) = W ^ 3 - W := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right (hWb.trans hW3) hW0
    have e : W ^ 3 * W = W ^ 4 := by ring
    have h4 : 96 * (1 + 8 * k) * W = 96 * W + 768 * (k * W) := by ring
    have h5 : 8 * k * W = 8 * (k * W) := by ring
    linarith

/-- For T beyond an explicit threshold, the parameters of the argument exist. -/
theorem exists_ctx {k K c₀ CMU T : ℝ} (hk : 0 < k) (hK : 2 ≤ K) (hc0 : 0 < c₀)
    (hc1 : c₀ ≤ 1 / 8) (hc2 : 3200 * k * K * c₀ ≤ 1) (hc3 : c₀ ≤ 50 * k * K) (hCMU : 0 ≤ CMU)
    (hT : Real.exp (Real.exp (5 + 24 * (4 * k ^ 2 + 2) + 96 * (1 + 8 * k) + CMU + 1 / c₀)) ≤ T) :
    ∃ c : Ctx, c.k = k ∧ c.K = K ∧ c.c₀ = c₀ ∧ c.T = T ∧ CMU ≤ c.W := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hLe := (Real.le_log_iff_exp_le hT0).mpr hT
  have hL0 : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hLe
  have hW' := (Real.le_log_iff_exp_le hL0).mpr hLe
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
  rw [← hLdef] at hW' hL0
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = Real.log L := ⟨_, rfl⟩
  rw [← hWdef] at hW'
  have hLW : L = Real.exp W := by rw [hWdef, Real.exp_log hL0]
  have hTL : T = Real.exp L := by rw [hLdef, Real.exp_log hT0]
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  have hinvc : 0 < 1 / c₀ := by positivity
  have hW5 : 5 ≤ W := by linarith
  have hWa : 24 * (4 * k ^ 2 + 2) ≤ W := by linarith
  have hWb : 96 * (1 + 8 * k) ≤ W := by linarith
  have hWc : CMU ≤ W := by linarith
  have hWd : 1 / c₀ ≤ W := by linarith
  obtain ⟨hL2, hE6, hE4⟩ := asymp hk hW5 hWa hWb hLW
  have hc0W : 1 ≤ c₀ * W := by
    rw [div_le_iff₀ hc0] at hWd
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊c₀ * W⌋₊ := ⟨_, rfl⟩
  have hNpos : N ≠ 0 := by rw [hN]; exact (Nat.floor_pos.mpr hc0W).ne'
  have hN1 : (N : ℝ) ≤ c₀ * W := by rw [hN]; exact Nat.floor_le (by linarith)
  have hN2 : c₀ * W < (N : ℝ) + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have hn1 : (2 : ℝ) ^ (Nat.log 2 N) ≤ c₀ * W := by
    have h := Nat.pow_log_le_self 2 hNpos
    have h' : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h
    linarith
  have hn2 : c₀ * W < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    have h := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N)
    have h' : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by exact_mod_cast h
    linarith
  have hW2 : 2 ≤ W := by linarith
  exact ⟨{ k := k, K := K, c₀ := c₀, W := W, L := L, T := T, n := Nat.log 2 N, hk := hk,
           hK := hK, hc0 := hc0, hc1 := hc1, hc2 := hc2, hc3 := hc3, hW := hW2,
           hn1 := hn1, hn2 := hn2, hLW := hLW, hTL := hTL, hL2 := hL2, hE4 := hE4,
           hE6 := hE6 }, rfl, rfl, rfl, rfl, hWc⟩

end ZetaMoments.HDa
