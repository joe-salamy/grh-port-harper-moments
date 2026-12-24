/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# MDb: pure calculus lemmas for the dyadic moment bound
-/

namespace ZetaMoments.MDb

open Real

/-- Choice of the parameters η, δ from k, ε. -/
theorem params (k ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ η δ : ℝ, 0 < η ∧ η < 1 ∧ 0 < δ ∧ (k + δ / 2) ^ 2 ≤ (1 - η) * (k ^ 2 + ε) ∧
      2 * k * η ≤ k ^ 2 + ε := by
  have hq : 0 < k ^ 2 + ε := by positivity
  refine ⟨min (ε / (2 * (k ^ 2 + ε))) ((k ^ 2 + ε) / (2 * k)), min 1 (ε / (2 * k + 1)),
    lt_min (by positivity) (by positivity), ?_, lt_min one_pos (by positivity), ?_, ?_⟩
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [div_lt_one (by positivity)]
    nlinarith
  · set η := min (ε / (2 * (k ^ 2 + ε))) ((k ^ 2 + ε) / (2 * k)) with hη
    set δ := min 1 (ε / (2 * k + 1)) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ * (2 * k + 1) ≤ ε := by
      have : δ ≤ ε / (2 * k + 1) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    have hη1 : η * (2 * (k ^ 2 + ε)) ≤ ε := by
      have : η ≤ ε / (2 * (k ^ 2 + ε)) := min_le_left _ _
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith
  · have : min (ε / (2 * (k ^ 2 + ε))) ((k ^ 2 + ε) / (2 * k)) ≤ (k ^ 2 + ε) / (2 * k) :=
      min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith

/-- Completing the square: the Gaussian layer exponent is dominated by a geometric one. -/
theorem gauss_exp_le (k δ b W V j q : ℝ) (hb : 0 < b) (hW : 0 < W) (hδ : 0 ≤ δ)
    (hq : (k + δ / 2) ^ 2 ≤ b * q) (hjV : j ≤ V) :
    2 * k * (V + 1) + (-b * V ^ 2 / W) ≤ 2 * k + q * W - δ * j := by
  have key : (k + δ / 2) ^ 2 * W / b - 2 * (k + δ / 2) * V + b * V ^ 2 / W
      = ((k + δ / 2) * W - b * V) ^ 2 / (b * W) := by
    field_simp
    ring
  have h0 : 0 ≤ ((k + δ / 2) * W - b * V) ^ 2 / (b * W) := by positivity
  have h1 : (k + δ / 2) ^ 2 * W / b ≤ q * W := by
    rw [div_le_iff₀ hb]
    nlinarith
  have h2 : δ * j ≤ δ * V := mul_le_mul_of_nonneg_left hjV hδ
  have h3 : -b * V ^ 2 / W = -(b * V ^ 2 / W) := by ring
  rw [h3]
  nlinarith

end ZetaMoments.MDb
