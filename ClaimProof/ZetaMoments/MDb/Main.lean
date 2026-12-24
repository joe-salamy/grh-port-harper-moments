/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.MDb.Calc
public import ClaimProof.ZetaMoments.MDb.Layers

@[expose] public section

/-!
# MDb: MomentDyadic from LargeDeviation
-/

namespace ZetaMoments.MDb

open Real MeasureTheory Set
open Complex (I)

theorem continuous_norm_zeta :
    Continuous (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖) := by
  refine continuous_norm.comp (continuous_iff_continuousAt.2 fun t => ?_)
  have h1 : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  exact ContinuousAt.comp' (f := fun t : ℝ => (1 / 2 + (t : ℂ) * I)) (g := riemannZeta)
    (differentiableAt_riemannZeta h1).continuousAt (by fun_prop)

theorem momentDyadic (hLD : ZetaMoments.LargeDeviation) : ZetaMoments.MomentDyadic := by
  intro k ε hk hε
  obtain ⟨η, δ, hη0, hη1, hδ, hE, hη2⟩ := params k ε hk hε
  obtain ⟨C₀, T₁, h⟩ := hLD (2 * k + 1) η (by positivity) hη0 hη1
  have hr1 : exp (-δ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hr2 : exp (-1 : ℝ) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hr1' : 0 < (1 - exp (-δ))⁻¹ := inv_pos.2 (by linarith)
  have hr2' : 0 < (1 - exp (-1 : ℝ))⁻¹ := inv_pos.2 (by linarith)
  refine ⟨1 + |C₀| * exp (2 * k) * ((1 - exp (-δ))⁻¹ + (1 - exp (-1 : ℝ))⁻¹), max T₁ (exp 2),
    fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : exp 2 ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (exp_pos _) hTe
  have hL : 2 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hTe
  have hL0 : 0 < Real.log T := by linarith
  have hW : 0 < Real.log (Real.log T) := Real.log_pos (by linarith)
  have hD : Real.log T ^ (k ^ 2 + ε) = exp ((k ^ 2 + ε) * Real.log (Real.log T)) := by
    rw [Real.rpow_def_of_pos hL0, mul_comm]
  have hD1 : 1 ≤ exp ((k ^ 2 + ε) * Real.log (Real.log T)) :=
    Real.one_le_exp (by positivity)
  set W := Real.log (Real.log T) with hWdef
  set D := exp ((k ^ 2 + ε) * W) with hDdef
  set M := |C₀| * T * exp (2 * k) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hS : HasSum (fun j : ℕ => M * (D * exp (-δ) ^ j + exp (-1 : ℝ) ^ j))
      (M * (D * (1 - exp (-δ))⁻¹ + (1 - exp (-1 : ℝ))⁻¹)) :=
    (((hasSum_geometric_of_lt_one (exp_nonneg _) hr1).mul_left D).add
      (hasSum_geometric_of_lt_one (exp_nonneg _) hr2)).mul_left M
  have hmeas : ∀ j : ℕ, exp (2 * k * (η * W + j + 1)) *
      (volume {t : ℝ | t ∈ Icc T (2 * T) ∧
        exp (η * W + j) ≤ ‖riemannZeta (1 / 2 + t * I)‖}).toReal
        ≤ M * (D * exp (-δ) ^ j + exp (-1 : ℝ) ^ j) := by
    intro j
    have hV : η * W ≤ η * W + j := by simp
    have hjV : (j : ℝ) ≤ η * W + j := by nlinarith
    have hb := h T (η * W + j) hT1 hV
    have hpos : 0 ≤ T * (exp (-(1 - η) * (η * W + j) ^ 2 / W) + exp (-(2 * k + 1) * (η * W + j))) := by
      positivity
    have hb' : (volume {t : ℝ | t ∈ Icc T (2 * T) ∧
        exp (η * W + j) ≤ ‖riemannZeta (1 / 2 + t * I)‖}).toReal ≤
        |C₀| * (T * (exp (-(1 - η) * (η * W + j) ^ 2 / W) + exp (-(2 * k + 1) * (η * W + j)))) := by
      refine le_trans hb ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hpos
    have e1 : exp (2 * k * (η * W + j + 1)) * exp (-(1 - η) * (η * W + j) ^ 2 / W)
        ≤ exp (2 * k) * (D * exp (-δ) ^ j) := by
      rw [← Real.exp_add, hDdef, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have := gauss_exp_le k δ (1 - η) W (η * W + j) j (k ^ 2 + ε) (by linarith) hW hδ.le hE hjV
      linarith
    have e2 : exp (2 * k * (η * W + j + 1)) * exp (-(2 * k + 1) * (η * W + j))
        ≤ exp (2 * k) * exp (-1 : ℝ) ^ j := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    calc exp (2 * k * (η * W + j + 1)) * (volume {t : ℝ | t ∈ Icc T (2 * T) ∧
          exp (η * W + j) ≤ ‖riemannZeta (1 / 2 + t * I)‖}).toReal
        ≤ exp (2 * k * (η * W + j + 1)) * (|C₀| * (T * (exp (-(1 - η) * (η * W + j) ^ 2 / W)
            + exp (-(2 * k + 1) * (η * W + j))))) :=
          mul_le_mul_of_nonneg_left hb' (exp_nonneg _)
      _ = |C₀| * T * (exp (2 * k * (η * W + j + 1)) * exp (-(1 - η) * (η * W + j) ^ 2 / W)
            + exp (2 * k * (η * W + j + 1)) * exp (-(2 * k + 1) * (η * W + j))) := by ring
      _ ≤ |C₀| * T * (exp (2 * k) * (D * exp (-δ) ^ j) + exp (2 * k) * exp (-1 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (add_le_add e1 e2) (by positivity)
      _ = M * (D * exp (-δ) ^ j + exp (-1 : ℝ) ^ j) := by rw [hMdef]; ring
  have hmain := layer_bound (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖)
    continuous_norm_zeta.measurable (fun t => norm_nonneg _) T hT0 (2 * k) (by positivity)
    (η * W) _ _ hmeas hS
  have e0 : exp (2 * k * (η * W)) ≤ D := by
    apply Real.exp_le_exp.2
    nlinarith
  rw [hD]
  refine le_trans hmain ?_
  have hTD : T * exp (2 * k * (η * W)) ≤ T * D := mul_le_mul_of_nonneg_left e0 hT0.le
  have hMD : M * (D * (1 - exp (-δ))⁻¹ + (1 - exp (-1 : ℝ))⁻¹)
      ≤ M * (D * (1 - exp (-δ))⁻¹ + D * (1 - exp (-1 : ℝ))⁻¹) := by
    apply mul_le_mul_of_nonneg_left _ hM0
    have : (1 - exp (-1 : ℝ))⁻¹ ≤ D * (1 - exp (-1 : ℝ))⁻¹ := le_mul_of_one_le_left hr2'.le hD1
    linarith
  calc T * exp (2 * k * (η * W)) + M * (D * (1 - exp (-δ))⁻¹ + (1 - exp (-1 : ℝ))⁻¹)
      ≤ T * D + M * (D * (1 - exp (-δ))⁻¹ + D * (1 - exp (-1 : ℝ))⁻¹) := add_le_add hTD hMD
    _ = (1 + |C₀| * exp (2 * k) * ((1 - exp (-δ))⁻¹ + (1 - exp (-1 : ℝ))⁻¹)) * T * D := by
        rw [hMdef]; ring

end ZetaMoments.MDb

#print axioms ZetaMoments.MDb.momentDyadic
