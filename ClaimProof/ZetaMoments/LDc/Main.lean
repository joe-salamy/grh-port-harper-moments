/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.LDc.Pointwise
public import ClaimProof.ZetaMoments.LDc.Core

@[expose] public section

/-!
# LDc: large deviations of `log |ζ(1/2+it)|` (Soundararajan's Theorem, corollary-grade form)

Parameters from `κ, η`: `A = 8/η`, `η' = η/24`, `θ = 1 - 1/A - 3η' = 1 - η/4`, `δ = η/4`,
`B = 2κ + 1`, `M = 2AB`; then `T₀` last.
-/

namespace ZetaMoments.LDc
open MeasureTheory Complex

theorem largeDeviation (hLZ : ZetaMoments.LogZetaUpperBound)
    (hDP : ZetaMoments.DirichletPolyMoment) (hMU : ZetaMoments.MertensUpper)
    (hPI : ZetaMoments.PrimeRecipInterval) (hSP : ZetaMoments.SoundPolySplit) :
    ZetaMoments.LargeDeviation := by
  intro κ η hκ hη hη1
  obtain ⟨L₂, T₂, hbig⟩ := zeta_lt_of_large hLZ
  obtain ⟨C₀, T₁, hC₀, hpw⟩ := pointwise hLZ hSP
  obtain ⟨Cm, hMU'⟩ := hMU
  have hA2 : (2:ℝ) ≤ 8 / η := by rw [le_div_iff₀ hη]; linarith
  have hA0 : (0:ℝ) < 8 / η := by positivity
  have hB1 : (1:ℝ) ≤ 2 * κ + 1 := by linarith
  have hM1 : (1:ℝ) ≤ 2 * (8 / η) * (2 * κ + 1) := by
    have := mul_le_mul hA2 hB1 (by norm_num) hA0.le
    linarith
  obtain ⟨Cp, hPI'⟩ := hPI (2 * (8 / η) * (2 * κ + 1)) hM1
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.log 2 + |Cm| := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    rw [hc₁]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ,
      ε = 2 * (8 / η) * (η / 24) ^ 2 * Real.exp (-(2 * (8 / η) * κ)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ℝ,
      V₀ = max (max ((8 / η) / 2) (C₀ / (η / 24))) ((1 / 2 + |Cp| + 2) / ε) := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ, W₀ = max (max (V₀ / η) (4 * c₁ / η)) (max L₂ 1) := ⟨_, rfl⟩
  refine ⟨3 * (Real.exp 2 / (η / 4)) + 6 * Real.exp (2 * (8 / η) * κ),
    max (max T₁ T₂) (Real.exp (Real.exp W₀)), ?_⟩
  intro T V hT hV
  have hT1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hT2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTe : Real.exp (Real.exp W₀) ≤ T := (le_max_right _ _).trans hT
  have hW₀a : max (V₀ / η) (4 * c₁ / η) ≤ W₀ := by rw [hW₀]; exact le_max_left _ _
  have hW₀b : max L₂ 1 ≤ W₀ := by rw [hW₀]; exact le_max_right _ _
  have hW₀1 : 1 ≤ W₀ := (le_max_right _ _).trans hW₀b
  have hW₀L : L₂ ≤ W₀ := (le_max_left _ _).trans hW₀b
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hlT : Real.exp W₀ ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hTe
  have hlT0 : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hlT
  have hW : W₀ ≤ Real.log (Real.log T) := (Real.le_log_iff_exp_le hlT0).2 hlT
  have hWpos : 0 < Real.log (Real.log T) := by linarith
  have hlTW : W₀ + 1 ≤ Real.log T := (Real.add_one_le_exp W₀).trans hlT
  have hT2' : (2:ℝ) ≤ T := by
    have := Real.add_one_le_exp (Real.log T)
    rw [Real.exp_log hT0] at this; linarith
  have hC : 0 ≤ 3 * (Real.exp 2 / (η / 4)) + 6 * Real.exp (2 * (8 / η) * κ) := by positivity
  have hRHS : 0 ≤ (3 * (Real.exp 2 / (η / 4)) + 6 * Real.exp (2 * (8 / η) * κ)) * T *
      (Real.exp (-(1 - η) * V ^ 2 / Real.log (Real.log T)) + Real.exp (-κ * V)) := by
    have h1 := Real.exp_pos (-(1 - η) * V ^ 2 / Real.log (Real.log T))
    have h2 := Real.exp_pos (-κ * V)
    exact mul_nonneg (mul_nonneg hC hT0.le) (by linarith)
  rcases lt_or_ge V (2 * Real.log T) with hVlt | hVge
  · have hV₀V : V₀ ≤ V := by
      have h1 : V₀ / η ≤ W₀ := (le_max_left _ _).trans hW₀a
      rw [div_le_iff₀ hη] at h1
      have h3 := mul_le_mul_of_nonneg_left hW hη.le
      linarith
    have hm : max (max ((8 / η) / 2) (C₀ / (η / 24))) ((1 / 2 + |Cp| + 2) / ε) ≤ V := by
      rw [← hV₀]; exact hV₀V
    have hm1 := (max_le_iff.1 hm).1
    have hVA : (8 / η) / 2 ≤ V := (max_le_iff.1 hm1).1
    have hVC : C₀ ≤ η / 24 * V := by
      have h := (max_le_iff.1 hm1).2
      rw [div_le_iff₀ (by positivity)] at h; linarith
    have hVD : 1 / 2 + |Cp| + 2 ≤ ε * V := by
      have h := (max_le_iff.1 hm).2
      rw [div_le_iff₀ hε0] at h; linarith
    have e : 2 * (8 / η) * (η / 24) ^ 2 * V * Real.exp (-(2 * (8 / η) * κ)) = ε * V := by
      rw [hε]; ring
    have hD₂ : 1 / 2 + |Cp| ≤ 2 * (8 / η) * (η / 24) ^ 2 * V * Real.exp (-(2 * (8 / η) * κ)) := by
      rw [e]; linarith
    have hD₃ : 2 ≤ 2 * (8 / η) * (η / 24) ^ 2 * V * Real.exp (-(2 * (8 / η) * κ)) := by
      rw [e]; linarith [abs_nonneg Cp]
    have hgauss : (1 - η) * (Real.log (Real.log T) + c₁)
        ≤ (1 - η / 4) * (1 - η / 4) ^ 2 * Real.log (Real.log T) := by
      have h1 : 4 * c₁ / η ≤ W₀ := (le_max_right _ _).trans hW₀a
      rw [div_le_iff₀ hη] at h1
      have h2 := mul_le_mul_of_nonneg_left hW hη.le
      have hcube : 1 - 3 * (η / 4) ≤ (1 - η / 4) * (1 - η / 4) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg (η / 4)) (show 0 ≤ 3 - η / 4 by linarith)]
      have h3 := mul_le_mul_of_nonneg_right hcube hWpos.le
      have h4 : 0 ≤ η * c₁ := mul_nonneg hη.le hc₁0
      have h5 : (1 - η) * (Real.log (Real.log T) + c₁)
          = Real.log (Real.log T) - η * Real.log (Real.log T) + c₁ - η * c₁ := by ring
      have h6 : (1 - 3 * (η / 4)) * Real.log (Real.log T)
          = Real.log (Real.log T) - 3 / 4 * (η * Real.log (Real.log T)) := by ring
      rw [h5]; rw [h6] at h3
      linarith
    have hθeq : (1 - η / 4) + 2 * (η / 24) + 1 / (8 / η) + η / 24 ≤ 1 := by
      have : 1 / (8 / η) = η / 8 := by field_simp
      rw [this]; linarith
    have hκB : κ ≤ (1 - η / 4) * (2 * κ + 1) := by
      have := mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ 1 - η / 4 by linarith)
        (show (0:ℝ) ≤ 2 * κ + 1 by linarith)
      linarith
    exact core hDP (η := η) (A := 8 / η) (η' := η / 24) (δ := η / 4) (θ := 1 - η / 4)
      (B := 2 * κ + 1) (M := 2 * (8 / η) * (2 * κ + 1)) (Cm := Cm) (Cp := Cp) (C₀ := C₀)
      (c₁ := c₁) hκ hA2 (by positivity) (by positivity) (by linarith) (by linarith) hθeq hB1 rfl
      hMU' hPI' (fun t x ht1 ht2 hx hx2 hexp => hpw T t x V hT1 ht1 ht2 hx hx2 hexp) hT2' hWpos
      hc₁ hgauss hκB hVlt hVA hVC hD₂ hD₃
  · have hempty : {t : ℝ | t ∈ Set.Icc T (2 * T) ∧
        Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht, hexp⟩
      have h1 := hbig T t hT2 (by linarith) ht.1 ht.2
      have h2 : Real.exp (2 * Real.log T) ≤ Real.exp V := Real.exp_le_exp.2 hVge
      linarith
    rw [hempty, measure_empty, ENNReal.toReal_zero]
    exact hRHS

end ZetaMoments.LDc

#print axioms ZetaMoments.LDc.largeDeviation
