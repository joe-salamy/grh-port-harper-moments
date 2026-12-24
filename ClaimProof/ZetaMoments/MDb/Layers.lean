/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# MDb: discrete layer decomposition of the integral of g^p
-/

namespace ZetaMoments.MDb

open Real MeasureTheory Set

/-- Discrete layer-cake bound: if the level sets {g ≥ exp (V₀ + j)} in [T, 2T] have measure
controlled by a summable sequence, then ∫_T^{2T} g^p ≤ T exp (p V₀) + S. -/
theorem layer_bound (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ t, 0 ≤ g t) (T : ℝ) (hT : 0 < T)
    (p : ℝ) (hp : 0 < p) (V₀ : ℝ) (u : ℕ → ℝ) (S : ℝ)
    (hmeas : ∀ j : ℕ, exp (p * (V₀ + j + 1)) *
      (volume {t : ℝ | t ∈ Icc T (2 * T) ∧ exp (V₀ + j) ≤ g t}).toReal ≤ u j)
    (hS : HasSum u S) :
    ∫ t in T..(2 * T), g t ^ p ≤ T * exp (p * V₀) + S := by
  have hT2 : T ≤ 2 * T := by linarith
  have hu0 : ∀ j, 0 ≤ u j := fun j => le_trans (by positivity) (hmeas j)
  have hS0 : 0 ≤ S := hS.nonneg hu0
  rw [intervalIntegral.integral_of_le hT2]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => Real.rpow_nonneg (hg0 t) p)
    (hg.pow_const p).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  set Sj : ℕ → Set ℝ := fun j => {t : ℝ | t ∈ Icc T (2 * T) ∧ exp (V₀ + j) ≤ g t} with hSjdef
  have hSj : ∀ j, MeasurableSet (Sj j) := fun j =>
    measurableSet_Icc.inter (measurableSet_le measurable_const hg)
  have hSjfin : ∀ j, volume (Sj j) ≠ ⊤ := fun j => by
    refine ne_top_of_le_ne_top (b := volume (Icc T (2 * T))) (by simp) (measure_mono ?_)
    exact fun t ht => ht.1
  have hpt : ∀ t ∈ Ioc T (2 * T), ENNReal.ofReal (g t ^ p) ≤ ENNReal.ofReal (exp (p * V₀)) +
      ∑' j : ℕ, (Sj j).indicator (fun _ => ENNReal.ofReal (exp (p * (V₀ + j + 1)))) t := by
    intro t ht
    by_cases h : g t < exp V₀
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      calc g t ^ p ≤ (exp V₀) ^ p := Real.rpow_le_rpow (hg0 t) h.le hp.le
        _ = exp (p * V₀) := by rw [← Real.exp_mul, mul_comm]
    · rw [not_lt] at h
      have hgpos : 0 < g t := lt_of_lt_of_le (exp_pos _) h
      have h0 : 0 ≤ Real.log (g t) - V₀ := sub_nonneg.2 ((Real.le_log_iff_exp_le hgpos).2 h)
      have h1 : V₀ + (⌊Real.log (g t) - V₀⌋₊ : ℝ) ≤ Real.log (g t) := by
        have := Nat.floor_le h0
        linarith
      have h2 : Real.log (g t) < V₀ + (⌊Real.log (g t) - V₀⌋₊ : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (Real.log (g t) - V₀)
        linarith
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (le_tsum (fun j : ℕ => (Sj j).indicator (fun _ => ENNReal.ofReal (exp (p * (V₀ + j + 1)))) t)
        ⌊Real.log (g t) - V₀⌋₊)
      have hmem : t ∈ Sj ⌊Real.log (g t) - V₀⌋₊ :=
        ⟨Ioc_subset_Icc_self ht, (Real.le_log_iff_exp_le hgpos).1 h1⟩
      rw [Set.indicator_of_mem hmem]
      apply ENNReal.ofReal_le_ofReal
      calc g t ^ p = exp (Real.log (g t) * p) := Real.rpow_def_of_pos hgpos p
        _ ≤ exp (p * (V₀ + (⌊Real.log (g t) - V₀⌋₊ : ℝ) + 1)) := by
          apply Real.exp_le_exp.2
          nlinarith
  have hterm : ∀ j : ℕ, ∫⁻ t in Ioc T (2 * T),
      (Sj j).indicator (fun _ => ENNReal.ofReal (exp (p * (V₀ + j + 1)))) t
        ≤ ENNReal.ofReal (u j) := by
    intro j
    calc ∫⁻ t in Ioc T (2 * T), (Sj j).indicator (fun _ => ENNReal.ofReal (exp (p * (V₀ + j + 1)))) t
        ≤ ∫⁻ t, (Sj j).indicator (fun _ => ENNReal.ofReal (exp (p * (V₀ + j + 1)))) t :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (exp (p * (V₀ + j + 1))) * volume (Sj j) :=
          lintegral_indicator_const (hSj j) _
      _ = ENNReal.ofReal (exp (p * (V₀ + j + 1)) * (volume (Sj j)).toReal) := by
          rw [ENNReal.ofReal_mul (exp_nonneg _), ENNReal.ofReal_toReal (hSjfin j)]
      _ ≤ ENNReal.ofReal (u j) := ENNReal.ofReal_le_ofReal (hmeas j)
  calc ∫⁻ t in Ioc T (2 * T), ENNReal.ofReal (g t ^ p)
      ≤ ∫⁻ t in Ioc T (2 * T), (ENNReal.ofReal (exp (p * V₀)) +
          ∑' j : ℕ, (Sj j).indicator (fun _ => ENNReal.ofReal (exp (p * (V₀ + j + 1)))) t) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = ENNReal.ofReal (exp (p * V₀)) * volume (Ioc T (2 * T)) +
          ∑' j : ℕ, ∫⁻ t in Ioc T (2 * T),
            (Sj j).indicator (fun _ => ENNReal.ofReal (exp (p * (V₀ + j + 1)))) t := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_tsum]
        · simp
        · exact fun j => (measurable_const.indicator (hSj j)).aemeasurable
    _ ≤ ENNReal.ofReal (exp (p * V₀)) * ENNReal.ofReal T + ∑' j : ℕ, ENNReal.ofReal (u j) := by
        gcongr with j
        · rw [Real.volume_Ioc]
          apply ENNReal.ofReal_le_ofReal
          linarith
        · exact hterm j
    _ = ENNReal.ofReal (T * exp (p * V₀) + S) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hu0 hS.summable, hS.tsum_eq,
          ← ENNReal.ofReal_mul (exp_nonneg _), ← ENNReal.ofReal_add (by positivity) hS0, mul_comm]

end ZetaMoments.MDb
