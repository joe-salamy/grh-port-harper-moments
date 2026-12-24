/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# DPa: mean square of an exponential sum with separated frequencies
-/

namespace ZetaMoments.DPa

open Finset Complex ComplexConjugate

theorem norm_integral_exp_le (θ a b : ℝ) (hθ : θ ≠ 0) :
    ‖∫ t in a..b, Complex.exp (((θ : ℂ) * I) * t)‖ ≤ 2 / |θ| := by
  have hc : (θ : ℂ) * I ≠ 0 := by simp [hθ]
  rw [integral_exp_mul_complex hc, norm_div]
  have h1 : ‖(θ : ℂ) * I‖ = |θ| := by simp
  rw [h1]
  gcongr
  calc ‖Complex.exp (θ * I * b) - Complex.exp (θ * I * a)‖
      ≤ ‖Complex.exp (θ * I * b)‖ + ‖Complex.exp (θ * I * a)‖ := norm_sub_le _ _
    _ = 2 := by
      rw [show (θ : ℂ) * I * b = ((θ * b : ℝ) : ℂ) * I by push_cast; ring,
        show (θ : ℂ) * I * a = ((θ * a : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      norm_num

theorem integral_norm_sq_le {ι : Type*} [DecidableEq ι] (T : Finset ι) (θ : ι → ℝ) (B : ι → ℂ)
    (δ a b : ℝ) (hδ : 0 < δ)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ ≤ |θ j - θ i|) :
    ∫ t in a..b, ‖∑ i ∈ T, B i * Complex.exp (-(θ i * t * I))‖ ^ 2
      ≤ (b - a) * ∑ i ∈ T, ‖B i‖ ^ 2 + 2 / δ * (∑ i ∈ T, ‖B i‖) ^ 2 := by
  set J : ι → ι → ℂ := fun i j => ∫ t in a..b, Complex.exp ((((θ j - θ i : ℝ) : ℂ) * I) * t) with hJdef
  have key : ∀ t : ℝ, ((‖∑ i ∈ T, B i * Complex.exp (-(θ i * t * I))‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ T, ∑ j ∈ T, B i * conj (B j) * Complex.exp ((((θ j - θ i : ℝ) : ℂ) * I) * t) := by
    intro t
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    ring
  have hI : ((∫ t in a..b, ‖∑ i ∈ T, B i * Complex.exp (-(θ i * t * I))‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ T, ∑ j ∈ T, B i * conj (B j) * J i j := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [key]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro i _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hre : (∫ t in a..b, ‖∑ i ∈ T, B i * Complex.exp (-(θ i * t * I))‖ ^ 2)
      = ∑ i ∈ T, ∑ j ∈ T, (B i * conj (B j) * J i j).re := by
    have h := congrArg Complex.re hI
    rw [Complex.ofReal_re, Complex.re_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
  rw [hre]
  have hterm : ∀ i ∈ T, ∀ j ∈ T, (B i * conj (B j) * J i j).re
      ≤ (if i = j then (b - a) * ‖B i‖ ^ 2 else 0) + 2 / δ * (‖B i‖ * ‖B j‖) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      have hJ : J i i = ((b - a : ℝ) : ℂ) := by simp [hJdef]
      rw [if_pos rfl, hJ, Complex.mul_conj']
      have h2 : ((‖B i‖ : ℂ) ^ 2 * ((b - a : ℝ) : ℂ)).re = ‖B i‖ ^ 2 * (b - a) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2]
      have h3 : 0 ≤ 2 / δ * (‖B i‖ * ‖B i‖) := by positivity
      linarith
    · rw [if_neg hij, zero_add]
      have hne : θ j - θ i ≠ 0 := by
        intro h
        have := hsep i hi j hj hij
        rw [h, abs_zero] at this
        linarith
      have hJle : ‖J i j‖ ≤ 2 / δ := by
        calc ‖J i j‖ ≤ 2 / |θ j - θ i| := norm_integral_exp_le _ a b hne
          _ ≤ 2 / δ := by gcongr; exact hsep i hi j hj hij
      calc (B i * conj (B j) * J i j).re ≤ ‖B i * conj (B j) * J i j‖ := Complex.re_le_norm _
        _ = ‖B i‖ * ‖B j‖ * ‖J i j‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖B i‖ * ‖B j‖ * (2 / δ) := by gcongr
        _ = 2 / δ * (‖B i‖ * ‖B j‖) := by ring
  calc ∑ i ∈ T, ∑ j ∈ T, (B i * conj (B j) * J i j).re
      ≤ ∑ i ∈ T, ∑ j ∈ T, ((if i = j then (b - a) * ‖B i‖ ^ 2 else 0)
          + 2 / δ * (‖B i‖ * ‖B j‖)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = (b - a) * ∑ i ∈ T, ‖B i‖ ^ 2 + 2 / δ * (∑ i ∈ T, ‖B i‖) ^ 2 := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_ite_eq, if_pos hi]
        · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]

end ZetaMoments.DPa
