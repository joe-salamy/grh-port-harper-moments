/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.DPa.Osc

@[expose] public section

/-!
# HMc: mean square of a Dirichlet polynomial, weighted off-diagonal form

`∫_a^b |∑ B_n n^{-it}|² ≤ (b-a) ∑|B_n|² + 2 (∑ n |B_n|)(∑ |B_n|)`, from `2/|log(n/m)| ≤ m + n`.
-/

namespace ZetaMoments.HMc

open Finset Complex ComplexConjugate

theorem integral_norm_sq_le_weighted {ι : Type*} [DecidableEq ι] (T : Finset ι) (θ : ι → ℝ)
    (B : ι → ℂ) (W : ι → ι → ℝ) (a b : ℝ)
    (hW : ∀ i ∈ T, ∀ j ∈ T, 0 ≤ W i j)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → θ j - θ i ≠ 0 ∧ 2 / |θ j - θ i| ≤ W i j) :
    ∫ t in a..b, ‖∑ i ∈ T, B i * Complex.exp (-(θ i * t * I))‖ ^ 2
      ≤ (b - a) * ∑ i ∈ T, ‖B i‖ ^ 2 + ∑ i ∈ T, ∑ j ∈ T, W i j * (‖B i‖ * ‖B j‖) := by
  set J : ι → ι → ℂ := fun i j => ∫ t in a..b, Complex.exp ((((θ j - θ i : ℝ) : ℂ) * I) * t)
    with hJdef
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
      ≤ (if i = j then (b - a) * ‖B i‖ ^ 2 else 0) + W i j * (‖B i‖ * ‖B j‖) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      have hJ : J i i = ((b - a : ℝ) : ℂ) := by simp [hJdef]
      rw [if_pos rfl, hJ, Complex.mul_conj']
      have h2 : ((‖B i‖ : ℂ) ^ 2 * ((b - a : ℝ) : ℂ)).re = ‖B i‖ ^ 2 * (b - a) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2]
      have h3 : 0 ≤ W i i * (‖B i‖ * ‖B i‖) :=
        mul_nonneg (hW i hi i hi) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith
    · rw [if_neg hij, zero_add]
      obtain ⟨hne, hle⟩ := hsep i hi j hj hij
      have hJle : ‖J i j‖ ≤ W i j := (DPa.norm_integral_exp_le _ a b hne).trans hle
      calc (B i * conj (B j) * J i j).re ≤ ‖B i * conj (B j) * J i j‖ := Complex.re_le_norm _
        _ = ‖B i‖ * ‖B j‖ * ‖J i j‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖B i‖ * ‖B j‖ * W i j := by gcongr
        _ = W i j * (‖B i‖ * ‖B j‖) := by ring
  calc ∑ i ∈ T, ∑ j ∈ T, (B i * conj (B j) * J i j).re
      ≤ ∑ i ∈ T, ∑ j ∈ T, ((if i = j then (b - a) * ‖B i‖ ^ 2 else 0)
          + W i j * (‖B i‖ * ‖B j‖)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = (b - a) * ∑ i ∈ T, ‖B i‖ ^ 2 + ∑ i ∈ T, ∑ j ∈ T, W i j * (‖B i‖ * ‖B j‖) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_ite_eq, if_pos hi]

theorem log_sep_weighted {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hne : m ≠ n) :
    Real.log n - Real.log m ≠ 0 ∧ 2 / |Real.log n - Real.log m| ≤ (m : ℝ) + n := by
  have key : ∀ {m n : ℕ}, m ≠ 0 → m < n → 2 / ((m : ℝ) + n) ≤ Real.log n - Real.log m := by
    intro m n hm h
    have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hn0 : (0 : ℝ) < n := by linarith
    obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (n : ℝ) / m - 1 := ⟨_, rfl⟩
    have hxm : x * m = n - m := by rw [hxdef]; field_simp
    have hx : 0 ≤ x := by
      have : 0 ≤ x * m := by rw [hxm]; linarith
      by_contra hneg
      push_neg at hneg
      nlinarith
    have h1 := Real.le_log_one_add_of_nonneg hx
    have h2 : 1 + x = n / m := by rw [hxdef]; ring
    rw [h2, Real.log_div hn0.ne' hm0.ne'] at h1
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmn hx]
  have fin : ∀ {m n : ℕ}, m ≠ 0 → m < n →
      Real.log n - Real.log m ≠ 0 ∧ 2 / |Real.log n - Real.log m| ≤ (m : ℝ) + n := by
    intro m n hm h
    have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk := key hm h
    have hpos : 0 < Real.log n - Real.log m := lt_of_lt_of_le (by positivity) hk
    refine ⟨hpos.ne', ?_⟩
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    rw [div_le_iff₀ (by positivity)] at hk
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact fin hm h
  · obtain ⟨h1, h2⟩ := fin hn h
    refine ⟨fun h0 => h1 (by linarith), ?_⟩
    rw [abs_sub_comm, add_comm]
    exact h2

theorem dirichlet_mean_value (T : Finset ℕ) (hT : ∀ n ∈ T, n ≠ 0) (B : ℕ → ℂ) (a b : ℝ) :
    ∫ t in a..b, ‖∑ n ∈ T, B n * (n : ℂ) ^ (-(t * I))‖ ^ 2
      ≤ (b - a) * ∑ n ∈ T, ‖B n‖ ^ 2
        + 2 * (∑ n ∈ T, (n : ℝ) * ‖B n‖) * (∑ n ∈ T, ‖B n‖) := by
  have hpt : ∀ t : ℝ, ∑ n ∈ T, B n * (n : ℂ) ^ (-(t * I))
      = ∑ n ∈ T, B n * Complex.exp (-(Real.log n * t * I)) := by
    intro t
    refine Finset.sum_congr rfl fun n hn => ?_
    have hne0 : (n : ℂ) ≠ 0 := by exact_mod_cast hT n hn
    have hc : (n : ℂ) ^ (-(t * I)) = Complex.exp (-(Real.log n * t * I)) := by
      rw [Complex.cpow_def_of_ne_zero hne0, ← Complex.natCast_log]
      congr 1
      ring
    rw [hc]
  simp_rw [hpt]
  refine (integral_norm_sq_le_weighted T (fun n : ℕ => Real.log n) B
    (fun m n => (m : ℝ) + n) a b ?_ ?_).trans ?_
  · intro i _ j _
    positivity
  · intro i hi j hj hij
    exact log_sep_weighted (hT i hi) (hT j hj) hij
  · have hrow : ∀ i ∈ T, ∑ j ∈ T, ((i : ℝ) + j) * (‖B i‖ * ‖B j‖)
        = ((i : ℝ) * ‖B i‖) * (∑ j ∈ T, ‖B j‖) + ‖B i‖ * ∑ j ∈ T, (j : ℝ) * ‖B j‖ := by
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    apply le_of_eq
    ring

end ZetaMoments.HMc
