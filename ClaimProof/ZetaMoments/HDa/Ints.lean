/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Level

@[expose] public section

namespace ZetaMoments.HDa

open Complex

namespace Ctx

variable (c : Ctx)

/-- HarperMeanValue at level j with the off-diagonal term absorbed. -/
theorem int_E_mul {C CMU : ℝ} (hHM : HMk c.k C) (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    (j : ℕ) (hj : j ≤ c.n) (d : ℕ) (S' : Finset ℕ) (y' : ℝ) (cf : ℕ → ℂ) (hy' : 1 ≤ y')
    (hS' : ∀ p ∈ S', p.Prime ∧ (p : ℝ) ≤ y') (hdisj : ∀ i < j + 1, Disjoint (blk c.x i) S')
    (hyd : y' ^ (2 * d) ≤ Real.exp (c.L / 4)) :
    ∫ t in c.T..(2 * c.T), c.E j t * ‖∑ p ∈ S', cf p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * d)
      ≤ c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1) * (d.factorial : ℝ)
          * (∑ p ∈ S', ‖cf p‖ ^ 2) ^ d := by
  have hT : 0 ≤ c.T := by linarith [c.T_ge]
  have h := core_mean hHM hMU c.x c.x_mono c.x0_ge c.J j d S' y' cf c.T hT (c.x_le hj) hy' hS'
    hdisj
  rw [c.log_log_T] at h
  unfold E
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h1 := c.offdiag hj
  have hy0 : 0 ≤ y' ^ (2 * d) := by positivity
  have h2 : 2 * Real.exp (4 * c.k * ((j + 1 : ℕ) : ℝ))
      * (∏ i ∈ Finset.range (j + 1), c.x i ^ (4 * c.J i)) * y' ^ (2 * d) ≤ c.T := by
    calc 2 * Real.exp (4 * c.k * ((j + 1 : ℕ) : ℝ))
          * (∏ i ∈ Finset.range (j + 1), c.x i ^ (4 * c.J i)) * y' ^ (2 * d)
        ≤ Real.exp (3 * c.L / 4) * Real.exp (c.L / 4) :=
          mul_le_mul h1 hyd hy0 (Real.exp_pos _).le
      _ = c.T := by rw [← Real.exp_add, c.hTL]; congr 1; ring
  have hd1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero d)
  have h3 := mul_le_mul_of_nonneg_left hd1 hT
  nlinarith

theorem int_main {C CMU : ℝ} (C₁ : ℝ) (hHM : HMk c.k C) (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU) :
    ∫ t in c.T..(2 * c.T), c.MainF C₁ t
      ≤ c.A C₁ c.n * (c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1)) := by
  have h := c.int_E_mul hHM hMU c.n le_rfl 0 ∅ 1 (fun _ => 0) le_rfl (by simp) (by simp)
    (by rw [one_pow]; exact Real.one_le_exp (by have := c.L_pos; linarith))
  simp only [Finset.sum_empty, mul_zero, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one] at h
  unfold MainF
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (c.A_pos C₁ c.n).le

theorem int_side {C CMU P : ℝ} (C₁ : ℝ) (hHM : HMk c.k C) (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    (hP0 : 0 ≤ P) (hP : P ≤ 8 * c.K ^ 2 * Real.exp (-(16 * (8 * c.k + 1))))
    (hPI : ∀ j, ∑ p ∈ blk c.x (j + 1), (1 : ℝ) / p ≤ P)
    (j l : ℕ) (hj : j < c.n) (hl1 : j < l) :
    ∫ t in c.T..(2 * c.T), c.SideF C₁ j l t
      ≤ Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2
          * (c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1))
          * Real.exp (-(1 / c.r (j + 1)) ^ 2) := by
  have hθ := c.θ_pos (j + 1)
  have hT : 0 ≤ c.T := by linarith [c.T_ge]
  have e : ∀ t : ℝ, c.SideF C₁ j l t = c.A C₁ j / c.θ (j + 1) ^ (2 * c.d j)
      * (c.E j t * ‖∑ p ∈ blk c.x (j + 1),
          ((aw (c.x l) p : ℝ) : ℂ) * (p : ℂ) ^ (-(t * I))‖ ^ (2 * c.d j)) := by
    intro t
    unfold SideF Pp
    rw [div_pow]
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul]
  have hx1 : 1 ≤ c.x (j + 1) := by linarith [c.x_ge (j + 1)]
  have h := c.int_E_mul hHM hMU j hj.le (c.d j) (blk c.x (j + 1)) (c.x (j + 1))
    (fun p => ((aw (c.x l) p : ℝ) : ℂ)) hx1
    (fun p hp => ⟨(mem_primesUpTo.mp (blk_subset c.x (j + 1) hp)).1,
      le_of_mem_primesUpTo (by linarith) (blk_subset c.x (j + 1) hp)⟩)
    (fun i hi => blk_disjoint c.x c.x_mono hi) (c.x_pow_d j)
  have hxl : 1 < c.x l := by linarith [c.x_ge l]
  have hsum : ∑ p ∈ blk c.x (j + 1), ‖((aw (c.x l) p : ℝ) : ℂ)‖ ^ 2 ≤ P := by
    refine le_trans (Finset.sum_le_sum (fun p hp => ?_)) (hPI j)
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (aw_bounds hxl (primesUpTo_mono (c.x_mono (Nat.succ_le_of_lt hl1))
      (blk_subset c.x (j + 1) hp))).2.2
  have hsum0 : 0 ≤ ∑ p ∈ blk c.x (j + 1), ‖((aw (c.x l) p : ℝ) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE0 : 0 ≤ c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1) :=
    mul_nonneg hT (by positivity)
  have hB0 : 0 ≤ c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1)
      * ((c.d j).factorial : ℝ) := mul_nonneg hE0 (Nat.cast_nonneg _)
  have h' := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum (c.d j)) hB0)
  have hAθ : 0 ≤ c.A C₁ j / c.θ (j + 1) ^ (2 * c.d j) :=
    div_nonneg (c.A_pos C₁ j).le (pow_nonneg hθ.le _)
  refine (mul_le_mul_of_nonneg_left h' hAθ).trans ?_
  have hsplit : 2 * c.k * (1 / c.r j ^ 2 + C₁ + 1)
      = 2 * c.k * (1 / c.r j ^ 2) + 2 * c.k * (C₁ + 1) := by ring
  have hA : c.A C₁ j = Real.exp (2 * c.k * (1 / c.r j ^ 2)) * Real.exp (2 * c.k * (C₁ + 1))
      * Real.exp 2 := by
    unfold A
    rw [hsplit, Real.exp_add]
  have hdec := c.side_decay hP0 hP j hj
  have e2 : c.A C₁ j / c.θ (j + 1) ^ (2 * c.d j)
      * (c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1) * ((c.d j).factorial : ℝ)
        * P ^ (c.d j))
      = Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2
          * (c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1))
          * (Real.exp (2 * c.k * (1 / c.r j ^ 2))
            * (((c.d j).factorial : ℝ) * P ^ (c.d j) / (c.θ (j + 1)) ^ (2 * c.d j))) := by
    rw [hA]; ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left hdec
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hE0)

theorem int_bad {CMU : ℝ} (hDP : DirichletPolyMoment) (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    (hC0 : 0 ≤ CMU) (hC : CMU ≤ c.W) (h8 : 8 ≤ c.K ^ 2 * Real.exp (-(4 * c.k ^ 2 + 2))) :
    Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ∫ t in c.T..(2 * c.T), c.MF t
      ≤ c.T * (1 + 3 * Real.exp (4 * c.k ^ 2 + 2)) := by
  have hT2 := c.T_ge
  have hT : 0 ≤ c.T := by linarith
  have ii : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable g MeasureTheory.volume c.T (2 * c.T) :=
    fun g hg => hg.intervalIntegrable _ _
  have hQ : ∀ j ∈ Finset.range (c.n + 1), ∫ t in c.T..(2 * c.T), c.QF j t ≤ c.T / c.x 0 := by
    intro j hj
    unfold QF
    exact int_Q_le hDP c.x0_ge (c.x_ge j) (c.x_le (by have := Finset.mem_range.mp hj; omega))
  have hPb : ∀ l ∈ Finset.range (c.n + 1), ∫ t in c.T..(2 * c.T), c.PF l t
      ≤ 3 * c.T * Real.exp (4 * c.k ^ 2 + 2) * Real.exp (-((4 * c.k ^ 2 + 2) * c.W)) := by
    intro l _
    have h1 := int_P_le hDP hMU (y := c.x l) c.d₀ c.x0_ge (c.x_mono (Nat.zero_le l))
      (c.x_le (Nat.zero_le _))
    rw [c.log_log_T] at h1
    have e : ∀ t : ℝ, c.PF l t = ‖Pp (primesUpTo (c.x 0)) (c.x l) t‖ ^ (2 * c.d₀)
        / (c.K * c.W / 2) ^ (2 * c.d₀) := fun t => by unfold PF; rw [div_pow]
    simp only [e]
    rw [intervalIntegral.integral_div]
    have h2 := s0_num c.K_pos h8 (by positivity) c.hW hC (by linarith [c.W_pos, c.hW])
      hT c.x0_pow_le c.d₀ rfl
    exact (div_le_div_of_nonneg_right h1 (pow_nonneg c.KW_pos.le _)).trans h2
  have e1 : ∫ t in c.T..(2 * c.T), c.MF t
      = (∫ t in c.T..(2 * c.T), ∑ j ∈ Finset.range (c.n + 1), c.QF j t)
        + ∫ t in c.T..(2 * c.T), ∑ l ∈ Finset.range (c.n + 1), c.PF l t :=
    intervalIntegral.integral_add (ii _ (continuous_finsetSum _ (fun j _ => c.continuous_QF j)))
      (ii _ (continuous_finsetSum _ (fun l _ => c.continuous_PF l)))
  have e2 : (∫ t in c.T..(2 * c.T), ∑ j ∈ Finset.range (c.n + 1), c.QF j t)
      = ∑ j ∈ Finset.range (c.n + 1), ∫ t in c.T..(2 * c.T), c.QF j t :=
    intervalIntegral.integral_finsetSum (fun j _ => ii _ (c.continuous_QF j))
  have e3 : (∫ t in c.T..(2 * c.T), ∑ l ∈ Finset.range (c.n + 1), c.PF l t)
      = ∑ l ∈ Finset.range (c.n + 1), ∫ t in c.T..(2 * c.T), c.PF l t :=
    intervalIntegral.integral_finsetSum (fun l _ => ii _ (c.continuous_PF l))
  have hsumQ : ∑ j ∈ Finset.range (c.n + 1), ∫ t in c.T..(2 * c.T), c.QF j t
      ≤ ((c.n : ℝ) + 1) * (c.T / c.x 0) := by
    refine (Finset.sum_le_sum hQ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hsumP : ∑ l ∈ Finset.range (c.n + 1), ∫ t in c.T..(2 * c.T), c.PF l t
      ≤ ((c.n : ℝ) + 1) * (3 * c.T * Real.exp (4 * c.k ^ 2 + 2)
          * Real.exp (-((4 * c.k ^ 2 + 2) * c.W))) := by
    refine (Finset.sum_le_sum hPb).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [e1, e2, e3]
  have b1 := c.bad1
  have b2 := c.bad2
  refine (mul_le_mul_of_nonneg_left (add_le_add hsumQ hsumP) (Real.exp_pos _).le).trans ?_
  calc Real.exp ((4 * c.k ^ 2 + 1) * c.W) * (((c.n : ℝ) + 1) * (c.T / c.x 0)
        + ((c.n : ℝ) + 1) * (3 * c.T * Real.exp (4 * c.k ^ 2 + 2)
          * Real.exp (-((4 * c.k ^ 2 + 2) * c.W))))
      = c.T * (Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ((c.n : ℝ) + 1) * (1 / c.x 0))
        + 3 * c.T * Real.exp (4 * c.k ^ 2 + 2)
          * (Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ((c.n : ℝ) + 1)
            * Real.exp (-((4 * c.k ^ 2 + 2) * c.W))) := by ring
    _ ≤ c.T * 1 + 3 * c.T * Real.exp (4 * c.k ^ 2 + 2) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left b1 hT)
          (mul_le_mul_of_nonneg_left b2
            (mul_nonneg (mul_nonneg (by norm_num) hT) (Real.exp_pos _).le))
    _ = c.T * (1 + 3 * Real.exp (4 * c.k ^ 2 + 2)) := by ring

/-- PrimeRecipInterval with M = 4 bounds the reciprocal sum over each block beyond block 0. -/
theorem pri {P : ℝ}
    (hP : ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (primesUpTo (y ^ (4 : ℝ))).filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p ≤ P)
    (j : ℕ) : ∑ p ∈ blk c.x (j + 1), (1 : ℝ) / p ≤ P := by
  have h := hP (c.x j) (c.x_ge j)
  rw [← c.x_succ j] at h
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by positivity)) h
  intro p hp
  rw [blk_succ] at hp
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
  exact Finset.mem_filter.mpr ⟨h1, lt_of_not_mem_primesUpTo (by linarith [c.x_ge j])
    (mem_primesUpTo.mp h1).1 h2⟩

theorem A_le (C₁ : ℝ) :
    c.A C₁ c.n ≤ Real.exp (2 * c.k * (4 / c.c₀ ^ 2 + C₁ + 1)) * Real.exp 2 := by
  unfold A
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  have h1 := c.r_n_gt
  have hc := c.hc0
  have hr := c.r_pos c.n
  have h2 : 1 / c.r c.n ^ 2 ≤ 4 / c.c₀ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by linarith : 0 < c.r c.n - c.c₀ / 2)
      (by linarith : 0 < c.r c.n + c.c₀ / 2)]
  have hk := c.hk
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * c.k)]

end Ctx

end ZetaMoments.HDa
