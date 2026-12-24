/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Ctx
public import ClaimProof.ZetaMoments.HDa.Num
public import ClaimProof.ZetaMoments.HDa.Params
public import ClaimProof.ZetaMoments.HDa.Pointwise
public import ClaimProof.ZetaMoments.HDa.Mean
public import ClaimProof.ZetaMoments.HDa.Partition
public import ClaimProof.ZetaMoments.HDa.Bad

@[expose] public section

namespace ZetaMoments.HDa

open Complex

namespace Ctx

variable (c : Ctx)

/-- The product of squared truncated exponentials at level j. -/
noncomputable def E (j : ℕ) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (j + 1),
    ‖expTrunc (c.J i) ((c.k : ℂ) * blockPoly (blk c.x i) (aw (c.x j)) (bw (c.x 0) (c.x j)) t)‖ ^ 2

noncomputable def A (C₁ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (2 * c.k * (1 / c.r j ^ 2 + C₁ + 1)) * Real.exp 2

noncomputable def MainF (C₁ : ℝ) (t : ℝ) : ℝ := c.A C₁ c.n * c.E c.n t

noncomputable def SideF (C₁ : ℝ) (j l : ℕ) (t : ℝ) : ℝ :=
  c.A C₁ j * (c.E j t * (‖Pp (blk c.x (j + 1)) (c.x l) t‖ / c.θ (j + 1)) ^ (2 * c.d j))

noncomputable def QF (j : ℕ) (t : ℝ) : ℝ := ‖Qp (c.x 0) (c.x j) t‖ ^ 2

noncomputable def PF (l : ℕ) (t : ℝ) : ℝ :=
  (‖Pp (primesUpTo (c.x 0)) (c.x l) t‖ / (c.K * c.W / 2)) ^ (2 * c.d₀)

noncomputable def MF (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (c.n + 1), c.QF j t + ∑ l ∈ Finset.range (c.n + 1), c.PF l t

theorem KW_pos : 0 < c.K * c.W / 2 := by
  have := c.K_pos
  have := c.W_pos
  positivity

theorem E_nonneg (j : ℕ) (t : ℝ) : 0 ≤ c.E j t := Finset.prod_nonneg (fun i _ => sq_nonneg _)

theorem A_pos (C₁ : ℝ) (j : ℕ) : 0 < c.A C₁ j := mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem MainF_nonneg (C₁ : ℝ) (t : ℝ) : 0 ≤ c.MainF C₁ t :=
  mul_nonneg (c.A_pos C₁ c.n).le (c.E_nonneg c.n t)

theorem SideF_nonneg (C₁ : ℝ) (j l : ℕ) (t : ℝ) : 0 ≤ c.SideF C₁ j l t :=
  mul_nonneg (c.A_pos C₁ j).le (mul_nonneg (c.E_nonneg j t)
    (pow_nonneg (div_nonneg (norm_nonneg _) (c.θ_pos (j + 1)).le) _))

theorem QF_nonneg (j : ℕ) (t : ℝ) : 0 ≤ c.QF j t := sq_nonneg _

theorem PF_nonneg (l : ℕ) (t : ℝ) : 0 ≤ c.PF l t :=
  pow_nonneg (div_nonneg (norm_nonneg _) c.KW_pos.le) _

theorem MF_nonneg (t : ℝ) : 0 ≤ c.MF t :=
  add_nonneg (Finset.sum_nonneg (fun j _ => c.QF_nonneg j t))
    (Finset.sum_nonneg (fun l _ => c.PF_nonneg l t))

theorem loglog_x0 : Real.log (Real.log (c.x 0)) ≤ c.W := by
  rw [c.log_x]
  have hL := c.L_pos
  have hr := c.r_pos 0
  have hr1 : c.r 0 ≤ c.c₀ := c.r_le (Nat.zero_le _)
  have hc1 := c.hc1
  have hr2 : c.r 0 ^ 2 ≤ 1 := by nlinarith
  have h0 : 0 < c.L * c.r 0 ^ 2 := by positivity
  have h1 : c.L * c.r 0 ^ 2 ≤ c.L := by nlinarith
  calc Real.log (c.L * c.r 0 ^ 2) ≤ Real.log c.L := Real.log_le_log h0 h1
    _ = c.W := by rw [c.hLW, Real.log_exp]

theorem logT_rpow (a : ℝ) : Real.log c.T ^ a = Real.exp (c.W * a) := by
  rw [c.log_T, c.hLW, Real.exp_mul]

/-- On the set where all blocks up to j are small at level j, zeta is bounded by the
truncated exponentials. -/
theorem level_bound {C₁ : ℝ} (t : ℝ) (j : ℕ) (hj : j ≤ c.n)
    (hpt : ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (
        (primePart (c.x j) (((1 / 2 + 1 / Real.log (c.x j) : ℝ) : ℂ) + t * I)
          + squarePart (c.x j) (((1 / 2 + 1 / Real.log (c.x j) : ℝ) : ℂ) + t * I)).re
        + (Real.log c.T / Real.log (c.x j) + C₁)))
    (hg : ∀ i ≤ j, ‖blockPoly (blk c.x i) (aw (c.x j)) (bw (c.x 0) (c.x j)) t‖ ≤ c.θ i)
    (hq : ‖Qp (c.x 0) (c.x j) t‖ ≤ 1) :
    ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k) ≤ c.A C₁ j * c.E j t := by
  have h := hpt
  rw [decomp c.x c.x_mono j t, c.logT_div j] at h
  have h2 := zeta_pow_le_trunc c.hk (j + 1)
    (fun i => blockPoly (blk c.x i) (aw (c.x j)) (bw (c.x 0) (c.x j)) t) (Qp (c.x 0) (c.x j) t)
    c.θ c.J h (fun i hi => hg i (by omega)) (fun i _ => c.hJ i) hq
  refine h2.trans ?_
  unfold A E
  have h3 := c.trunc_prod hj
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
    (Finset.prod_nonneg (fun i _ => sq_nonneg _))

/-- The pointwise bound: main term + side terms + bad-set term. -/
theorem ptwise {C₁ CMU : ℝ} (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    (hC : CMU ≤ c.W) (t : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hpt : ∀ j ≤ c.n, ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (
        (primePart (c.x j) (((1 / 2 + 1 / Real.log (c.x j) : ℝ) : ℂ) + t * I)
          + squarePart (c.x j) (((1 / 2 + 1 / Real.log (c.x j) : ℝ) : ℂ) + t * I)).re
        + (Real.log c.T / Real.log (c.x j) + C₁))) :
    ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)
      ≤ c.MainF C₁ t + ∑ j ∈ Finset.range c.n, ∑ l ∈ Finset.Ioc j c.n, c.SideF C₁ j l t
        + (lam * (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)) ^ 2 + c.MF t / lam) := by
  refine partition_bound (n := c.n)
    (fun i l => ‖blockPoly (blk c.x i) (aw (c.x l)) (bw (c.x 0) (c.x l)) t‖) c.θ
    (fun j => ‖Qp (c.x 0) (c.x j) t‖) (fun j l => c.SideF C₁ j l t) hlam (c.MF_nonneg t)
    (c.MainF_nonneg C₁ t) (fun j l => c.SideF_nonneg C₁ j l t) ?_ ?_ ?_ ?_
  · intro hg hq
    exact c.level_bound t c.n le_rfl (hpt c.n le_rfl) hg hq
  · intro j hj hg hq l hl1 hl2 hl3
    have h1 := c.level_bound t j hj.le (hpt j hj.le) hg hq
    have hl3' : c.θ (j + 1)
        < ‖blockPoly (blk c.x (j + 1)) (aw (c.x l)) (bw (c.x 0) (c.x l)) t‖ := hl3
    rw [blockPoly_eq_Pp (blk c.x (j + 1)) (c.x 0) (c.x l) t
      (not_mem_zero_of_mem_blk_succ c.x c.x_mono j)] at hl3'
    have hθ := c.θ_pos (j + 1)
    have hratio : 1 ≤ ‖Pp (blk c.x (j + 1)) (c.x l) t‖ / c.θ (j + 1) := by
      rw [le_div_iff₀ hθ]; linarith
    have hpow : 1 ≤ (‖Pp (blk c.x (j + 1)) (c.x l) t‖ / c.θ (j + 1)) ^ (2 * c.d j) :=
      one_le_pow₀ hratio
    have h2 : c.A C₁ j * c.E j t ≤ c.SideF C₁ j l t := by
      unfold SideF
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (c.E_nonneg j t) hpow)
        (c.A_pos C₁ j).le
    exact h1.trans h2
  · intro j hj hq
    have hq' : 1 < ‖Qp (c.x 0) (c.x j) t‖ := hq
    have h1 : (1 : ℝ) ≤ c.QF j t := by unfold QF; nlinarith
    have h2 : c.QF j t ≤ ∑ j ∈ Finset.range (c.n + 1), c.QF j t :=
      Finset.single_le_sum (f := fun j => c.QF j t) (fun i _ => c.QF_nonneg i t)
        (Finset.mem_range.mpr (by omega))
    have h3 : 0 ≤ ∑ l ∈ Finset.range (c.n + 1), c.PF l t :=
      Finset.sum_nonneg (fun l _ => c.PF_nonneg l t)
    unfold MF
    linarith
  · intro l hl h0
    have h0' : c.θ 0
        < ‖blockPoly (primesUpTo (c.x 0)) (aw (c.x l)) (bw (c.x 0) (c.x l)) t‖ := h0
    have h1 := norm_blockPoly_zero_le hMU (x0 := c.x 0) (y := c.x l) c.x0_ge
      (by linarith [c.x_ge l]) t
    have h2 := c.loglog_x0
    rw [c.θ_zero] at h0'
    have hKW := mul_le_mul_of_nonneg_right c.hK c.W_pos.le
    have h3 : c.K * c.W / 2 < ‖Pp (primesUpTo (c.x 0)) (c.x l) t‖ := by linarith
    have hratio : 1 ≤ ‖Pp (primesUpTo (c.x 0)) (c.x l) t‖ / (c.K * c.W / 2) := by
      rw [le_div_iff₀ c.KW_pos]; linarith
    have h4 : (1 : ℝ) ≤ c.PF l t := by unfold PF; exact one_le_pow₀ hratio
    have h5 : c.PF l t ≤ ∑ l ∈ Finset.range (c.n + 1), c.PF l t :=
      Finset.single_le_sum (f := fun l => c.PF l t) (fun i _ => c.PF_nonneg i t)
        (Finset.mem_range.mpr (by omega))
    have h6 : 0 ≤ ∑ j ∈ Finset.range (c.n + 1), c.QF j t :=
      Finset.sum_nonneg (fun j _ => c.QF_nonneg j t)
    unfold MF
    linarith

theorem continuous_E (j : ℕ) : Continuous (c.E j) :=
  continuous_trunc_prod c.x c.J c.k (aw (c.x j)) (bw (c.x 0) (c.x j)) (j + 1)

theorem continuous_MainF (C₁ : ℝ) : Continuous (c.MainF C₁) :=
  continuous_const.mul (c.continuous_E c.n)

theorem continuous_SideF (C₁ : ℝ) (j l : ℕ) : Continuous (c.SideF C₁ j l) :=
  continuous_const.mul ((c.continuous_E j).mul
    (((continuous_Pp _ _ (blk_ne_zero c.x (j + 1))).norm.div_const _).pow _))

theorem continuous_QF (j : ℕ) : Continuous (c.QF j) := (continuous_Qp _ _).norm.pow 2

theorem continuous_PF (l : ℕ) : Continuous (c.PF l) :=
  ((continuous_Pp _ _ (fun p hp => (mem_primesUpTo.mp hp).1.ne_zero)).norm.div_const _).pow _

theorem continuous_MF : Continuous c.MF :=
  (continuous_finsetSum _ (fun j _ => c.continuous_QF j)).add
    (continuous_finsetSum _ (fun l _ => c.continuous_PF l))

end Ctx

end ZetaMoments.HDa
