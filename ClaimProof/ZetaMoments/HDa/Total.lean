/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Ints

@[expose] public section

namespace ZetaMoments.HDa

open Complex

namespace Ctx

variable (c : Ctx)

/-- The integral of the pointwise bound. -/
theorem total {C CMU C₁ P CMB : ℝ} (hHM : HMk c.k C) (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    (hDP : DirichletPolyMoment) (hC0 : 0 ≤ CMU) (hC : CMU ≤ c.W) (hP0 : 0 ≤ P)
    (hP : P ≤ 8 * c.K ^ 2 * Real.exp (-(16 * (8 * c.k + 1))))
    (hPI : ∀ j, ∑ p ∈ blk c.x (j + 1), (1 : ℝ) / p ≤ P)
    (h8 : 8 ≤ c.K ^ 2 * Real.exp (-(4 * c.k ^ 2 + 2)))
    (hMB : ∫ t in c.T..(2 * c.T), (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)) ^ 2
      ≤ CMB * c.T * Real.log c.T ^ (4 * c.k ^ 2 + 1))
    (hpt : ∀ t ∈ Set.Icc c.T (2 * c.T), ∀ j ≤ c.n, ‖riemannZeta (1 / 2 + t * I)‖ ≤ Real.exp (
        (primePart (c.x j) (((1 / 2 + 1 / Real.log (c.x j) : ℝ) : ℂ) + t * I)
          + squarePart (c.x j) (((1 / 2 + 1 / Real.log (c.x j) : ℝ) : ℂ) + t * I)).re
        + (Real.log c.T / Real.log (c.x j) + C₁))) :
    ∫ t in c.T..(2 * c.T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)
      ≤ c.T * (c.A C₁ c.n * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1)
          + Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2 * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1) * (2 * c.c₀)
          + CMB + (1 + 3 * Real.exp (4 * c.k ^ 2 + 2))) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.exp (-((4 * c.k ^ 2 + 1) * c.W)) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; exact Real.exp_pos _
  have hinv : ∀ m : ℝ, m / lam = Real.exp ((4 * c.k ^ 2 + 1) * c.W) * m := by
    intro m; rw [hlam, Real.exp_neg, div_inv_eq_mul, mul_comm]
  have hT2 := c.T_ge
  have hT : 0 ≤ c.T := by linarith
  have hf := continuous_zeta_pow c.hk
  have ii : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable g MeasureTheory.volume c.T (2 * c.T) :=
    fun g hg => hg.intervalIntegrable _ _
  have hA2 : Continuous (fun t => ∑ j ∈ Finset.range c.n, ∑ l ∈ Finset.Ioc j c.n,
      c.SideF C₁ j l t) :=
    continuous_finsetSum _ (fun j _ => continuous_finsetSum _
      (fun l _ => c.continuous_SideF C₁ j l))
  have hA3 : Continuous (fun t : ℝ => lam * (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)) ^ 2) :=
    continuous_const.mul (hf.pow 2)
  have hA4 : Continuous (fun t => Real.exp ((4 * c.k ^ 2 + 1) * c.W) * c.MF t) :=
    continuous_const.mul c.continuous_MF
  have h4 := integral_le_four (a := c.T) (b := 2 * c.T) (by linarith) hf
    (c.continuous_MainF C₁) hA2 hA3 hA4 (fun t ht => by
      have h := c.ptwise (C₁ := C₁) hMU hC t hlam0 (hpt t ht)
      rw [hinv] at h
      beta_reduce
      linarith)
  have e3 : ∫ t in c.T..(2 * c.T), lam * (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)) ^ 2
      = lam * ∫ t in c.T..(2 * c.T), (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)) ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have e4 : ∫ t in c.T..(2 * c.T), Real.exp ((4 * c.k ^ 2 + 1) * c.W) * c.MF t
      = Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ∫ t in c.T..(2 * c.T), c.MF t :=
    intervalIntegral.integral_const_mul _ _
  rw [e3, e4] at h4
  have i1 := c.int_main C₁ hHM hMU
  have i3 : lam * ∫ t in c.T..(2 * c.T), (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * c.k)) ^ 2 ≤ CMB * c.T := by
    have h := mul_le_mul_of_nonneg_left hMB hlam0.le
    have hone : Real.exp (-((4 * c.k ^ 2 + 1) * c.W)) * Real.exp (c.W * (4 * c.k ^ 2 + 1))
        = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero using 2; ring
    have e : lam * (CMB * c.T * Real.log c.T ^ (4 * c.k ^ 2 + 1)) = CMB * c.T := by
      rw [c.logT_rpow, hlam]
      calc Real.exp (-((4 * c.k ^ 2 + 1) * c.W))
            * (CMB * c.T * Real.exp (c.W * (4 * c.k ^ 2 + 1)))
          = CMB * c.T * (Real.exp (-((4 * c.k ^ 2 + 1) * c.W))
              * Real.exp (c.W * (4 * c.k ^ 2 + 1))) := by ring
        _ = CMB * c.T := by rw [hone, mul_one]
    linarith
  have i4 := c.int_bad hDP hMU hC0 hC h8
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2
      * (c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (mul_nonneg hT (by positivity))
  have i2 : ∫ t in c.T..(2 * c.T), ∑ j ∈ Finset.range c.n, ∑ l ∈ Finset.Ioc j c.n,
      c.SideF C₁ j l t ≤ B * (2 * c.c₀) := by
    have e1 : ∫ t in c.T..(2 * c.T), ∑ j ∈ Finset.range c.n, ∑ l ∈ Finset.Ioc j c.n,
        c.SideF C₁ j l t
        = ∑ j ∈ Finset.range c.n, ∫ t in c.T..(2 * c.T), ∑ l ∈ Finset.Ioc j c.n,
            c.SideF C₁ j l t :=
      intervalIntegral.integral_finsetSum (fun j _ => ii _ (continuous_finsetSum _
        (fun l _ => c.continuous_SideF C₁ j l)))
    have e2 : ∀ j, ∫ t in c.T..(2 * c.T), ∑ l ∈ Finset.Ioc j c.n, c.SideF C₁ j l t
        = ∑ l ∈ Finset.Ioc j c.n, ∫ t in c.T..(2 * c.T), c.SideF C₁ j l t := fun j =>
      intervalIntegral.integral_finsetSum (fun l _ => ii _ (c.continuous_SideF C₁ j l))
    rw [e1]
    calc ∑ j ∈ Finset.range c.n, ∫ t in c.T..(2 * c.T), ∑ l ∈ Finset.Ioc j c.n,
          c.SideF C₁ j l t
        ≤ ∑ j ∈ Finset.range c.n,
            B * (((c.n - j : ℕ) : ℝ) * Real.exp (-(1 / c.r (j + 1)) ^ 2)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [e2 j]
          calc ∑ l ∈ Finset.Ioc j c.n, ∫ t in c.T..(2 * c.T), c.SideF C₁ j l t
              ≤ ∑ l ∈ Finset.Ioc j c.n, B * Real.exp (-(1 / c.r (j + 1)) ^ 2) := by
                apply Finset.sum_le_sum
                intro l hl
                rw [hB]
                exact c.int_side C₁ hHM hMU hP0 hP hPI j l hj' (Finset.mem_Ioc.mp hl).1
            _ = B * (((c.n - j : ℕ) : ℝ) * Real.exp (-(1 / c.r (j + 1)) ^ 2)) := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
      _ = B * ∑ j ∈ Finset.range c.n,
            ((c.n - j : ℕ) : ℝ) * Real.exp (-(1 / c.r (j + 1)) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ B * (2 * c.c₀) := mul_le_mul_of_nonneg_left c.count_sum hB0
  have e5 : c.T * (c.A C₁ c.n * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1)
          + Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2 * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1) * (2 * c.c₀)
          + CMB + (1 + 3 * Real.exp (4 * c.k ^ 2 + 2)))
      = c.A C₁ c.n * (c.T * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1)) + B * (2 * c.c₀) + CMB * c.T
        + c.T * (1 + 3 * Real.exp (4 * c.k ^ 2 + 2)) := by
    rw [hB]; ring
  rw [e5]
  linarith

/-- The constant bound: everything is at most C · T · (log T)^(k²). -/
theorem final_bound {C CMU C₁ CMB : ℝ} (hCMB : 0 ≤ CMB) :
    c.T * (c.A C₁ c.n * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1)
        + Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2 * (Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) + 1) * (2 * c.c₀)
        + CMB + (1 + 3 * Real.exp (4 * c.k ^ 2 + 2)))
      ≤ ((Real.exp (2 * c.k * (4 / c.c₀ ^ 2 + C₁ + 1)) * Real.exp 2
            + Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2 * (2 * c.c₀))
            * (Real.exp (c.k ^ 2 * CMU + |C|) + 1)
          + CMB + (1 + 3 * Real.exp (4 * c.k ^ 2 + 2))) * c.T * Real.log c.T ^ (c.k ^ 2) := by
  rw [c.logT_rpow]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.exp (c.W * c.k ^ 2) := ⟨_, rfl⟩
  rw [← hG]
  have hG1 : 1 ≤ G := by
    rw [hG]; exact Real.one_le_exp (mul_nonneg c.W_pos.le (sq_nonneg _))
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = Real.exp (c.k ^ 2 * CMU + |C|) := ⟨_, rfl⟩
  have hE : Real.exp (c.k ^ 2 * (c.W + CMU) + |C|) = G * E1 := by
    rw [hG, hE1, ← Real.exp_add]; congr 1; ring
  rw [hE, ← hE1]
  have hE10 : 0 < E1 := by rw [hE1]; exact Real.exp_pos _
  have hA := c.A_le C₁
  have ha0 := c.A_pos C₁ c.n
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c.A C₁ c.n := ⟨_, rfl⟩
  rw [← ha] at hA ha0 ⊢
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℝ,
      A1 = Real.exp (2 * c.k * (4 / c.c₀ ^ 2 + C₁ + 1)) * Real.exp 2 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = Real.exp (2 * c.k * (C₁ + 1)) * Real.exp 2 := ⟨_, rfl⟩
  rw [← hA1] at hA ⊢
  rw [← hA2]
  have hA20 : 0 < A2 := by rw [hA2]; positivity
  have hT : 0 ≤ c.T := by linarith [c.T_ge]
  have hc0 := c.hc0
  have hD : 0 < Real.exp (4 * c.k ^ 2 + 2) := Real.exp_pos _
  have hnn : 0 ≤ c.T * ((A1 - a) * (G * E1 + 1)
      + (A1 + A2 * (2 * c.c₀) + CMB + (1 + 3 * Real.exp (4 * c.k ^ 2 + 2))) * (G - 1)) :=
    mul_nonneg hT (add_nonneg (mul_nonneg (sub_nonneg.mpr hA) (by positivity))
      (mul_nonneg (by nlinarith [mul_pos hA20 hc0]) (sub_nonneg.mpr hG1)))
  nlinarith [hnn]

end Ctx

end ZetaMoments.HDa
