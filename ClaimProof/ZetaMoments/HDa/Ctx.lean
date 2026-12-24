/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Sums

@[expose] public section

namespace ZetaMoments.HDa

/-- Parameters of Harper's argument for one value of T, with the inequalities used.
L = log T, W = log log T, blocks 0..n with r_i = 2^i / W (so β_i = r_i²), x_i = T^(r_i²). -/
structure Ctx where
  k : ℝ
  K : ℝ
  c₀ : ℝ
  W : ℝ
  L : ℝ
  T : ℝ
  n : ℕ
  hk : 0 < k
  hK : 2 ≤ K
  hc0 : 0 < c₀
  hc1 : c₀ ≤ 1 / 8
  hc2 : 3200 * k * K * c₀ ≤ 1
  hc3 : c₀ ≤ 50 * k * K
  hW : 2 ≤ W
  hn1 : (2 : ℝ) ^ n ≤ c₀ * W
  hn2 : c₀ * W < 2 ^ (n + 1)
  hLW : L = Real.exp W
  hTL : T = Real.exp L
  hL2 : W ^ 2 ≤ L
  hE4 : Real.log 2 + 4 * k * (W + 1) ≤ L / 4
  hE6 : (4 * k ^ 2 + 2) * W ^ 3 ≤ L

namespace Ctx

variable (c : Ctx)

noncomputable def r (i : ℕ) : ℝ := 2 ^ i / c.W
noncomputable def x (i : ℕ) : ℝ := Real.exp (c.L * c.r i ^ 2)
noncomputable def θ (i : ℕ) : ℝ := c.K / c.r i
noncomputable def J (i : ℕ) : ℕ := ⌈100 * c.k * c.θ i⌉₊
noncomputable def d (j : ℕ) : ℕ := ⌊1 / (8 * c.r (j + 1) ^ 2)⌋₊
noncomputable def d₀ : ℕ := ⌊c.W⌋₊

theorem W_pos : 0 < c.W := by linarith [c.hW]
theorem L_pos : 0 < c.L := by rw [c.hLW]; exact Real.exp_pos _
theorem K_pos : 0 < c.K := by linarith [c.hK]
theorem r_pos (i : ℕ) : 0 < c.r i := div_pos (pow_pos two_pos i) c.W_pos
theorem r_succ (i : ℕ) : c.r (i + 1) = 2 * c.r i := by unfold r; rw [pow_succ]; ring

theorem r_mono {i j : ℕ} (h : i ≤ j) : c.r i ≤ c.r j := by
  unfold r
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one_le_two h) c.W_pos.le

theorem r_le {i : ℕ} (hi : i ≤ c.n) : c.r i ≤ c.c₀ := by
  unfold r
  rw [div_le_iff₀ c.W_pos]
  exact le_trans (pow_le_pow_right₀ one_le_two hi) c.hn1

theorem r_n_gt : c.c₀ / 2 < c.r c.n := by
  unfold r
  rw [lt_div_iff₀ c.W_pos]
  have := c.hn2
  rw [pow_succ] at this
  linarith

theorem sum_r {j : ℕ} (hj : j ≤ c.n) : ∑ i ∈ Finset.range (j + 1), c.r i ≤ 2 * c.c₀ := by
  have h1 : ∑ i ∈ Finset.range (j + 1), c.r i = (2 ^ (j + 1) - 1) / c.W := by
    unfold r; rw [← Finset.sum_div, geom_two]
  rw [h1, div_le_iff₀ c.W_pos]
  have h2 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (c.n + 1) := pow_le_pow_right₀ one_le_two (by omega)
  have h4 : (2 : ℝ) ^ (c.n + 1) = 2 * 2 ^ c.n := by rw [pow_succ]; ring
  have h3 := c.hn1
  linarith

theorem n_le_W : (c.n : ℝ) ≤ c.W := by
  have h1 : (c.n : ℝ) ≤ 2 ^ c.n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 := c.hn1
  have h3 := c.hc1
  have h4 := c.W_pos
  nlinarith

theorem n_add_one_le_exp : (c.n : ℝ) + 1 ≤ Real.exp c.W := by
  linarith [c.n_le_W, Real.add_one_le_exp c.W]

theorem x_pos (i : ℕ) : 0 < c.x i := Real.exp_pos _
theorem log_x (i : ℕ) : Real.log (c.x i) = c.L * c.r i ^ 2 := Real.log_exp _

theorem x_mono : Monotone c.x := by
  intro i j h
  unfold x
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (c.r_pos i).le (c.r_mono h) 2) c.L_pos.le

theorem x0_ge : 2 ≤ c.x 0 := by
  have hW2 : 0 < c.W ^ 2 := pow_pos c.W_pos 2
  have h1 : 1 ≤ c.L * c.r 0 ^ 2 := by
    unfold r
    rw [pow_zero, div_pow, one_pow, mul_one_div, le_div_iff₀ hW2]
    linarith [c.hL2]
  have h2 := Real.add_one_le_exp (c.L * c.r 0 ^ 2)
  unfold x
  linarith

theorem x_ge (i : ℕ) : 2 ≤ c.x i := c.x0_ge.trans (c.x_mono (Nat.zero_le i))

theorem x_le {i : ℕ} (hi : i ≤ c.n) : c.x i ≤ c.T := by
  rw [c.hTL]
  unfold x
  apply Real.exp_le_exp.mpr
  have h1 := c.r_le hi
  have h0 := c.r_pos i
  have h2 := c.hc1
  have h3 : c.r i ^ 2 ≤ 1 := by nlinarith
  nlinarith [c.L_pos]

theorem T_ge : 2 ≤ c.T := c.x0_ge.trans (c.x_le (Nat.zero_le _))

theorem x_le_sq {i : ℕ} (hi : i ≤ c.n) : c.x i ≤ c.T ^ 2 := by
  have h1 := c.x_le hi
  have h2 := c.T_ge
  nlinarith

theorem log_T : Real.log c.T = c.L := by rw [c.hTL, Real.log_exp]
theorem log_log_T : Real.log (Real.log c.T) = c.W := by rw [c.log_T, c.hLW, Real.log_exp]

theorem logT_div (i : ℕ) : Real.log c.T / Real.log (c.x i) = 1 / c.r i ^ 2 := by
  rw [c.log_T, c.log_x]
  have h1 := c.L_pos.ne'
  have h2 := (c.r_pos i).ne'
  field_simp

theorem x_succ (i : ℕ) : c.x (i + 1) = c.x i ^ (4 : ℝ) := by
  unfold x
  rw [← Real.exp_mul, c.r_succ]
  congr 1
  ring

theorem inv_x0 : 1 / c.x 0 = Real.exp (-(c.L / c.W ^ 2)) := by
  unfold x r
  rw [one_div, ← Real.exp_neg]
  congr 1
  rw [pow_zero, div_pow, one_pow]
  ring

theorem θ_pos (i : ℕ) : 0 < c.θ i := div_pos c.K_pos (c.r_pos i)
theorem θ_zero : c.θ 0 = c.K * c.W := by
  unfold θ r
  have := c.W_pos.ne'
  rw [pow_zero]
  field_simp

theorem hJ (i : ℕ) : 100 * c.k * c.θ i ≤ c.J i := Nat.le_ceil _

theorem J_lt (i : ℕ) : (c.J i : ℝ) < 100 * c.k * c.θ i + 1 :=
  Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) c.hk.le) (c.θ_pos i).le)

theorem J_r_sq_le {i : ℕ} (hi : i ≤ c.n) :
    (c.J i : ℝ) * c.r i ^ 2 ≤ (100 * c.k * c.K + c.c₀) * c.r i := by
  have h1 := c.J_lt i
  have hr := c.r_pos i
  have hr2 := c.r_le hi
  have e : (100 * c.k * c.θ i + 1) * c.r i ^ 2 = 100 * c.k * c.K * c.r i + c.r i ^ 2 := by
    unfold θ
    have := hr.ne'
    field_simp
  have h2 : (c.J i : ℝ) * c.r i ^ 2 ≤ (100 * c.k * c.θ i + 1) * c.r i ^ 2 :=
    mul_le_mul_of_nonneg_right h1.le (sq_nonneg _)
  nlinarith

theorem prod_x_pow {j : ℕ} (hj : j ≤ c.n) :
    ∏ i ∈ Finset.range (j + 1), c.x i ^ (4 * c.J i) ≤ Real.exp (c.L / 2) := by
  have h1 : ∏ i ∈ Finset.range (j + 1), c.x i ^ (4 * c.J i)
      = Real.exp (∑ i ∈ Finset.range (j + 1), ((4 * c.J i : ℕ) : ℝ) * (c.L * c.r i ^ 2)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.exp_nat_mul]
    rfl
  rw [h1]
  apply Real.exp_le_exp.mpr
  have hk := c.hk
  have hK := c.K_pos
  have hc0 := c.hc0
  have hc1 := c.hc1
  have hc2 := c.hc2
  have hL := c.L_pos
  have hkK : 0 < c.k * c.K := mul_pos hk hK
  have hA : 0 ≤ c.L * (4 * (100 * c.k * c.K + c.c₀)) := by positivity
  have h8 : 8 * c.c₀ ^ 2 ≤ c.c₀ := by nlinarith
  have hsum : 4 * (100 * c.k * c.K + c.c₀) * (2 * c.c₀) ≤ 1 / 2 := by nlinarith
  calc ∑ i ∈ Finset.range (j + 1), ((4 * c.J i : ℕ) : ℝ) * (c.L * c.r i ^ 2)
      ≤ ∑ i ∈ Finset.range (j + 1), c.L * (4 * (100 * c.k * c.K + c.c₀)) * c.r i := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ c.n := by have := Finset.mem_range.mp hi; omega
        have h := mul_le_mul_of_nonneg_left (c.J_r_sq_le hi') (by positivity : 0 ≤ 4 * c.L)
        push_cast
        linarith
    _ = c.L * (4 * (100 * c.k * c.K + c.c₀)) * ∑ i ∈ Finset.range (j + 1), c.r i := by
        rw [Finset.mul_sum]
    _ ≤ c.L * (4 * (100 * c.k * c.K + c.c₀)) * (2 * c.c₀) :=
        mul_le_mul_of_nonneg_left (c.sum_r hj) hA
    _ = c.L * (4 * (100 * c.k * c.K + c.c₀) * (2 * c.c₀)) := by ring
    _ ≤ c.L * (1 / 2) := mul_le_mul_of_nonneg_left hsum hL.le
    _ = c.L / 2 := by ring

/-- The off-diagonal factor is at most T^(3/4). -/
theorem offdiag {j : ℕ} (hj : j ≤ c.n) :
    2 * Real.exp (4 * c.k * ((j + 1 : ℕ) : ℝ)) * ∏ i ∈ Finset.range (j + 1), c.x i ^ (4 * c.J i)
      ≤ Real.exp (3 * c.L / 4) := by
  have h1 : 2 * Real.exp (4 * c.k * ((j + 1 : ℕ) : ℝ)) ≤ Real.exp (c.L / 4) := by
    calc 2 * Real.exp (4 * c.k * ((j + 1 : ℕ) : ℝ))
        = Real.exp (Real.log 2) * Real.exp (4 * c.k * ((j + 1 : ℕ) : ℝ)) := by
          rw [Real.exp_log two_pos]
      _ = Real.exp (Real.log 2 + 4 * c.k * ((j + 1 : ℕ) : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (c.L / 4) := by
          apply Real.exp_le_exp.mpr
          have hjn : (j : ℝ) ≤ c.n := by exact_mod_cast hj
          have hjW : ((j + 1 : ℕ) : ℝ) ≤ c.W + 1 := by push_cast; linarith [c.n_le_W]
          have h4 := c.hE4
          have hk := c.hk
          have := mul_le_mul_of_nonneg_left hjW (by positivity : 0 ≤ 4 * c.k)
          linarith
  have h2 := c.prod_x_pow hj
  have h3 : Real.exp (3 * c.L / 4) = Real.exp (c.L / 4) * Real.exp (c.L / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg (fun i _ => pow_nonneg (c.x_pos i).le _))
    (Real.exp_pos _).le

theorem sum_exp_J {j : ℕ} (hj : j ≤ c.n) :
    ∑ i ∈ Finset.range (j + 1), Real.exp (-(c.J i : ℝ)) ≤ 1 := by
  have hk := c.hk
  have hK := c.K_pos
  have hkK : 0 < 100 * c.k * c.K := by positivity
  calc ∑ i ∈ Finset.range (j + 1), Real.exp (-(c.J i : ℝ))
      ≤ ∑ i ∈ Finset.range (j + 1), c.r i / (100 * c.k * c.K) := by
        apply Finset.sum_le_sum
        intro i _
        have hθ := c.θ_pos i
        have hr := c.r_pos i
        have hx : 0 < 100 * c.k * c.θ i := by positivity
        have h1 : Real.exp (-(c.J i : ℝ)) ≤ Real.exp (-(100 * c.k * c.θ i)) :=
          Real.exp_le_exp.mpr (by linarith [c.hJ i])
        have h2 : Real.exp (-(100 * c.k * c.θ i)) ≤ 1 / (100 * c.k * c.θ i) := by
          rw [Real.exp_neg, ← one_div]
          apply one_div_le_one_div_of_le hx
          linarith [Real.add_one_le_exp (100 * c.k * c.θ i)]
        have e : 1 / (100 * c.k * c.θ i) = c.r i / (100 * c.k * c.K) := by
          unfold θ
          have := hr.ne'
          have := hk.ne'
          have := hK.ne'
          field_simp
        linarith
    _ = (∑ i ∈ Finset.range (j + 1), c.r i) / (100 * c.k * c.K) := by rw [Finset.sum_div]
    _ ≤ (2 * c.c₀) / (100 * c.k * c.K) := div_le_div_of_nonneg_right (c.sum_r hj) hkK.le
    _ ≤ 1 := by
        rw [div_le_one hkK]
        linarith [c.hc3]

theorem trunc_prod {j : ℕ} (hj : j ≤ c.n) :
    ∏ i ∈ Finset.range (j + 1), (1 + Real.exp (-(c.J i : ℝ))) ^ 2 ≤ Real.exp 2 := by
  refine (prod_one_add_sq_le _ _ (fun i _ => (Real.exp_pos _).le)).trans
    (Real.exp_le_exp.mpr ?_)
  linarith [c.sum_exp_J hj]

end Ctx

end ZetaMoments.HDa
