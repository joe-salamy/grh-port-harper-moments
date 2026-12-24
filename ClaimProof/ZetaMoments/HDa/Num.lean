/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Ctx

@[expose] public section

namespace ZetaMoments.HDa

theorem side_num {k K P v : ℝ} (hk : 0 < k) (hK : 0 < K) (hP0 : 0 ≤ P)
    (hP : P ≤ 8 * K ^ 2 * Real.exp (-(16 * (8 * k + 1)))) (hv : 4 ≤ v) (d : ℕ)
    (hd : d = ⌊v ^ 2 / 8⌋₊) :
    Real.exp (8 * k * v ^ 2) * ((d.factorial : ℝ) * P ^ d / (K * v) ^ (2 * d))
      ≤ Real.exp (-v ^ 2) := by
  have hv0 : 0 < v := by linarith
  have hd1 : (d : ℝ) ≤ v ^ 2 / 8 := by rw [hd]; exact Nat.floor_le (by positivity)
  have hd2 : v ^ 2 / 16 ≤ (d : ℝ) := by
    have := Nat.sub_one_lt_floor (v ^ 2 / 8)
    rw [← hd] at this
    nlinarith
  have hfac : (d.factorial : ℝ) ≤ (v ^ 2 / 8) ^ d := by
    calc (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
      _ ≤ (v ^ 2 / 8) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg d) hd1 d
  have hden : (K * v) ^ (2 * d) = (K ^ 2 * v ^ 2) ^ d := by rw [pow_mul, mul_pow]
  have h1 : (d.factorial : ℝ) * P ^ d / (K * v) ^ (2 * d)
      ≤ (Real.exp (-(16 * (8 * k + 1)))) ^ d := by
    rw [hden, div_le_iff₀ (by positivity)]
    calc (d.factorial : ℝ) * P ^ d
        ≤ (v ^ 2 / 8) ^ d * (8 * K ^ 2 * Real.exp (-(16 * (8 * k + 1)))) ^ d :=
          mul_le_mul hfac (pow_le_pow_left₀ hP0 hP d) (by positivity) (by positivity)
      _ = (Real.exp (-(16 * (8 * k + 1)))) ^ d * (K ^ 2 * v ^ 2) ^ d := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
  have h2 : (Real.exp (-(16 * (8 * k + 1)))) ^ d ≤ Real.exp (-((8 * k + 1) * v ^ 2)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ 8 * k + 1) (by linarith : 0 ≤ 16 * (d : ℝ) - v ^ 2)]
  calc Real.exp (8 * k * v ^ 2) * ((d.factorial : ℝ) * P ^ d / (K * v) ^ (2 * d))
      ≤ Real.exp (8 * k * v ^ 2) * Real.exp (-((8 * k + 1) * v ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
    _ = Real.exp (-v ^ 2) := by rw [← Real.exp_add]; congr 1; ring

theorem s0_num {K W D T CMU X : ℝ} (hK : 0 < K) (h8 : 8 ≤ K ^ 2 * Real.exp (-D)) (hD : 0 ≤ D)
    (hW : 2 ≤ W) (hC : CMU ≤ W) (hC0 : 0 ≤ W + CMU) (hT : 0 ≤ T) (hX : X ≤ T) (d : ℕ)
    (hd : d = ⌊W⌋₊) :
    (T * (d.factorial : ℝ) + 2 * X) * (W + CMU) ^ d / (K * W / 2) ^ (2 * d)
      ≤ 3 * T * Real.exp D * Real.exp (-(D * W)) := by
  have hW0 : 0 < W := by linarith
  have hd1 : (d : ℝ) ≤ W := by rw [hd]; exact Nat.floor_le hW0.le
  have hd2 : W - 1 < (d : ℝ) := by rw [hd]; exact Nat.sub_one_lt_floor W
  have hfac : (d.factorial : ℝ) ≤ W ^ d := by
    calc (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
      _ ≤ W ^ d := pow_le_pow_left₀ (Nat.cast_nonneg d) hd1 d
  have hW1 : (1 : ℝ) ≤ W ^ d := one_le_pow₀ (by linarith)
  have hWd0 : (0 : ℝ) ≤ W ^ d := by positivity
  have hnum : (T * (d.factorial : ℝ) + 2 * X) * (W + CMU) ^ d ≤ 3 * T * W ^ d * (2 * W) ^ d := by
    apply mul_le_mul _ (pow_le_pow_left₀ hC0 (by linarith) d) (pow_nonneg hC0 d)
      (mul_nonneg (mul_nonneg (by norm_num) hT) hWd0)
    nlinarith [mul_le_mul_of_nonneg_left hfac hT, mul_le_mul_of_nonneg_left hW1 hT]
  have hden : (K * W / 2) ^ (2 * d) = (K ^ 2 * W ^ 2 / 4) ^ d := by
    rw [pow_mul]; congr 1; ring
  rw [hden, div_le_iff₀ (by positivity)]
  have hexp : Real.exp (-(D * d)) ≤ Real.exp D * Real.exp (-(D * W)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hD (by linarith : 0 ≤ (d : ℝ) - W + 1)]
  have h8d : (8 : ℝ) ^ d ≤ (K ^ 2) ^ d * Real.exp (-(D * d)) := by
    have e : Real.exp (-(D * d)) = (Real.exp (-D)) ^ d := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [e, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) h8 d
  have ea : W ^ d * (2 * W) ^ d = (8 : ℝ) ^ d * (W ^ 2 / 4) ^ d := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have eb : (K ^ 2 * W ^ 2 / 4) ^ d = (K ^ 2) ^ d * (W ^ 2 / 4) ^ d := by
    rw [← mul_pow]; congr 1; ring
  have hq0 : (0 : ℝ) ≤ (W ^ 2 / 4) ^ d := by positivity
  have hK0 : (0 : ℝ) ≤ (K ^ 2) ^ d := by positivity
  have h3T : 0 ≤ 3 * T := by linarith
  calc (T * (d.factorial : ℝ) + 2 * X) * (W + CMU) ^ d ≤ 3 * T * W ^ d * (2 * W) ^ d := hnum
    _ = 3 * T * ((8 : ℝ) ^ d * (W ^ 2 / 4) ^ d) := by rw [← ea]; ring
    _ ≤ 3 * T * (((K ^ 2) ^ d * Real.exp (-(D * d))) * (W ^ 2 / 4) ^ d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8d hq0) h3T
    _ ≤ 3 * T * (((K ^ 2) ^ d * (Real.exp D * Real.exp (-(D * W)))) * (W ^ 2 / 4) ^ d) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK0) hq0) h3T
    _ = 3 * T * Real.exp D * Real.exp (-(D * W)) * (K ^ 2 * W ^ 2 / 4) ^ d := by
        rw [eb]; ring

namespace Ctx

variable (c : Ctx)

theorem side_decay {P : ℝ} (hP0 : 0 ≤ P)
    (hP : P ≤ 8 * c.K ^ 2 * Real.exp (-(16 * (8 * c.k + 1)))) (j : ℕ) (hj : j < c.n) :
    Real.exp (2 * c.k * (1 / c.r j ^ 2))
        * (((c.d j).factorial : ℝ) * P ^ (c.d j) / (c.θ (j + 1)) ^ (2 * c.d j))
      ≤ Real.exp (-(1 / c.r (j + 1)) ^ 2) := by
  have hr := c.r_pos (j + 1)
  have hrj := c.r_pos j
  have hr2 := c.r_le (i := j + 1) (by omega)
  have hc1 := c.hc1
  have hv : 4 ≤ 1 / c.r (j + 1) := by
    rw [le_div_iff₀ hr]; linarith
  have e1 : 2 * c.k * (1 / c.r j ^ 2) = 8 * c.k * (1 / c.r (j + 1)) ^ 2 := by
    rw [c.r_succ]
    have := hrj.ne'
    field_simp
    ring
  have e2 : c.θ (j + 1) = c.K * (1 / c.r (j + 1)) := by unfold θ; ring
  have hdd : c.d j = ⌊(1 / c.r (j + 1)) ^ 2 / 8⌋₊ := by
    unfold d
    congr 1
    have := hr.ne'
    field_simp
  rw [e1, e2]
  exact side_num c.hk c.K_pos hP0 hP hv (c.d j) hdd

theorem count_sum :
    ∑ j ∈ Finset.range c.n, ((c.n - j : ℕ) : ℝ) * Real.exp (-(1 / c.r (j + 1)) ^ 2)
      ≤ 2 * c.c₀ := by
  calc ∑ j ∈ Finset.range c.n, ((c.n - j : ℕ) : ℝ) * Real.exp (-(1 / c.r (j + 1)) ^ 2)
      ≤ ∑ j ∈ Finset.range c.n, c.r (j + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hr := c.r_pos (j + 1)
        obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1 / c.r (j + 1) := ⟨_, rfl⟩
        rw [← hv]
        have hv0 : 0 < v := by rw [hv]; positivity
        have h1 : ((c.n - j : ℕ) : ℝ) ≤ v := by
          have ha : ((c.n - j : ℕ) : ℝ) ≤ 2 ^ (c.n - j) := by
            exact_mod_cast (Nat.lt_two_pow_self).le
          have hb : (2 : ℝ) ^ (c.n - j) * 2 ^ j = 2 ^ c.n := by
            rw [← pow_add]; congr 1; omega
          have hv' : v = c.W / 2 ^ (j + 1) := by
            rw [hv]; unfold r
            have := c.W_pos.ne'
            field_simp
          rw [hv', le_div_iff₀ (by positivity)]
          have h5 := c.hn1
          have h6 := c.hc1
          have hW := c.W_pos
          have h2j : (0 : ℝ) < 2 ^ (j + 1) := by positivity
          calc ((c.n - j : ℕ) : ℝ) * 2 ^ (j + 1) ≤ 2 ^ (c.n - j) * 2 ^ (j + 1) :=
                mul_le_mul_of_nonneg_right ha h2j.le
            _ = 2 * 2 ^ c.n := by rw [pow_succ, ← hb]; ring
            _ ≤ 2 * (c.c₀ * c.W) := by linarith
            _ ≤ c.W := by nlinarith
        have h2 : v * Real.exp (-v ^ 2) ≤ 1 / v := by
          have he : v ^ 2 ≤ Real.exp (v ^ 2) := by linarith [Real.add_one_le_exp (v ^ 2)]
          have hpos : 0 < Real.exp (v ^ 2) := Real.exp_pos _
          rw [Real.exp_neg, le_div_iff₀ hv0]
          have e : v * (Real.exp (v ^ 2))⁻¹ * v = v ^ 2 / Real.exp (v ^ 2) := by
            rw [div_eq_mul_inv]; ring
          rw [e, div_le_one hpos]
          exact he
        have h3 : 1 / v = c.r (j + 1) := by
          rw [hv]
          have := hr.ne'
          field_simp
        calc ((c.n - j : ℕ) : ℝ) * Real.exp (-v ^ 2) ≤ v * Real.exp (-v ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ ≤ 1 / v := h2
          _ = c.r (j + 1) := h3
    _ ≤ ∑ i ∈ Finset.range (c.n + 1), c.r i := by
        rw [Finset.sum_range_succ' (fun i => c.r i) c.n]
        linarith [c.r_pos 0]
    _ ≤ 2 * c.c₀ := c.sum_r le_rfl

theorem x0_pow_le : c.x 0 ^ (2 * c.d₀) ≤ c.T := by
  rw [c.hTL]
  unfold x
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hW := c.hW
  have hW0 := c.W_pos
  have hd1 : (c.d₀ : ℝ) ≤ c.W := Nat.floor_le hW0.le
  have e : c.r 0 ^ 2 = 1 / c.W ^ 2 := by unfold r; rw [pow_zero, div_pow, one_pow]
  rw [e]
  have hW2 : 0 < c.W ^ 2 := pow_pos hW0 2
  have h1 : ((2 * c.d₀ : ℕ) : ℝ) ≤ c.W ^ 2 := by push_cast; nlinarith
  have hL := c.L_pos
  calc ((2 * c.d₀ : ℕ) : ℝ) * (c.L * (1 / c.W ^ 2))
      = c.L * (((2 * c.d₀ : ℕ) : ℝ) / c.W ^ 2) := by ring
    _ ≤ c.L * 1 := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        rw [div_le_one hW2]; exact h1
    _ = c.L := mul_one _

theorem x_pow_d (j : ℕ) : c.x (j + 1) ^ (2 * c.d j) ≤ Real.exp (c.L / 4) := by
  unfold x
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hr := c.r_pos (j + 1)
  have hr2 : 0 < 8 * c.r (j + 1) ^ 2 := by positivity
  have hd1 : (c.d j : ℝ) ≤ 1 / (8 * c.r (j + 1) ^ 2) := Nat.floor_le (by positivity)
  have hL := c.L_pos
  have h2 : (c.d j : ℝ) * (8 * c.r (j + 1) ^ 2) ≤ 1 := by
    rwa [le_div_iff₀ hr2] at hd1
  push_cast
  nlinarith

theorem bad1 : Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ((c.n : ℝ) + 1) * (1 / c.x 0) ≤ 1 := by
  rw [c.inv_x0]
  have hW0 := c.W_pos
  have hW2 : 0 < c.W ^ 2 := pow_pos hW0 2
  have h1 : (4 * c.k ^ 2 + 2) * c.W ≤ c.L / c.W ^ 2 := by
    rw [le_div_iff₀ hW2]
    calc (4 * c.k ^ 2 + 2) * c.W * c.W ^ 2 = (4 * c.k ^ 2 + 2) * c.W ^ 3 := by ring
      _ ≤ c.L := c.hE6
  have h2 := c.n_add_one_le_exp
  calc Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ((c.n : ℝ) + 1) * Real.exp (-(c.L / c.W ^ 2))
      ≤ Real.exp ((4 * c.k ^ 2 + 1) * c.W) * Real.exp c.W * Real.exp (-(c.L / c.W ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp ((4 * c.k ^ 2 + 1) * c.W + c.W + -(c.L / c.W ^ 2)) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

theorem bad2 : Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ((c.n : ℝ) + 1)
    * Real.exp (-((4 * c.k ^ 2 + 2) * c.W)) ≤ 1 := by
  have h2 := c.n_add_one_le_exp
  calc Real.exp ((4 * c.k ^ 2 + 1) * c.W) * ((c.n : ℝ) + 1)
        * Real.exp (-((4 * c.k ^ 2 + 2) * c.W))
      ≤ Real.exp ((4 * c.k ^ 2 + 1) * c.W) * Real.exp c.W
          * Real.exp (-((4 * c.k ^ 2 + 2) * c.W)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp ((4 * c.k ^ 2 + 1) * c.W + c.W + -((4 * c.k ^ 2 + 2) * c.W)) := by
        rw [Real.exp_add, Real.exp_add]
    _ = Real.exp 0 := by congr 1; ring
    _ = 1 := Real.exp_zero

end Ctx

end ZetaMoments.HDa
