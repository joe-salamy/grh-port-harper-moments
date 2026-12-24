/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# HMc: the local factor inequality (pure real analysis)

With `g_i = u^i/i!`, `h_l = v^l/l!` (coefficients of `exp (u x)`, `exp (v x²)`), the sum of squares of the
coefficients of the (truncated) product is at most `exp (u² + C (u² v + v²))`.
-/

namespace ZetaMoments.HMc

open Finset

/-- `u^i / i!`. -/
noncomputable def gco (u : ℝ) (i : ℕ) : ℝ := u ^ i / (i.factorial : ℝ)

theorem gco_nonneg {u : ℝ} (hu : 0 ≤ u) (i : ℕ) : 0 ≤ gco u i := by
  unfold gco; positivity

@[simp] theorem gco_zero (u : ℝ) : gco u 0 = 1 := by simp [gco]

theorem gco_one (u : ℝ) : gco u 1 = u := by simp [gco]

theorem gco_add_le {u : ℝ} (hu : 0 ≤ u) (i s : ℕ) : gco u (i + s) ≤ gco u i * gco u s := by
  unfold gco
  rw [pow_add, div_mul_div_comm]
  have h : (i.factorial : ℝ) * (s.factorial : ℝ) ≤ ((i + s).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add i s)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h

theorem gco_succ_le {u : ℝ} (hu : 0 ≤ u) (i : ℕ) : gco u (i + 1) ≤ u * gco u i := by
  have := gco_add_le hu i 1
  rw [gco_one] at this
  linarith [mul_comm (gco u i) u]

theorem gco_le_exp {u : ℝ} (hu : 0 ≤ u) (i : ℕ) : gco u i ≤ Real.exp u :=
  Real.pow_div_factorial_le_exp u hu i

theorem sum_gco_le_exp {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : ∑ i ∈ range n, gco u i ≤ Real.exp u :=
  Real.sum_le_exp_of_nonneg hu n

theorem sum_gco_sq_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    ∑ i ∈ range n, gco u i ^ 2 ≤ Real.exp (u ^ 2) := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_gco_le_exp (sq_nonneg u) n)
  unfold gco
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm i 2]
  have h1 : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  exact div_le_div_of_nonneg_left (pow_nonneg hu _) (by positivity) (by nlinarith)

theorem gamma_le {u : ℝ} (hu : 0 ≤ u) (J l l' : ℕ) (hl : l ≤ l') :
    ∑ i ∈ range (J + 1), ∑ i' ∈ range (J + 1),
        (if i + 2 * l = i' + 2 * l' then gco u i * gco u i' else 0)
      ≤ (∑ i ∈ range (J + 1), gco u i ^ 2) * gco u (2 * (l' - l)) := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i' _ => ?_
  calc ∑ i ∈ range (J + 1), (if i + 2 * l = i' + 2 * l' then gco u i * gco u i' else 0)
      = ∑ i ∈ range (J + 1), (if i = i' + 2 * (l' - l) then gco u i * gco u i' else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i + 2 * l = i' + 2 * l'
        · have h' : i = i' + 2 * (l' - l) := by omega
          rw [if_pos h, if_pos h']
        · have h' : ¬ i = i' + 2 * (l' - l) := by omega
          rw [if_neg h, if_neg h']
    _ ≤ gco u (i' + 2 * (l' - l)) * gco u i' := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (gco_nonneg hu _) (gco_nonneg hu _)
    _ ≤ gco u i' * gco u (2 * (l' - l)) * gco u i' :=
        mul_le_mul_of_nonneg_right (gco_add_le hu i' (2 * (l' - l))) (gco_nonneg hu i')
    _ = gco u i' ^ 2 * gco u (2 * (l' - l)) := by ring

theorem gamma_le' {u : ℝ} (hu : 0 ≤ u) (J l l' : ℕ) :
    ∑ i ∈ range (J + 1), ∑ i' ∈ range (J + 1),
        (if i + 2 * l = i' + 2 * l' then gco u i * gco u i' else 0)
      ≤ (∑ i ∈ range (J + 1), gco u i ^ 2) * gco u (2 * ((l' - l) + (l - l'))) := by
  rcases le_total l l' with h | h
  · have hd : (l' - l) + (l - l') = l' - l := by omega
    rw [hd]
    exact gamma_le hu J l l' h
  · have hd : (l' - l) + (l - l') = l - l' := by omega
    rw [hd]
    have := gamma_le hu J l' l h
    rw [Finset.sum_comm] at this
    refine le_of_eq_of_le ?_ this
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    by_cases hh : i + 2 * l = i' + 2 * l'
    · rw [if_pos hh, if_pos hh.symm, mul_comm]
    · rw [if_neg hh, if_neg (Ne.symm hh)]

theorem hh_sum_le {k u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huk : u ≤ k) (hvk : v ≤ k) (J : ℕ) :
    ∑ l ∈ range (J + 1), ∑ l' ∈ range (J + 1),
        gco v l * gco v l' * gco u (2 * ((l' - l) + (l - l')))
      ≤ 1 + (2 * Real.exp (2 * k) * (u ^ 2 * v) + Real.exp (3 * k) * v ^ 2) := by
  have hk : 0 ≤ k := hu.trans huk
  set F : ℕ → ℕ → ℝ := fun l l' => gco v l * gco v l' * gco u (2 * ((l' - l) + (l - l'))) with hF
  have h1 : ∀ l, ∑ l' ∈ range (J + 1), F l l' = ∑ l' ∈ range J, F l (l' + 1) + F l 0 :=
    fun l => Finset.sum_range_succ' _ _
  have hsplit : ∑ l ∈ range (J + 1), ∑ l' ∈ range (J + 1), F l l'
      = ∑ l ∈ range J, ∑ l' ∈ range J, F (l + 1) (l' + 1) + ∑ l ∈ range J, F (l + 1) 0
        + ∑ l' ∈ range J, F 0 (l' + 1) + F 0 0 := by
    rw [Finset.sum_range_succ' (fun l => ∑ l' ∈ range (J + 1), F l l') J, h1 0,
      Finset.sum_congr rfl fun l _ => h1 (l + 1), Finset.sum_add_distrib]
    ring
  have hE0 : 0 ≤ ∑ l ∈ range J, gco v l := Finset.sum_nonneg fun l _ => gco_nonneg hv l
  have hE : ∑ l ∈ range J, gco v l ≤ Real.exp k :=
    (sum_gco_le_exp hv J).trans (Real.exp_le_exp.mpr hvk)
  have hek : 0 < Real.exp k := Real.exp_pos k
  have hbeta : ∀ n, gco u n ≤ Real.exp k := fun n =>
    (gco_le_exp hu n).trans (Real.exp_le_exp.mpr huk)
  have hu2 : gco u 2 ≤ u ^ 2 := by
    have : gco u 2 = u ^ 2 / 2 := by simp [gco, Nat.factorial]
    rw [this]
    have := sq_nonneg u
    linarith
  -- side terms
  have hside : ∀ l, gco v (l + 1) * gco u (2 * (l + 1))
      ≤ u ^ 2 * v * Real.exp k * gco v l := by
    intro l
    have a1 := gco_succ_le hv l
    have a2 : gco u (2 * (l + 1)) ≤ u ^ 2 * Real.exp k := by
      have h2 : 2 * (l + 1) = 2 + 2 * l := by ring
      rw [h2]
      exact (gco_add_le hu 2 (2 * l)).trans
        (mul_le_mul hu2 (hbeta _) (gco_nonneg hu _) (sq_nonneg u))
    calc gco v (l + 1) * gco u (2 * (l + 1))
        ≤ (v * gco v l) * (u ^ 2 * Real.exp k) :=
          mul_le_mul a1 a2 (gco_nonneg hu _) (mul_nonneg hv (gco_nonneg hv l))
      _ = u ^ 2 * v * Real.exp k * gco v l := by ring
  have hsidesum : ∑ l ∈ range J, gco v (l + 1) * gco u (2 * (l + 1))
      ≤ Real.exp (2 * k) * (u ^ 2 * v) := by
    calc ∑ l ∈ range J, gco v (l + 1) * gco u (2 * (l + 1))
        ≤ ∑ l ∈ range J, u ^ 2 * v * Real.exp k * gco v l :=
          Finset.sum_le_sum fun l _ => hside l
      _ = u ^ 2 * v * Real.exp k * ∑ l ∈ range J, gco v l := by rw [Finset.mul_sum]
      _ ≤ u ^ 2 * v * Real.exp k * Real.exp k :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = Real.exp (2 * k) * (u ^ 2 * v) := by
          rw [two_mul, Real.exp_add]; ring
  have hs1 : ∑ l ∈ range J, F (l + 1) 0 = ∑ l ∈ range J, gco v (l + 1) * gco u (2 * (l + 1)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hF]
  have hs2 : ∑ l' ∈ range J, F 0 (l' + 1)
      = ∑ l ∈ range J, gco v (l + 1) * gco u (2 * (l + 1)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [hF]
  have h00 : F 0 0 = 1 := by simp [hF]
  have hcore : ∑ l ∈ range J, ∑ l' ∈ range J, F (l + 1) (l' + 1) ≤ Real.exp (3 * k) * v ^ 2 := by
    have hterm : ∀ l l', F (l + 1) (l' + 1) ≤ Real.exp k * ((v * gco v l) * (v * gco v l')) := by
      intro l l'
      have a1 := gco_succ_le hv l
      have a2 := gco_succ_le hv l'
      have a3 : gco v (l + 1) * gco v (l' + 1) ≤ (v * gco v l) * (v * gco v l') :=
        mul_le_mul a1 a2 (gco_nonneg hv _) (mul_nonneg hv (gco_nonneg hv l))
      calc F (l + 1) (l' + 1)
          ≤ (v * gco v l) * (v * gco v l') * Real.exp k :=
            mul_le_mul a3 (hbeta _) (gco_nonneg hu _)
              (mul_nonneg (mul_nonneg hv (gco_nonneg hv l)) (mul_nonneg hv (gco_nonneg hv l')))
        _ = Real.exp k * ((v * gco v l) * (v * gco v l')) := by ring
    have hvE : v * ∑ l ∈ range J, gco v l ≤ v * Real.exp k := mul_le_mul_of_nonneg_left hE hv
    have hvE0 : 0 ≤ v * ∑ l ∈ range J, gco v l := mul_nonneg hv hE0
    calc ∑ l ∈ range J, ∑ l' ∈ range J, F (l + 1) (l' + 1)
        ≤ ∑ l ∈ range J, ∑ l' ∈ range J, Real.exp k * ((v * gco v l) * (v * gco v l')) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ => hterm l l'
      _ = Real.exp k * ((v * ∑ l ∈ range J, gco v l) * (v * ∑ l ∈ range J, gco v l)) := by
          rw [Finset.mul_sum _ _ v, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
      _ ≤ Real.exp k * ((v * Real.exp k) * (v * Real.exp k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hvE hvE hvE0 (by positivity)) hek.le
      _ = Real.exp (3 * k) * v ^ 2 := by
          have : (3 : ℝ) * k = k + k + k := by ring
          rw [this, Real.exp_add, Real.exp_add]; ring
  change ∑ l ∈ range (J + 1), ∑ l' ∈ range (J + 1), F l l' ≤ _
  rw [hsplit, hs1, hs2, h00]
  linarith

/-- The local inequality. -/
theorem local_sum_le {k u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huk : u ≤ k) (hvk : v ≤ k) (J : ℕ) :
    ∑ l ∈ range (J + 1), ∑ i ∈ range (J + 1), ∑ l' ∈ range (J + 1), ∑ i' ∈ range (J + 1),
      (if i + 2 * l = i' + 2 * l' then (gco v l * gco u i) * (gco v l' * gco u i') else 0)
    ≤ Real.exp (u ^ 2 + (2 * Real.exp (2 * k) * (u ^ 2 * v) + Real.exp (3 * k) * v ^ 2)) := by
  set I := ∑ i ∈ range (J + 1), gco u i ^ 2 with hI
  have hIle : I ≤ Real.exp (u ^ 2) := sum_gco_sq_le hu _
  calc ∑ l ∈ range (J + 1), ∑ i ∈ range (J + 1), ∑ l' ∈ range (J + 1), ∑ i' ∈ range (J + 1),
        (if i + 2 * l = i' + 2 * l' then (gco v l * gco u i) * (gco v l' * gco u i') else 0)
      = ∑ l ∈ range (J + 1), ∑ l' ∈ range (J + 1), ∑ i ∈ range (J + 1), ∑ i' ∈ range (J + 1),
        (if i + 2 * l = i' + 2 * l' then (gco v l * gco u i) * (gco v l' * gco u i') else 0) :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ l ∈ range (J + 1), ∑ l' ∈ range (J + 1), gco v l * gco v l' *
          ∑ i ∈ range (J + 1), ∑ i' ∈ range (J + 1),
            (if i + 2 * l = i' + 2 * l' then gco u i * gco u i' else 0) := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        split_ifs
        · ring
        · ring
    _ ≤ ∑ l ∈ range (J + 1), ∑ l' ∈ range (J + 1), gco v l * gco v l' *
          (I * gco u (2 * ((l' - l) + (l - l')))) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun l' _ =>
          mul_le_mul_of_nonneg_left (gamma_le' hu J l l')
            (mul_nonneg (gco_nonneg hv l) (gco_nonneg hv l'))
    _ = I * ∑ l ∈ range (J + 1), ∑ l' ∈ range (J + 1),
          gco v l * gco v l' * gco u (2 * ((l' - l) + (l - l'))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        ring
    _ ≤ Real.exp (u ^ 2)
          * Real.exp (2 * Real.exp (2 * k) * (u ^ 2 * v) + Real.exp (3 * k) * v ^ 2) := by
        refine mul_le_mul hIle ?_ ?_ (Real.exp_pos _).le
        · exact (hh_sum_le hu hv huk hvk J).trans (by
            linarith [Real.add_one_le_exp
              (2 * Real.exp (2 * k) * (u ^ 2 * v) + Real.exp (3 * k) * v ^ 2)])
        · exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun l' _ =>
            mul_nonneg (mul_nonneg (gco_nonneg hv l) (gco_nonneg hv l')) (gco_nonneg hu _)
    _ = _ := (Real.exp_add _ _).symm

end ZetaMoments.HMc
