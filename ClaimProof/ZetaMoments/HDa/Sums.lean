/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic

@[expose] public section

namespace ZetaMoments.HDa

open Complex

theorem sum_Ioc_inv_sq (m : ℕ) (hm : 1 ≤ m) (M : ℕ) (hM : m ≤ M) :
    ∑ n ∈ Finset.Ioc m M, 1 / (n:ℝ) ^ 2 ≤ 1 / (m:ℝ) - 1 / (M:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [Finset.sum_Ioc_succ_top hM]
    have hM0 : (0:ℝ) < M := by exact_mod_cast (lt_of_lt_of_le hm hM)
    have h1 : 1 / (((M + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (M:ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Sum of 1/n² over a finite set of integers > m ≥ 1 is at most 1/m. -/
theorem sum_inv_sq_le (S : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) (h : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, 1 / (n:ℝ) ^ 2 ≤ 1 / (m:ℝ) := by
  have hsub : S ⊆ Finset.Ioc m (S.sup id + m) := by
    intro n hn
    rw [Finset.mem_Ioc]
    exact ⟨h n hn, le_trans (Finset.le_sup (f := id) hn) (Nat.le_add_right _ _)⟩
  have h0 : (0:ℝ) ≤ 1 / ((S.sup id + m : ℕ) : ℝ) := by positivity
  calc ∑ n ∈ S, 1 / (n:ℝ) ^ 2 ≤ ∑ n ∈ Finset.Ioc m (S.sup id + m), 1 / (n:ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (m:ℝ) - 1 / ((S.sup id + m : ℕ) : ℝ) := sum_Ioc_inv_sq m hm _ (Nat.le_add_left _ _)
    _ ≤ 1 / (m:ℝ) := by linarith

theorem prod_one_add_sq_le {ι : Type*} (s : Finset ι) (ε : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ ε i) :
    ∏ i ∈ s, (1 + ε i) ^ 2 ≤ Real.exp (2 * ∑ i ∈ s, ε i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i hi => by positivity)
  intro i hi
  have h0 := h i hi
  have h1 : 1 + ε i ≤ Real.exp (ε i) := by have := Real.add_one_le_exp (ε i); linarith
  calc (1 + ε i) ^ 2 ≤ (Real.exp (ε i)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    _ = Real.exp (2 * ε i) := by rw [← Real.exp_nat_mul]; norm_num

theorem geom_two (n : ℕ) : ∑ i ∈ Finset.range n, (2:ℝ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- f ≤ λ f² + 1/λ. -/
theorem le_sq_add_inv {f lam : ℝ} (hlam : 0 < lam) : f ≤ lam * f ^ 2 + 1 / lam := by
  have h : 0 ≤ (lam * f - 1) ^ 2 := sq_nonneg _
  have h2 : 0 < 1 / lam := by positivity
  have e : lam * f ^ 2 + 1 / lam - f = ((lam * f - 1) ^ 2 + lam * f) / lam := by
    field_simp; ring
  by_cases hf : 0 ≤ f
  · have : 0 ≤ ((lam * f - 1) ^ 2 + lam * f) / lam := by positivity
    linarith
  · have : 0 ≤ lam * f ^ 2 := by positivity
    linarith

end ZetaMoments.HDa
