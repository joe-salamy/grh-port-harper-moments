/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# PrimeRecipInterval: reciprocals of primes in `(y, y^M]` have bounded sum

Dyadic blocks + Chebyshev's `θ(x) ≤ log 4 · x`. Constant: `C(M) = 4 M`.
-/

namespace ZetaMoments.PI

open ZetaMoments Finset

/-- The primes in `(a, b]`. -/
noncomputable def pr (a b : ℝ) : Finset ℕ :=
  (primesUpTo b).filter (fun p : ℕ => a < (p : ℝ))

lemma mem_pr {a b : ℝ} (hb : 0 ≤ b) {p : ℕ} :
    p ∈ pr a b ↔ p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b := by
  unfold pr primesUpTo
  simp only [mem_filter, mem_Icc]
  rw [Nat.le_floor_iff hb]
  constructor
  · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩; exact ⟨h3, h4, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨⟨h1.one_lt.le, h3⟩, h1⟩, h2⟩

/-- One dyadic block: `∑_{v < p ≤ 2v} 1/p ≤ 2 log 4 / log v`. -/
lemma block {v : ℝ} (hv : 2 ≤ v) :
    ∑ p ∈ pr v (2 * v), (1 : ℝ) / p ≤ 2 * Real.log 4 / Real.log v := by
  have hlv : 0 < Real.log v := Real.log_pos (by linarith)
  have hv0 : 0 < v := by linarith
  have h1 : ∀ p ∈ pr v (2 * v), (1 : ℝ) / p ≤ Real.log p / (v * Real.log v) := by
    intro p hp
    rw [mem_pr (by linarith)] at hp
    obtain ⟨_, h2, _⟩ := hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hlog : Real.log v ≤ Real.log p := Real.log_le_log hv0 h2.le
    rw [div_le_div_iff₀ hp0 (by positivity)]
    nlinarith [mul_le_mul h2.le hlog hlv.le hp0.le]
  calc ∑ p ∈ pr v (2 * v), (1 : ℝ) / p
      ≤ ∑ p ∈ pr v (2 * v), Real.log p / (v * Real.log v) := sum_le_sum h1
    _ = (∑ p ∈ pr v (2 * v), Real.log p) / (v * Real.log v) := by rw [sum_div]
    _ ≤ Chebyshev.theta (2 * v) / (v * Real.log v) := by
        have hsum : ∑ p ∈ pr v (2 * v), Real.log p ≤ Chebyshev.theta (2 * v) := by
          unfold Chebyshev.theta
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rw [mem_pr (by linarith)] at hp
            simp only [mem_filter, mem_Ioc]
            exact ⟨⟨hp.1.pos, (Nat.le_floor_iff (by linarith)).2 hp.2.2⟩, hp.1⟩
          · intro p hp _
            simp only [mem_filter] at hp
            exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
        gcongr
    _ ≤ (Real.log 4 * (2 * v)) / (v * Real.log v) := by
        have := Chebyshev.theta_le_log4_mul_x (x := 2 * v) (by linarith)
        gcongr
    _ = 2 * Real.log 4 / Real.log v := by field_simp

/-- `n` dyadic blocks starting at `y`. -/
lemma dyadic {y : ℝ} (hy : 2 ≤ y) (n : ℕ) :
    ∑ p ∈ pr y (2 ^ n * y), (1 : ℝ) / p ≤ n * (2 * Real.log 4 / Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  induction n with
  | zero =>
    have : pr y (2 ^ 0 * y) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      rw [mem_pr (by linarith)] at hp
      simp only [pow_zero, one_mul] at hp
      linarith [hp.2.1, hp.2.2]
    rw [this]; simp
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hv : 2 ≤ 2 ^ n * y := by nlinarith
    have hb := block hv
    have hsplit : pr y (2 ^ (n + 1) * y) ⊆ pr y (2 ^ n * y) ∪ pr (2 ^ n * y) (2 * (2 ^ n * y)) := by
      intro p hp
      rw [mem_pr (by positivity)] at hp
      rw [mem_union, mem_pr (by positivity), mem_pr (by positivity)]
      by_cases h : (p : ℝ) ≤ 2 ^ n * y
      · left; exact ⟨hp.1, hp.2.1, h⟩
      · right
        refine ⟨hp.1, lt_of_not_ge h, ?_⟩
        have := hp.2.2
        rw [pow_succ] at this
        linarith
    have hui := sum_union_inter (s₁ := pr y (2 ^ n * y)) (s₂ := pr (2 ^ n * y) (2 * (2 ^ n * y)))
      (f := fun p : ℕ => (1 : ℝ) / p)
    have hinter : 0 ≤ ∑ p ∈ pr y (2 ^ n * y) ∩ pr (2 ^ n * y) (2 * (2 ^ n * y)), (1 : ℝ) / p :=
      sum_nonneg (fun _ _ => by positivity)
    have h1 : ∑ p ∈ pr y (2 ^ (n + 1) * y), (1 : ℝ) / p
        ≤ ∑ p ∈ pr y (2 ^ n * y) ∪ pr (2 ^ n * y) (2 * (2 ^ n * y)), (1 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => by positivity)
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hlog : Real.log y ≤ Real.log (2 ^ n * y) := Real.log_le_log hy0 (by nlinarith)
    have h2 : 2 * Real.log 4 / Real.log (2 ^ n * y) ≤ 2 * Real.log 4 / Real.log y := by
      gcongr
    push_cast
    linarith

theorem primeRecipInterval : ZetaMoments.PrimeRecipInterval := by
  intro M hM
  refine ⟨4 * M, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2y : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hnn : 0 ≤ (M - 1) * Real.log y / Real.log 2 :=
    div_nonneg (mul_nonneg (by linarith) hly.le) hl2.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈(M - 1) * Real.log y / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hn1 : (M - 1) * Real.log y / Real.log 2 ≤ n := hn ▸ Nat.le_ceil _
  have hn2 : (n : ℝ) < (M - 1) * Real.log y / Real.log 2 + 1 := hn ▸ Nat.ceil_lt_add_one hnn
  rw [div_le_iff₀ hl2] at hn1
  have hn3 : (n : ℝ) * Real.log 2 < (M - 1) * Real.log y + Real.log 2 := by
    have := mul_lt_mul_of_pos_right hn2 hl2
    rwa [add_mul, div_mul_cancel₀ _ hl2.ne', one_mul] at this
  have hle : y ^ M ≤ 2 ^ n * y := by
    have hsplit : y ^ M = y ^ (M - 1) * y := by
      rw [← Real.rpow_add_one hy0.ne']; ring_nf
    have hpow : y ^ (M - 1) ≤ (2 : ℝ) ^ n := by
      rw [Real.rpow_def_of_pos hy0, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      linarith
    rw [hsplit]
    gcongr
  have hsub : (primesUpTo (y ^ M)).filter (fun p : ℕ => y < (p : ℝ)) ⊆ pr y (2 ^ n * y) := by
    intro p hp
    have hp' : p ∈ pr y (y ^ M) := hp
    rw [mem_pr (by positivity)] at hp' ⊢
    exact ⟨hp'.1, hp'.2.1, hp'.2.2.trans hle⟩
  calc ∑ p ∈ (primesUpTo (y ^ M)).filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p
      ≤ ∑ p ∈ pr y (2 ^ n * y), (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ n * (2 * Real.log 4 / Real.log y) := dyadic hy n
    _ ≤ 4 * M := by
        rw [hl4, show (n : ℝ) * (2 * (2 * Real.log 2) / Real.log y)
          = (n * Real.log 2 * 4) / Real.log y by ring, div_le_iff₀ hly]
        nlinarith

end ZetaMoments.PI

#print axioms ZetaMoments.PI.primeRecipInterval
