/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# Mertens' first theorem, upper half (elementary)

`A N = ∑_{p ≤ N} log p / p ≤ log N + log 4` for `N ≥ 1`, from
`∏_{p ≤ N} p^⌊N/p⌋ ∣ N!`, `N! ≤ N^N` and Chebyshev's `θ(N) ≤ log 4 · N`.
-/

namespace ZetaMoments.MUb

open Finset

/-- The primes `≤ N`. -/
def P (N : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime

/-- `log n / n` on primes, `0` elsewhere. -/
noncomputable def a (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- `A N = ∑_{p ≤ N} log p / p`. -/
noncomputable def A (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 N, a k

lemma A_eq (N : ℕ) : A N = ∑ p ∈ P N, Real.log p / p := by
  simp only [A, a, P, Finset.sum_filter]

lemma prod_pow_dvd_factorial (N : ℕ) : ∏ p ∈ P N, p ^ (N / p) ∣ N.factorial := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    simp only [P, coe_filter, mem_Icc, Set.mem_setOf_eq] at hp hq
    show IsRelPrime (p ^ (N / p)) (q ^ (N / q))
    rw [← Nat.coprime_iff_isRelPrime]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp.2 hq.2).2 hpq)
  · intro p hp
    simp only [P, mem_filter, mem_Icc] at hp
    rw [hp.2.pow_dvd_factorial_iff (Nat.lt_succ_self _)]
    have h1 : 1 ≤ Nat.log p N := Nat.log_pos hp.2.one_lt hp.1.2
    calc N / p = N / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Ico 1 (Nat.log p N).succ, N / p ^ i :=
        Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
          (by simp only [mem_Ico]; omega)

lemma sum_floor_log_le (N : ℕ) :
    ∑ p ∈ P N, ((N / p : ℕ) : ℝ) * Real.log p ≤ N * Real.log N := by
  have hle : ∏ p ∈ P N, p ^ (N / p) ≤ N.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos N) (prod_pow_dvd_factorial N)
  have hle2 : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
  have hpos : ∀ p ∈ P N, 0 < p := fun p hp => (Finset.mem_filter.1 hp).2.pos
  have h1 : ((∏ p ∈ P N, p ^ (N / p) : ℕ) : ℝ) ≤ ((N ^ N : ℕ) : ℝ) := by
    exact_mod_cast hle.trans hle2
  have h0 : (0 : ℝ) < ((∏ p ∈ P N, p ^ (N / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => pow_pos (hpos p hp) _)
  have h2 := Real.log_le_log h0 h1
  push_cast at h2
  rw [Real.log_prod] at h2
  · simpa only [Real.log_pow] using h2
  · intro p hp
    have : (0 : ℝ) < p := by exact_mod_cast hpos p hp
    positivity

lemma sum_log_le (N : ℕ) : ∑ p ∈ P N, Real.log p ≤ Real.log 4 * N := by
  have h := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (Nat.cast_nonneg N)
  rw [Chebyshev.theta, Nat.floor_natCast] at h
  have e : P N = (Finset.Ioc 0 N).filter Nat.Prime := by
    ext k; simp only [P, mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  rw [e]; exact h

/-- Mertens' first theorem, upper half. -/
lemma A_le (N : ℕ) (hN : 1 ≤ N) : A N ≤ Real.log N + Real.log 4 := by
  have h1 := sum_floor_log_le N
  have hθ := sum_log_le N
  have h3 : ∀ p ∈ P N, ((N : ℝ) / p - 1) * Real.log p ≤ ((N / p : ℕ) : ℝ) * Real.log p := by
    intro p hp
    have hp' := (Finset.mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have h : (N : ℝ) < p * (((N / p : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ N hp'.pos
    have h' : (N : ℝ) / p < ((N / p : ℕ) : ℝ) + 1 := by rw [div_lt_iff₀ hp0]; linarith
    exact mul_le_mul_of_nonneg_right (by linarith) hlog
  have h4 : ∑ p ∈ P N, ((N : ℝ) / p - 1) * Real.log p = N * A N - ∑ p ∈ P N, Real.log p := by
    rw [A_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h5 := Finset.sum_le_sum h3
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h6 : N * A N ≤ N * (Real.log N + Real.log 4) := by rw [mul_add]; linarith
  exact le_of_mul_le_mul_left h6 hN0

end ZetaMoments.MUb
