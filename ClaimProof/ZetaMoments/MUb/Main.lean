/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.MUb.Mertens1

@[expose] public section

/-!
# Mertens' second theorem, upper bound

`∑_{p ≤ x} 1/p ≤ log log x + C` by partial summation (done as one induction) from
`A N = ∑_{p ≤ N} log p / p ≤ log N + log 4`.
-/

namespace ZetaMoments.MUb

open Finset

/-- `S N = ∑_{p ≤ N} 1/p`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 N, if k.Prime then (1 : ℝ) / k else 0

lemma A_one : A 1 = 0 := by simp [A, a, Nat.not_prime_one]

lemma S_one : S 1 = 0 := by simp [S, Nat.not_prime_one]

lemma A_succ (N : ℕ) : A (N + 1) = A N + a (N + 1) := by
  rw [A, Finset.sum_Icc_succ_top (by omega)]; rfl

lemma S_succ (N : ℕ) (hN : 1 ≤ N) :
    S (N + 1) = S N + a (N + 1) / Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [S, Finset.sum_Icc_succ_top (by omega)]
  have hlog : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))
  have h0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have e : (if (N + 1).Prime then (1 : ℝ) / ((N + 1 : ℕ) : ℝ) else 0)
      = a (N + 1) / Real.log ((N + 1 : ℕ) : ℝ) := by
    unfold a
    split_ifs
    · field_simp
    · simp
  rw [e]; rfl

lemma step (N : ℕ) (hN : 2 ≤ N) :
    A N * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) ≤
      (Real.log (Real.log ((N + 1 : ℕ) : ℝ)) - Real.log (Real.log N))
        + Real.log 4 * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  have hu : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have huv : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by push_cast; linarith)
  have hv : 0 < Real.log ((N + 1 : ℕ) : ℝ) := hu.trans_le huv
  have hA : A N ≤ Real.log N + Real.log 4 := A_le N (by omega)
  generalize Real.log ((N + 1 : ℕ) : ℝ) = v at *
  generalize Real.log (N : ℝ) = u at *
  have hd : 0 ≤ 1 / u - 1 / v := sub_nonneg.2 (one_div_le_one_div_of_le hu huv)
  have h1 : u * (1 / u - 1 / v) ≤ Real.log v - Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h
    have e : u * (1 / u - 1 / v) = 1 - (v / u)⁻¹ := by field_simp
    rw [e]; exact h
  calc A N * (1 / u - 1 / v) ≤ (u + Real.log 4) * (1 / u - 1 / v) :=
        mul_le_mul_of_nonneg_right hA hd
    _ = u * (1 / u - 1 / v) + Real.log 4 * (1 / u - 1 / v) := by ring
    _ ≤ _ := by linarith

lemma main (N : ℕ) (hN : 2 ≤ N) :
    S N - A N / Real.log N ≤ Real.log (Real.log N) - Real.log (Real.log 2)
      + Real.log 4 * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hS : S 2 = S 1 + a 2 / Real.log ((2 : ℕ) : ℝ) := S_succ 1 le_rfl
    have hA : A 2 = A 1 + a 2 := A_succ 1
    rw [hS, hA, S_one, A_one]
    simp
  | succ N hN ih =>
    have key : S (N + 1) - A (N + 1) / Real.log ((N + 1 : ℕ) : ℝ)
        = (S N - A N / Real.log N)
          + A N * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
      rw [S_succ N (by omega), A_succ]; ring
    have hs := step N hN
    rw [key]; linarith

/-- Mertens' second theorem, upper bound. -/
theorem mertensUpper : ZetaMoments.MertensUpper := by
  refine ⟨1 - Real.log (Real.log 2) + Real.log 4 / Real.log 2, fun x hx => ?_⟩
  have hN : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hsum : ∑ p ∈ primesUpTo x, (1 : ℝ) / p = S ⌊x⌋₊ := by
    rw [primesUpTo, Finset.sum_filter]; rfl
  rw [hsum]
  generalize ⌊x⌋₊ = N at *
  have hm := main N hN
  have hA := A_le N (by omega)
  have hu : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hL : Real.log (Real.log N) ≤ Real.log (Real.log x) :=
    Real.log_le_log hu (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx)
  have h1 : A N / Real.log N ≤ 1 + Real.log 4 / Real.log N :=
    calc A N / Real.log N ≤ (Real.log N + Real.log 4) / Real.log N :=
          div_le_div_of_nonneg_right hA hu.le
      _ = 1 + Real.log 4 / Real.log N := by field_simp
  have e : Real.log 4 * (1 / Real.log 2 - 1 / Real.log N)
      = Real.log 4 / Real.log 2 - Real.log 4 / Real.log N := by ring
  linarith

end ZetaMoments.MUb

#print axioms ZetaMoments.MUb.mertensUpper
