/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.SP.Tail

@[expose] public section

/-!
# SP: `soundPoly = primePart + squarePart + O(1)` for `Re s ≥ 1/2`
-/

namespace ZetaMoments.SP

open ZetaMoments

/-- The summand of `soundPoly`. -/
noncomputable def term (x : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log n : ℂ)) *
      ((Real.log (x / n) / Real.log x : ℝ) : ℂ)

/-- `n` is the square of a prime. -/
def IsPrimeSq (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ n = p ^ 2

noncomputable instance : DecidablePred IsPrimeSq := Classical.decPred _

lemma natCast_cpow_ne_zero {p : ℕ} (hp : p ≠ 0) (s : ℂ) : (p : ℂ) ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp)]
  exact Complex.exp_ne_zero _

lemma ofReal_log_ne_zero {p : ℕ} (hp : p.Prime) : (Real.log p : ℂ) ≠ 0 := by
  have : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  exact_mod_cast this.ne'

lemma term_prime (x : ℝ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    term x s p = (p : ℂ) ^ (-s) * ((Real.log (x / p) / Real.log x : ℝ) : ℂ) := by
  unfold term
  congr 1
  have hlog := ofReal_log_ne_zero hp
  have hps := natCast_cpow_ne_zero hp.ne_zero s
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, Complex.cpow_neg]
  field_simp

lemma term_prime_sq (x : ℝ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    term x s (p ^ 2) = (1 / 2 : ℂ) * (p : ℂ) ^ (-(2 * s)) *
      ((Real.log (x / (p : ℝ) ^ 2) / Real.log x : ℝ) : ℂ) := by
  unfold term
  have hlog := ofReal_log_ne_zero hp
  have hps := natCast_cpow_ne_zero hp.ne_zero (2 * s)
  have h1 : ((p : ℂ) ^ 2) ^ s = (p : ℂ) ^ (2 * s) := by
    exact_mod_cast (Complex.natCast_cpow_natCast_mul p 2 s).symm
  have h2 : Real.log ((p : ℝ) ^ 2) = 2 * Real.log p := by
    rw [Real.log_pow]; norm_num
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp only [Nat.cast_pow]
  rw [h1, h2, Complex.cpow_neg]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp

lemma sum_prime (x : ℝ) (s : ℂ) :
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, term x s n = primePart x s := by
  unfold primePart primesUpTo
  exact Finset.sum_congr rfl fun p hp => term_prime x s (Finset.mem_filter.mp hp).2

lemma filter_isPrimeSq {x : ℝ} (hx : 0 ≤ x) :
    (Finset.Icc 1 ⌊x⌋₊).filter IsPrimeSq = (primesUpTo (Real.sqrt x)).image (fun p => p ^ 2) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, primesUpTo, IsPrimeSq]
  constructor
  · rintro ⟨⟨-, h2⟩, p, hp, rfl⟩
    refine ⟨p, ⟨⟨hp.one_le, ?_⟩, hp⟩, rfl⟩
    rw [Nat.le_floor_iff (Real.sqrt_nonneg x)]
    have : ((p ^ 2 : ℕ) : ℝ) ≤ x := (Nat.le_floor_iff hx).mp h2
    rw [Real.le_sqrt (by positivity) hx]
    exact_mod_cast this
  · rintro ⟨p, ⟨⟨-, h2⟩, hp⟩, rfl⟩
    refine ⟨⟨Nat.one_le_pow _ _ hp.pos, ?_⟩, p, hp, rfl⟩
    rw [Nat.le_floor_iff hx]
    have : (p : ℝ) ≤ Real.sqrt x := (Nat.le_floor_iff (Real.sqrt_nonneg x)).mp h2
    rw [Real.le_sqrt (by positivity) hx] at this
    exact_mod_cast this

lemma sum_sq (x : ℝ) (s : ℂ) (hx : 0 ≤ x) :
    ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter IsPrimeSq, term x s n = squarePart x s := by
  rw [filter_isPrimeSq hx,
    Finset.sum_image (fun a _ b _ h => Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h)]
  unfold squarePart
  refine Finset.sum_congr rfl fun p hp => term_prime_sq x s ?_
  unfold primesUpTo at hp
  exact (Finset.mem_filter.mp hp).2

lemma norm_term_le {x : ℝ} {s : ℂ} (hx : 2 ≤ x) (hs : 1 / 2 ≤ s.re) {n : ℕ}
    (hn : n ∈ Finset.Icc 1 ⌊x⌋₊) : ‖term x s n‖ ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hw0 : 0 ≤ Real.log (x / n) / Real.log x :=
    div_nonneg (Real.log_nonneg ((one_le_div hn0).mpr hnx)) hlogx.le
  have hw1 : Real.log (x / n) / Real.log x ≤ 1 := by
    rw [div_le_one hlogx]
    exact Real.log_le_log (by positivity) (div_le_self (by linarith) hn1)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hL0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hL1 : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
    ArithmeticFunction.vonMangoldt_le_log
  have hpos : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hpow : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
  have hpos' : 0 < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn0 _
  have hA : ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ s.re * Real.log n)
      ≤ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rcases hlogn.eq_or_lt with h0 | hl
    · rw [← h0, mul_zero, div_zero]; positivity
    · calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ s.re * Real.log n)
          ≤ Real.log n / ((n : ℝ) ^ s.re * Real.log n) := by gcongr
        _ = ((n : ℝ) ^ s.re)⁻¹ := by field_simp
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ hpos hpow
  have hA0 : 0 ≤ ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ s.re * Real.log n) := by positivity
  unfold term
  simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast_cpow_of_pos h1,
    Real.norm_of_nonneg hL0, Real.norm_of_nonneg hlogn, Real.norm_of_nonneg hw0]
  rw [Real.rpow_neg hn0.le]
  calc ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ s.re * Real.log n)
        * (Real.log (x / n) / Real.log x)
      ≤ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * 1 := mul_le_mul hA hw1 hw0 (by positivity)
    _ = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ := mul_one _

lemma rest_form {n : ℕ} (hpp : IsPrimePow n) (h1 : ¬ n.Prime) (h2 : ¬ IsPrimeSq n) :
    ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ n = p ^ k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  refine ⟨p, k, hp, ?_, rfl⟩
  by_contra hlt
  have : k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl
  · exact h1 (by simpa using hp)
  · exact h2 ⟨p, hp, rfl⟩

lemma not_isPrimeSq_of_prime {n : ℕ} (hn : n.Prime) : ¬ IsPrimeSq n := by
  rintro ⟨q, hq, rfl⟩
  rw [sq] at hn
  exact Nat.not_prime_mul hq.ne_one hq.ne_one hn

lemma split_eq (x : ℝ) (s : ℂ) (hx : 0 ≤ x) :
    soundPoly x s - primePart x s - squarePart x s =
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ IsPrimeSq n), term x s n := by
  rw [← sum_prime, ← sum_sq x s hx]
  have h : soundPoly x s = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, term x s n := rfl
  rw [h]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hp : n.Prime
  · simp [hp, not_isPrimeSq_of_prime hp]
  · by_cases hq : IsPrimeSq n <;> simp [hp, hq]

theorem soundPolySplit : ZetaMoments.SoundPolySplit := by
  refine ⟨∑' q, tailF q, fun x s hx hs => ?_⟩
  rw [split_eq x s (by linarith)]
  calc ‖∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ IsPrimeSq n), term x s n‖
      ≤ ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ IsPrimeSq n), ‖term x s n‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ IsPrimeSq n)).filter IsPrimePow,
          ‖term x s n‖ := by
        rw [Finset.sum_filter IsPrimePow]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs with h
        · rfl
        · have h0 : ArithmeticFunction.vonMangoldt n = 0 :=
            ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h
          simp [term, h0]
    _ ≤ ∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime ∧ ¬ IsPrimeSq n)).filter IsPrimePow,
          (n : ℝ) ^ (-(1 / 2) : ℝ) :=
        Finset.sum_le_sum fun n hn =>
          norm_term_le hx hs (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
    _ ≤ ∑' q, tailF q := by
        refine sum_tail_le _ fun n hn => ?_
        obtain ⟨hn1, hpp⟩ := Finset.mem_filter.mp hn
        obtain ⟨-, hnp, hnsq⟩ := Finset.mem_filter.mp hn1
        exact rest_form hpp hnp hnsq

end ZetaMoments.SP

#print axioms ZetaMoments.SP.soundPolySplit
