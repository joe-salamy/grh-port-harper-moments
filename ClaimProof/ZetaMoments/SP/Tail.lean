/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# SP: the convergent majorant for prime powers `p^k`, `k ≥ 3`
-/

namespace ZetaMoments.SP

/-- The majorant `((m+2)^(j+3))^(-1/2)`. -/
noncomputable def tailF (q : ℕ × ℕ) : ℝ := (((q.1 + 2) ^ (q.2 + 3) : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)

lemma tailF_nonneg (q : ℕ × ℕ) : 0 ≤ tailF q := by unfold tailF; positivity

lemma tailF_le (q : ℕ × ℕ) :
    tailF q ≤ ((q.1 + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) * ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ q.2 := by
  obtain ⟨m, j⟩ := q
  simp only [tailF]
  have hm : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
  have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [Nat.cast_pow, ← Real.rpow_pow_comm hm, pow_add, mul_comm]
  have h3 : (((m + 2 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)) ^ 3 = ((m + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_mul_natCast hm]; norm_num
  rw [h3]
  have ha : ((m + 2 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hm2 (by norm_num)
  have ha0 : 0 ≤ ((m + 2 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha j) (by positivity)

lemma summable_tailF : Summable tailF := by
  have h1 : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ)) 2).mpr
      (Real.summable_nat_rpow.mpr (by norm_num))
  have hr : (2 : ℝ) ^ (-(1 / 2) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(1 / 2) : ℝ)) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hr
  have h := h1.mul_of_nonneg h2 (fun m => by show (0 : ℝ) ≤ _; positivity)
    (fun j => by show (0 : ℝ) ≤ _; positivity)
  exact Summable.of_nonneg_of_le tailF_nonneg tailF_le h

/-- The sum of `n^(-1/2)` over any finite set of prime powers with exponent `≥ 3` is bounded
by an absolute constant. -/
lemma sum_tail_le (R : Finset ℕ) (hR : ∀ n ∈ R, ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ n = p ^ k) :
    ∑ n ∈ R, (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ ∑' q, tailF q := by
  classical
  choose! p k hp hk hn using hR
  have hinj : Set.InjOn (fun n => (p n - 2, k n - 3)) (R : Set ℕ) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    have hpa := (hp a ha).two_le
    have hpb := (hp b hb).two_le
    have hka := hk a ha
    have hkb := hk b hb
    have e1 : p a = p b := by omega
    have e2 : k a = k b := by omega
    calc a = p a ^ k a := hn a ha
      _ = p b ^ k b := by rw [e1, e2]
      _ = b := (hn b hb).symm
  calc ∑ n ∈ R, (n : ℝ) ^ (-(1 / 2) : ℝ) = ∑ n ∈ R, tailF (p n - 2, k n - 3) := by
        refine Finset.sum_congr rfl fun n hn' => ?_
        have hpa := (hp n hn').two_le
        have hka := hk n hn'
        simp only [tailF]
        rw [Nat.sub_add_cancel hpa, Nat.sub_add_cancel hka, ← hn n hn']
    _ = ∑ q ∈ R.image (fun n => (p n - 2, k n - 3)), tailF q := (Finset.sum_image hinj).symm
    _ ≤ ∑' q, tailF q := summable_tailF.sum_le_tsum _ (fun q _ => tailF_nonneg q)

end ZetaMoments.SP
