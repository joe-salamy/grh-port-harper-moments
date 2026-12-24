/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.DPa.Main
public import ClaimProof.ZetaMoments.HMc.Eval
public import ClaimProof.ZetaMoments.HMc.Block

@[expose] public section

/-!
# HMc: size bounds for the two evaluation homomorphisms on a block; the complex block
-/

namespace ZetaMoments.HMc

open Finset MonoidAlgebra Complex

theorem expT_real_nonneg {x : ℝ} (hx : 0 ≤ x) (J : ℕ) : 0 ≤ expT ℝ J x := by
  rw [expT_self]
  exact Finset.sum_nonneg fun j _ => div_nonneg (pow_nonneg hx j) (Nat.cast_nonneg _)

theorem expT_real_le {k x y : ℝ} (hk : 0 ≤ k) (hy : 1 ≤ y) (hx : 0 ≤ x) (m J : ℕ)
    (hxy : x ≤ 2 * k * y ^ m) : expT ℝ J x ≤ Real.exp (2 * k) * y ^ (m * J) := by
  rw [expT_self]
  have hy0 : 0 ≤ y := by linarith
  have h2k : 0 ≤ 2 * k := by linarith
  calc ∑ j ∈ range (J + 1), x ^ j / (j.factorial : ℝ)
      ≤ ∑ j ∈ range (J + 1), (2 * k) ^ j / (j.factorial : ℝ) * y ^ (m * J) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have h1 : x ^ j ≤ (2 * k) ^ j * y ^ (m * J) := by
          calc x ^ j ≤ (2 * k * y ^ m) ^ j := pow_le_pow_left₀ hx hxy j
            _ = (2 * k) ^ j * y ^ (m * j) := by rw [mul_pow, ← pow_mul]
            _ ≤ (2 * k) ^ j * y ^ (m * J) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.mul_le_mul_left m hj'))
                  (pow_nonneg h2k j)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    _ = (∑ j ∈ range (J + 1), (2 * k) ^ j / (j.factorial : ℝ)) * y ^ (m * J) := by
        rw [Finset.sum_mul]
    _ ≤ Real.exp (2 * k) * y ^ (m * J) :=
        mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg h2k _) (pow_nonneg hy0 _)

theorem eps0_blk (S : Finset ℕ) (u v : ℕ → ℝ) : eps0 (blk S u v) = ∑ p ∈ S, (u p + v p) := by
  rw [blk, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_add, eps0_single, eps0_single]

theorem eps1_blk (S : Finset ℕ) (u v : ℕ → ℝ) :
    eps1 (blk S u v) = ∑ p ∈ S, (u p * p + v p * (p : ℝ) ^ 2) := by
  rw [blk, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_add, eps1_single, eps1_single, Nat.cast_pow]

theorem eps_blk_le {k y : ℝ} (hk : 0 ≤ k) (hy : 1 ≤ y) (S : Finset ℕ) (u v : ℕ → ℝ) (J : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y)
    (hu : ∀ p ∈ S, 0 ≤ u p ∧ u p ≤ k) (hv : ∀ p ∈ S, 0 ≤ v p ∧ v p ≤ k) :
    (0 ≤ eps0 (expT ℝ J (blk S u v))
      ∧ eps0 (expT ℝ J (blk S u v)) ≤ Real.exp (2 * k) * y ^ (1 * J)) ∧
    (0 ≤ eps1 (expT ℝ J (blk S u v))
      ∧ eps1 (expT ℝ J (blk S u v)) ≤ Real.exp (2 * k) * y ^ (3 * J)) := by
  have hy0 : 0 ≤ y := by linarith
  have hcard := DPa.card_le_of_primes_le S y hy0 hS
  have h2k : 0 ≤ 2 * k := by linarith
  rw [map_expT eps0, map_expT eps1, eps0_blk, eps1_blk]
  have h0 : 0 ≤ ∑ p ∈ S, (u p + v p) :=
    Finset.sum_nonneg fun p hp => add_nonneg (hu p hp).1 (hv p hp).1
  have h1 : 0 ≤ ∑ p ∈ S, (u p * p + v p * (p : ℝ) ^ 2) :=
    Finset.sum_nonneg fun p hp => add_nonneg (mul_nonneg (hu p hp).1 (Nat.cast_nonneg p))
      (mul_nonneg (hv p hp).1 (sq_nonneg _))
  have h0' : ∑ p ∈ S, (u p + v p) ≤ 2 * k * y ^ 1 := by
    calc ∑ p ∈ S, (u p + v p) ≤ ∑ _p ∈ S, (2 * k) :=
          Finset.sum_le_sum fun p hp => by linarith [(hu p hp).2, (hv p hp).2]
      _ = S.card * (2 * k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ y * (2 * k) := mul_le_mul_of_nonneg_right hcard h2k
      _ = 2 * k * y ^ 1 := by ring
  have hyy : y ≤ y ^ 2 := by nlinarith
  have h1' : ∑ p ∈ S, (u p * p + v p * (p : ℝ) ^ 2) ≤ 2 * k * y ^ 3 := by
    calc ∑ p ∈ S, (u p * p + v p * (p : ℝ) ^ 2) ≤ ∑ _p ∈ S, (2 * k * y ^ 2) :=
          Finset.sum_le_sum fun p hp => by
            have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
            have hpy := (hS p hp).2
            have a1 : u p * p ≤ k * y := mul_le_mul (hu p hp).2 hpy hp0 hk
            have a2 : v p * (p : ℝ) ^ 2 ≤ k * y ^ 2 :=
              mul_le_mul (hv p hp).2 (pow_le_pow_left₀ hp0 hpy 2) (sq_nonneg _) hk
            have a3 : k * y ≤ k * y ^ 2 := mul_le_mul_of_nonneg_left hyy hk
            linarith
      _ = S.card * (2 * k * y ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ y * (2 * k * y ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg h2k (sq_nonneg y))
      _ = 2 * k * y ^ 3 := by ring
  exact ⟨⟨expT_real_nonneg h0 J, expT_real_le hk hy h0 1 J h0'⟩,
    ⟨expT_real_nonneg h1 J, expT_real_le hk hy h1 3 J h1'⟩⟩

/-- The complex block. -/
noncomputable def blkc (S : Finset ℕ) (u v : ℕ → ℝ) : MonoidAlgebra ℂ ℕ :=
  ∑ p ∈ S, (MonoidAlgebra.single p ((u p : ℝ) : ℂ) + MonoidAlgebra.single (p ^ 2) ((v p : ℝ) : ℂ))

theorem maj_blk (S : Finset ℕ) (u v : ℕ → ℝ) (hu : ∀ p ∈ S, 0 ≤ u p) (hv : ∀ p ∈ S, 0 ≤ v p) :
    Maj (blkc S u v) (blk S u v) := by
  unfold blkc blk
  exact Maj.sum _ fun p hp =>
    (Maj.single p (by rw [Complex.norm_real, Real.norm_of_nonneg (hu p hp)])).add
      (Maj.single (p ^ 2) (by rw [Complex.norm_real, Real.norm_of_nonneg (hv p hp)]))

theorem ev_blkc (t : ℝ) (S : Finset ℕ) (k : ℝ) (a b : ℕ → ℝ) :
    ev t (blkc S (fun p => k * a p) (fun p => k * b p)) = (k : ℂ) * blockPoly S a b t := by
  rw [blkc, blockPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_add, ev_single, ev_single, chi_sq]
  push_cast
  ring

theorem expTrunc_eq (J : ℕ) (z : ℂ) : expTrunc J z = expT ℂ J z := (expT_self J z).symm

end ZetaMoments.HMc
