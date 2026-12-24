/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.HMc.N2
public import ClaimProof.ZetaMoments.HMc.Local
public import ClaimProof.ZetaMoments.DPa.Count

@[expose] public section

/-!
# HMc: sum of squares of the coefficients of a block and of a power of a prime polynomial
-/

namespace ZetaMoments.HMc

open Finset MonoidAlgebra

theorem nonneg_single (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    Nonneg (MonoidAlgebra.single n c : MonoidAlgebra ℝ ℕ) :=
  (Maj.single (𝕜 := ℝ) n (by rw [Real.norm_of_nonneg hc])).nonneg

theorem Nonneg.add {G G' : MonoidAlgebra ℝ ℕ} (h : Nonneg G) (h' : Nonneg G') : Nonneg (G + G') :=
  ((maj_self h).add (maj_self h')).nonneg

theorem N2_nonneg (G : MonoidAlgebra ℝ ℕ) : 0 ≤ N2 G := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The local factor at `p`. -/
noncomputable def loc (J p : ℕ) (u v : ℝ) : MonoidAlgebra ℝ ℕ :=
  expT ℝ J (MonoidAlgebra.single (p ^ 2) v) * expT ℝ J (MonoidAlgebra.single p u)

theorem expT_single (J n : ℕ) (u : ℝ) :
    expT ℝ J (MonoidAlgebra.single n u : MonoidAlgebra ℝ ℕ)
      = ∑ j ∈ range (J + 1), MonoidAlgebra.single (n ^ j) (gco u j) := by
  rw [expT]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_pow, smul_single, smul_eq_mul, gco, div_eq_inv_mul]

theorem loc_eq (J p : ℕ) (u v : ℝ) :
    loc J p u v = ∑ s ∈ range (J + 1) ×ˢ range (J + 1),
      MonoidAlgebra.single ((p ^ 2) ^ s.1 * p ^ s.2) (gco v s.1 * gco u s.2) := by
  rw [loc, expT_single, expT_single, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [single_mul_single]

theorem N2_loc_le {k u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huk : u ≤ k) (hvk : v ≤ k) (J : ℕ)
    {p : ℕ} (hp : p.Prime) :
    N2 (loc J p u v)
      ≤ Real.exp (u ^ 2 + (2 * Real.exp (2 * k) * (u ^ 2 * v) + Real.exp (3 * k) * v ^ 2)) := by
  rw [loc_eq, N2_sum_single]
  refine le_of_eq_of_le ?_ (local_sum_le hu hv huk hvk J)
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun i' _ => ?_
  have hiff : ((p ^ 2) ^ l * p ^ i = (p ^ 2) ^ l' * p ^ i') ↔ (i + 2 * l = i' + 2 * l') := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    constructor
    · intro h
      have := Nat.pow_right_injective hp.two_le h
      omega
    · intro h
      congr 1
      omega
  show (if (p ^ 2) ^ l * p ^ i = (p ^ 2) ^ l' * p ^ i'
      then gco v l * gco u i * (gco v l' * gco u i') else 0)
    = (if i + 2 * l = i' + 2 * l' then gco v l * gco u i * (gco v l' * gco u i') else 0)
  simp only [hiff]

/-- A block: `∑_{p ∈ S} (u_p δ_p + v_p δ_{p²})`. -/
noncomputable def blk (S : Finset ℕ) (u v : ℕ → ℝ) : MonoidAlgebra ℝ ℕ :=
  ∑ p ∈ S, (MonoidAlgebra.single p (u p) + MonoidAlgebra.single (p ^ 2) (v p))

theorem smooth_single_prime {p : ℕ} (hp : p.Prime) (c : ℝ) :
    Smooth {p} (MonoidAlgebra.single p c) :=
  Smooth.single c hp.ne_zero fun q hq hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)

theorem smooth_single_prime_sq {p : ℕ} (hp : p.Prime) (c : ℝ) :
    Smooth {p} (MonoidAlgebra.single (p ^ 2) c) :=
  Smooth.single c (pow_ne_zero 2 hp.ne_zero) fun q hq hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd))

theorem smooth_loc (J : ℕ) {p : ℕ} (hp : p.Prime) (u v : ℝ) : Smooth {p} (loc J p u v) :=
  ((smooth_single_prime_sq hp v).expT J).mul ((smooth_single_prime hp u).expT J)

theorem smooth_blk {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (u v : ℕ → ℝ) : Smooth S (blk S u v) :=
  Smooth.sum _ fun p hp =>
    ((smooth_single_prime (hS p hp) _).mono (singleton_subset_iff.mpr hp)).add
      ((smooth_single_prime_sq (hS p hp) _).mono (singleton_subset_iff.mpr hp))

theorem N2_block_le {k : ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (u v : ℕ → ℝ)
    (hu : ∀ p ∈ S, 0 ≤ u p ∧ u p ≤ k) (hv : ∀ p ∈ S, 0 ≤ v p ∧ v p ≤ k) (J : ℕ) :
    N2 (expT ℝ J (blk S u v))
      ≤ Real.exp (∑ p ∈ S, (u p ^ 2
          + (2 * Real.exp (2 * k) * (u p ^ 2 * v p) + Real.exp (3 * k) * v p ^ 2))) := by
  have hmaj : Maj (expT ℝ J (blk S u v)) (∏ p ∈ S, loc J p (u p) (v p)) := by
    unfold blk
    refine (expT_sum_maj J S _ ?_).trans (Maj.prod S fun p hp => ?_)
    · intro p hp
      exact (nonneg_single p (hu p hp).1).add (nonneg_single (p ^ 2) (hv p hp).1)
    · rw [add_comm]
      exact expT_add_maj J (nonneg_single (p ^ 2) (hv p hp).1) (nonneg_single p (hu p hp).1)
  refine hmaj.N2_le.trans ?_
  rw [N2_prod S _ (fun p => {p}) (fun p hp => smooth_loc J (hS p hp) _ _)
    (fun p _ q _ hpq => Finset.disjoint_singleton.mpr hpq), Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun p _ => N2_nonneg _) fun p hp =>
    N2_loc_le (hu p hp).1 (hv p hp).1 (hu p hp).2 (hv p hp).2 J (hS p hp)

/-- Soundararajan's diagonal count on the coefficient side. -/
theorem N2_prime_pow_le (S' : Finset ℕ) (hS' : ∀ p ∈ S', p.Prime) (w : ℕ → ℝ) (d : ℕ) :
    N2 ((∑ p ∈ S', (MonoidAlgebra.single p (w p) : MonoidAlgebra ℝ ℕ)) ^ d)
      ≤ (d.factorial : ℝ) * (∑ p ∈ S', w p ^ 2) ^ d := by
  classical
  have hexp : (∑ p ∈ S', (MonoidAlgebra.single p (w p) : MonoidAlgebra ℝ ℕ)) ^ d
      = ∑ q ∈ Fintype.piFinset fun _ : Fin d => S',
          MonoidAlgebra.single (∏ i, q i) (∏ i, w (q i)) := by
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [prod_single]
  rw [hexp, N2_sum_single]
  set Tu := Fintype.piFinset fun _ : Fin d => S' with hTu
  set W : (Fin d → ℕ) → ℝ := fun q => ∏ i, w (q i) with hW
  have hcount : ∀ q ∈ Tu, ((Tu.filter fun q' => ∏ i, q i = ∏ i, q' i).card : ℝ)
      ≤ (d.factorial : ℝ) := by
    intro q _
    have := DPa.card_fiber_le d S' hS' (∏ i, q i)
    have heq : (Tu.filter fun q' => ∏ i, q i = ∏ i, q' i)
        = (Tu.filter fun q' => ∏ i, q' i = ∏ i, q i) := by
      ext q'
      simp [eq_comm]
    rw [heq]
    exact_mod_cast this
  have hA : ∑ q ∈ Tu, ∑ q' ∈ Tu, (if ∏ i, q i = ∏ i, q' i then W q ^ 2 else 0)
      ≤ (d.factorial : ℝ) * ∑ q ∈ Tu, W q ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcount q hq) (sq_nonneg _)
  have hB : ∑ q ∈ Tu, ∑ q' ∈ Tu, (if ∏ i, q i = ∏ i, q' i then W q' ^ 2 else 0)
      ≤ (d.factorial : ℝ) * ∑ q ∈ Tu, W q ^ 2 := by
    rw [Finset.sum_comm]
    refine le_of_eq_of_le ?_ hA
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    by_cases h : ∏ i, q' i = ∏ i, q i
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hsq : ∑ q ∈ Tu, W q ^ 2 = (∑ p ∈ S', w p ^ 2) ^ d := by
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hW]
    exact (Finset.prod_pow _ _ _).symm
  calc ∑ q ∈ Tu, ∑ q' ∈ Tu, (if ∏ i, q i = ∏ i, q' i then W q * W q' else 0)
      ≤ ∑ q ∈ Tu, ∑ q' ∈ Tu,
          (if ∏ i, q i = ∏ i, q' i then (W q ^ 2 + W q' ^ 2) / 2 else 0) := by
        refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => ?_
        split_ifs
        · nlinarith [sq_nonneg (W q - W q')]
        · exact le_rfl
    _ = (1 / 2) * (∑ q ∈ Tu, ∑ q' ∈ Tu, (if ∏ i, q i = ∏ i, q' i then W q ^ 2 else 0))
        + (1 / 2) * (∑ q ∈ Tu, ∑ q' ∈ Tu, (if ∏ i, q i = ∏ i, q' i then W q' ^ 2 else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q' _ => ?_
        split_ifs
        · ring
        · ring
    _ ≤ (d.factorial : ℝ) * (∑ p ∈ S', w p ^ 2) ^ d := by
        rw [← hsq]
        linarith

end ZetaMoments.HMc
