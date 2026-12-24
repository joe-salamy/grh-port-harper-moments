/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Sums
public import ClaimProof.ZetaMoments.HDa.Params
public import ClaimProof.ZetaMoments.HDa.Trunc

@[expose] public section

namespace ZetaMoments.HDa

open Complex

/-- The body of HarperMeanValue for fixed k and C. -/
def HMk (k C : ℝ) : Prop :=
  ∀ (r d : ℕ) (S : ℕ → Finset ℕ) (S' : Finset ℕ) (y : ℕ → ℝ) (y' : ℝ)
    (J : ℕ → ℕ) (a b : ℕ → ℝ) (c : ℕ → ℂ) (A B : ℝ), A ≤ B →
    (∀ i < r, 1 ≤ y i ∧
      ∀ p ∈ S i, p.Prime ∧ (p : ℝ) ≤ y i ∧ 0 ≤ a p ∧ a p ≤ 1 ∧ 0 ≤ b p ∧ b p ≤ 1) →
    (∀ i < r, ∀ i' < r, i ≠ i' → Disjoint (S i) (S i')) →
    1 ≤ y' → (∀ p ∈ S', p.Prime ∧ (p : ℝ) ≤ y') → (∀ i < r, Disjoint (S i) S') →
    ∫ t in A..B,
        (∏ i ∈ Finset.range r, ‖expTrunc (J i) ((k : ℂ) * blockPoly (S i) a b t)‖ ^ 2) *
          ‖∑ p ∈ S', c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * d)
      ≤ ((B - A) *
            Real.exp (k ^ 2 * ∑ i ∈ Finset.range r, ∑ p ∈ S i, a p ^ 2
              + C * ∑ i ∈ Finset.range r, ∑ p ∈ S i, (a p ^ 2 * b p + b p ^ 2)) *
            (d.factorial : ℝ)
          + 2 * Real.exp (4 * k * r) * (∏ i ∈ Finset.range r, y i ^ (4 * J i)) * y' ^ (2 * d))
        * (∑ p ∈ S', ‖c p‖ ^ 2) ^ d

theorem hm_iff : HarperMeanValue ↔ ∀ k : ℝ, 0 < k → ∃ C : ℝ, HMk k C := Iff.rfl

/-- HarperMeanValue applied to the blocks at level j, with Mertens' bound inserted. -/
theorem core_mean {k C CMU : ℝ} (hHM : HMk k C)
    (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    (x : ℕ → ℝ) (hx : Monotone x) (hx0 : 2 ≤ x 0) (J : ℕ → ℕ) (j d : ℕ) (S' : Finset ℕ) (y' : ℝ)
    (c : ℕ → ℂ) (T : ℝ) (hT : 0 ≤ T) (hxT : x j ≤ T) (hy' : 1 ≤ y')
    (hS' : ∀ p ∈ S', p.Prime ∧ (p : ℝ) ≤ y') (hdisj : ∀ i < j + 1, Disjoint (blk x i) S') :
    ∫ t in T..(2 * T),
        (∏ i ∈ Finset.range (j + 1),
          ‖expTrunc (J i) ((k : ℂ) * blockPoly (blk x i) (aw (x j)) (bw (x 0) (x j)) t)‖ ^ 2) *
          ‖∑ p ∈ S', c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * d)
      ≤ (T * Real.exp (k ^ 2 * (Real.log (Real.log T) + CMU) + |C|) * (d.factorial : ℝ)
          + 2 * Real.exp (4 * k * ((j + 1 : ℕ) : ℝ)) * (∏ i ∈ Finset.range (j + 1), x i ^ (4 * J i))
              * y' ^ (2 * d))
        * (∑ p ∈ S', ‖c p‖ ^ 2) ^ d := by
  have hxi : ∀ i, 2 ≤ x i := fun i => hx0.trans (hx (Nat.zero_le i))
  have hxj : 2 ≤ x j := hxi j
  have hxj1 : 1 < x j := by linarith
  have hmem : ∀ i < j + 1, ∀ p ∈ blk x i, p ∈ primesUpTo (x j) := fun i hi p hp =>
    primesUpTo_mono (hx (by omega)) (blk_subset x i hp)
  have H1 : ∀ i < j + 1, 1 ≤ x i ∧ ∀ p ∈ blk x i, p.Prime ∧ (p : ℝ) ≤ x i ∧ 0 ≤ aw (x j) p ∧
      aw (x j) p ≤ 1 ∧ 0 ≤ bw (x 0) (x j) p ∧ bw (x 0) (x j) p ≤ 1 := by
    intro i hi
    refine ⟨by linarith [hxi i], fun p hp => ?_⟩
    have hpi := blk_subset x i hp
    have hpj := hmem i hi p hp
    have hpp := (mem_primesUpTo.mp hpi).1
    obtain ⟨a0, a1, _⟩ := aw_bounds hxj1 hpj
    obtain ⟨b0, b1⟩ := bw_bounds (x0 := x 0) hxj1 p
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    refine ⟨hpp, le_of_mem_primesUpTo (by linarith [hxi i]) hpi, a0, a1, b0, b1.trans ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  have H2 : ∀ i < j + 1, ∀ i' < j + 1, i ≠ i' → Disjoint (blk x i) (blk x i') := by
    intro i _ i' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact blk_disjoint x hx h
    · exact (blk_disjoint x hx h).symm
  have h := hHM (j + 1) d (blk x) S' x y' J (aw (x j)) (bw (x 0) (x j)) c T (2 * T) (by linarith)
    H1 H2 hy' hS' hdisj
  refine h.trans ?_
  have hS0 : 0 ≤ (∑ p ∈ S', ‖c p‖ ^ 2) ^ d := by positivity
  apply mul_le_mul_of_nonneg_right _ hS0
  have hsumA : ∑ i ∈ Finset.range (j + 1), ∑ p ∈ blk x i, aw (x j) p ^ 2
      ≤ Real.log (Real.log T) + CMU := by
    rw [sum_blk x hx]
    calc ∑ p ∈ primesUpTo (x j), aw (x j) p ^ 2 ≤ ∑ p ∈ primesUpTo (x j), (1 : ℝ) / p :=
          Finset.sum_le_sum (fun p hp => (aw_bounds hxj1 hp).2.2)
      _ ≤ Real.log (Real.log (x j)) + CMU := hMU _ hxj
      _ ≤ _ := by
          have : Real.log (Real.log (x j)) ≤ Real.log (Real.log T) :=
            Real.log_le_log (Real.log_pos hxj1) (Real.log_le_log (by linarith) hxT)
          linarith
  have hterm : ∀ p ∈ primesUpTo (x j),
      aw (x j) p ^ 2 * bw (x 0) (x j) p + bw (x 0) (x j) p ^ 2 ≤ 1 / (p : ℝ) ^ 2 ∧
      0 ≤ aw (x j) p ^ 2 * bw (x 0) (x j) p + bw (x 0) (x j) p ^ 2 := by
    intro p hp
    obtain ⟨a0, a1, a2⟩ := aw_bounds hxj1 hp
    obtain ⟨b0, b1⟩ := bw_bounds (x0 := x 0) hxj1 p
    have hpp := (mem_primesUpTo.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have h1 : aw (x j) p ^ 2 * bw (x 0) (x j) p ≤ (1 / (p : ℝ)) * (1 / (2 * (p : ℝ))) :=
      mul_le_mul a2 b1 b0 (by positivity)
    have h2 : bw (x 0) (x j) p ^ 2 ≤ (1 / (2 * (p : ℝ))) ^ 2 := pow_le_pow_left₀ b0 b1 2
    have e : (1 / (p : ℝ)) * (1 / (2 * (p : ℝ))) + (1 / (2 * (p : ℝ))) ^ 2
        = (3 / 4) * (1 / (p : ℝ) ^ 2) := by field_simp; ring
    have h3 : (0:ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
    refine ⟨by nlinarith, by positivity⟩
  have hsumB : ∑ i ∈ Finset.range (j + 1), ∑ p ∈ blk x i,
      (aw (x j) p ^ 2 * bw (x 0) (x j) p + bw (x 0) (x j) p ^ 2) ≤ 1 := by
    rw [sum_blk x hx]
    calc ∑ p ∈ primesUpTo (x j), (aw (x j) p ^ 2 * bw (x 0) (x j) p + bw (x 0) (x j) p ^ 2)
        ≤ ∑ p ∈ primesUpTo (x j), 1 / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum (fun p hp => (hterm p hp).1)
      _ ≤ 1 / ((1 : ℕ) : ℝ) :=
          sum_inv_sq_le _ 1 le_rfl (fun p hp => (mem_primesUpTo.mp hp).1.one_lt)
      _ = 1 := by norm_num
  have hsumB0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), ∑ p ∈ blk x i,
      (aw (x j) p ^ 2 * bw (x 0) (x j) p + bw (x 0) (x j) p ^ 2) := by
    rw [sum_blk x hx]
    exact Finset.sum_nonneg (fun p hp => (hterm p hp).2)
  have hexp : Real.exp (k ^ 2 * ∑ i ∈ Finset.range (j + 1), ∑ p ∈ blk x i, aw (x j) p ^ 2
      + C * ∑ i ∈ Finset.range (j + 1), ∑ p ∈ blk x i,
        (aw (x j) p ^ 2 * bw (x 0) (x j) p + bw (x 0) (x j) p ^ 2))
      ≤ Real.exp (k ^ 2 * (Real.log (Real.log T) + CMU) + |C|) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hsumA (sq_nonneg k)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self C) hsumB0
    have h3 := mul_le_mul_of_nonneg_left hsumB (abs_nonneg C)
    linarith
  have e1 : (2 * T - T) = T := by ring
  rw [e1]
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hT)
    (Nat.cast_nonneg d.factorial : (0:ℝ) ≤ (d.factorial : ℝ))
  linarith

theorem continuous_cpow_neg {p : ℕ} (hp : p ≠ 0) :
    Continuous (fun t : ℝ => (p : ℂ) ^ (-((t : ℂ) * I))) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hp))

theorem continuous_cpow_neg_two {p : ℕ} (hp : p ≠ 0) :
    Continuous (fun t : ℝ => (p : ℂ) ^ (-(2 * (t : ℂ) * I))) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hp))

theorem continuous_blockPoly (S : Finset ℕ) (a b : ℕ → ℝ) (hS : ∀ p ∈ S, p ≠ 0) :
    Continuous (fun t : ℝ => blockPoly S a b t) := by
  unfold blockPoly
  refine continuous_finsetSum _ (fun p hp => ?_)
  exact (continuous_const.mul (continuous_cpow_neg (hS p hp))).add
    (continuous_const.mul (continuous_cpow_neg_two (hS p hp)))

theorem continuous_Pp (S : Finset ℕ) (y : ℝ) (hS : ∀ p ∈ S, p ≠ 0) :
    Continuous (fun t : ℝ => Pp S y t) := by
  unfold Pp
  exact continuous_finsetSum _ (fun p hp => continuous_const.mul (continuous_cpow_neg (hS p hp)))

theorem continuous_Qp (x0 y : ℝ) : Continuous (fun t : ℝ => Qp x0 y t) := by
  unfold Qp
  refine continuous_finsetSum _ (fun p hp => continuous_const.mul (continuous_cpow_neg_two ?_))
  exact (mem_primesUpTo.mp (Finset.mem_sdiff.mp hp).1).1.ne_zero

theorem blk_ne_zero (x : ℕ → ℝ) (i : ℕ) : ∀ p ∈ blk x i, p ≠ 0 :=
  fun p hp => (mem_primesUpTo.mp (blk_subset x i hp)).1.ne_zero

theorem continuous_trunc_prod (x : ℕ → ℝ) (J : ℕ → ℕ) (k : ℝ) (a b : ℕ → ℝ) (m : ℕ) :
    Continuous (fun t : ℝ => ∏ i ∈ Finset.range m,
      ‖expTrunc (J i) ((k : ℂ) * blockPoly (blk x i) a b t)‖ ^ 2) := by
  refine continuous_finsetProd _ (fun i _ => ?_)
  exact (((continuous_expTrunc (J i)).comp
    (continuous_const.mul (continuous_blockPoly _ a b (blk_ne_zero x i)))).norm).pow 2

end ZetaMoments.HDa
