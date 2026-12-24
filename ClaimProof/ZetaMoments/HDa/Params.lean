/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Sums

@[expose] public section

namespace ZetaMoments.HDa

open Complex

theorem mem_primesUpTo {x : ℝ} {p : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ ⌊x⌋₊ := by
  unfold primesUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp.one_le, h⟩, hp⟩

theorem le_of_mem_primesUpTo {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p ∈ primesUpTo x) :
    (p : ℝ) ≤ x :=
  (Nat.le_floor_iff hx).mp (mem_primesUpTo.mp hp).2

theorem primesUpTo_mono {x y : ℝ} (h : x ≤ y) : primesUpTo x ⊆ primesUpTo y := by
  intro p hp
  rw [mem_primesUpTo] at hp ⊢
  exact ⟨hp.1, hp.2.trans (Nat.floor_le_floor h)⟩

theorem lt_of_not_mem_primesUpTo {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime)
    (h : p ∉ primesUpTo x) : x < (p : ℝ) := by
  rw [mem_primesUpTo] at h
  have h2 : ⌊x⌋₊ < p := by
    by_contra hc
    exact h ⟨hp, not_lt.mp hc⟩
  exact (Nat.floor_lt hx).mp h2

/-- The blocks of primes: block 0 = primes ≤ x 0, block i+1 = primes in (x i, x (i+1)]. -/
noncomputable def blk (x : ℕ → ℝ) : ℕ → Finset ℕ
  | 0 => primesUpTo (x 0)
  | (i+1) => primesUpTo (x (i+1)) \ primesUpTo (x i)

theorem blk_zero (x : ℕ → ℝ) : blk x 0 = primesUpTo (x 0) := rfl

theorem blk_succ (x : ℕ → ℝ) (i : ℕ) :
    blk x (i+1) = primesUpTo (x (i+1)) \ primesUpTo (x i) := rfl

theorem blk_subset (x : ℕ → ℝ) (i : ℕ) : blk x i ⊆ primesUpTo (x i) := by
  cases i with
  | zero => exact Finset.Subset.refl _
  | succ i => exact Finset.sdiff_subset

theorem blk_disjoint (x : ℕ → ℝ) (hx : Monotone x) {i i' : ℕ} (h : i < i') :
    Disjoint (blk x i) (blk x i') := by
  obtain ⟨m, rfl⟩ : ∃ m, i' = m+1 := ⟨i'-1, by omega⟩
  have h1 : blk x i ⊆ primesUpTo (x m) :=
    (blk_subset x i).trans (primesUpTo_mono (hx (by omega)))
  rw [Finset.disjoint_left]
  intro p hp hp'
  rw [blk_succ] at hp'
  exact (Finset.mem_sdiff.mp hp').2 (h1 hp)

theorem sum_blk {M : Type*} [AddCommMonoid M] (x : ℕ → ℝ) (hx : Monotone x) (f : ℕ → M) (j : ℕ) :
    ∑ i ∈ Finset.range (j+1), ∑ p ∈ blk x i, f p = ∑ p ∈ primesUpTo (x j), f p := by
  induction j with
  | zero => simp [blk]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, blk_succ, add_comm]
    exact Finset.sum_sdiff (primesUpTo_mono (hx (Nat.le_succ j)))

/-- Coefficient of p^(-it) in primePart y (1/2 + 1/log y + it). -/
noncomputable def aw (y : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-(1 / 2 + 1 / Real.log y)) * (Real.log (y / p) / Real.log y)

/-- Coefficient of p^(-2it) in squarePart y (1/2 + 1/log y + it). -/
noncomputable def cw (y : ℝ) (p : ℕ) : ℝ :=
  1 / 2 * (p : ℝ) ^ (-(2 * (1 / 2 + 1 / Real.log y))) * (Real.log (y / (p : ℝ) ^ 2) / Real.log y)

/-- The square coefficients kept inside block 0. -/
noncomputable def bw (x0 y : ℝ) (p : ℕ) : ℝ :=
  if p ∈ primesUpTo (Real.sqrt y) ∩ primesUpTo x0 then cw y p else 0

/-- The polynomial over squares of the primes beyond block 0. -/
noncomputable def Qp (x0 y t : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0, ((cw y p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * t * I))

/-- A prime polynomial with the weights of level y. -/
noncomputable def Pp (S : Finset ℕ) (y t : ℝ) : ℂ :=
  ∑ p ∈ S, ((aw y p : ℝ) : ℂ) * (p : ℂ) ^ (-(t * I))

theorem primePart_eq (x t : ℝ) :
    primePart x (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + t * I)
      = ∑ p ∈ primesUpTo x, ((aw x p : ℝ) : ℂ) * (p : ℂ) ^ (-((t : ℂ) * I)) := by
  unfold primePart
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (mem_primesUpTo.mp hp).1.ne_zero
  have hre : (p : ℂ) ^ (-((1 / 2 + 1 / Real.log x : ℝ) : ℂ))
      = (((p : ℝ) ^ (-(1 / 2 + 1 / Real.log x)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [neg_add, Complex.cpow_add _ _ hp0, hre, aw, Complex.ofReal_mul]
  ring

theorem squarePart_eq (x t : ℝ) :
    squarePart x (((1 / 2 + 1 / Real.log x : ℝ) : ℂ) + t * I)
      = ∑ p ∈ primesUpTo (Real.sqrt x), ((cw x p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I)) := by
  unfold squarePart
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (mem_primesUpTo.mp hp).1.ne_zero
  have hexp : -(2 * ((((1 / 2 + 1 / Real.log x : ℝ) : ℂ)) + t * I))
      = ((-(2 * (1 / 2 + 1 / Real.log x)) : ℝ) : ℂ) + -(2 * (t : ℂ) * I) := by
    push_cast; ring
  have hre : (p : ℂ) ^ (((-(2 * (1 / 2 + 1 / Real.log x)) : ℝ) : ℂ))
      = (((p : ℝ) ^ (-(2 * (1 / 2 + 1 / Real.log x))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [hexp, Complex.cpow_add _ _ hp0, hre, cw]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- The block decomposition of primePart + squarePart at level j. -/
theorem decomp (x : ℕ → ℝ) (hx : Monotone x) (j : ℕ) (t : ℝ) :
    primePart (x j) (((1 / 2 + 1 / Real.log (x j) : ℝ) : ℂ) + t * I)
      + squarePart (x j) (((1 / 2 + 1 / Real.log (x j) : ℝ) : ℂ) + t * I)
      = ∑ i ∈ Finset.range (j+1), blockPoly (blk x i) (aw (x j)) (bw (x 0) (x j)) t
        + Qp (x 0) (x j) t := by
  have hb : ∀ S : Finset ℕ, blockPoly S (aw (x j)) (bw (x 0) (x j)) t
      = ∑ p ∈ S, ((aw (x j) p : ℝ) : ℂ) * (p : ℂ) ^ (-((t : ℂ) * I))
        + ∑ p ∈ S, ((bw (x 0) (x j) p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I)) := by
    intro S; unfold blockPoly; rw [Finset.sum_add_distrib]
  simp only [hb]
  rw [Finset.sum_add_distrib, sum_blk x hx, sum_blk x hx, primePart_eq, squarePart_eq, add_assoc]
  congr 1
  have h1 : ∑ p ∈ primesUpTo (x j), ((bw (x 0) (x j) p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I))
      = ∑ p ∈ primesUpTo (Real.sqrt (x j)) ∩ primesUpTo (x 0),
          ((cw (x j) p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I)) := by
    have h2 : ∀ p : ℕ, ((bw (x 0) (x j) p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I))
        = if p ∈ primesUpTo (Real.sqrt (x j)) ∩ primesUpTo (x 0)
          then ((cw (x j) p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I)) else 0 := by
      intro p; unfold bw; split_ifs <;> simp
    simp only [h2]
    rw [Finset.sum_ite_mem]
    congr 1
    rw [Finset.inter_eq_right]
    exact Finset.inter_subset_right.trans (primesUpTo_mono (hx (Nat.zero_le j)))
  rw [h1]
  unfold Qp
  exact (Finset.sum_inter_add_sum_sdiff _ _ _).symm

/-- On blocks beyond block 0 the block polynomial has no square terms. -/
theorem blockPoly_eq_Pp (S : Finset ℕ) (x0 y t : ℝ) (hx0 : ∀ p ∈ S, p ∉ primesUpTo x0) :
    blockPoly S (aw y) (bw x0 y) t = Pp S y t := by
  unfold blockPoly Pp
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : p ∉ primesUpTo x0 := hx0 p hp
  have hb : bw x0 y p = 0 := by
    unfold bw
    rw [if_neg]
    intro h
    exact hp0 (Finset.mem_inter.mp h).2
  rw [hb]
  simp

theorem not_mem_zero_of_mem_blk_succ (x : ℕ → ℝ) (hx : Monotone x) (i : ℕ) :
    ∀ p ∈ blk x (i+1), p ∉ primesUpTo (x 0) := by
  intro p hp h0
  rw [blk_succ] at hp
  exact (Finset.mem_sdiff.mp hp).2 (primesUpTo_mono (hx (Nat.zero_le i)) h0)

theorem weight_mem {x : ℝ} (hx : 1 < x) {n : ℝ} (hn1 : 1 ≤ n) (hnx : n ≤ x) :
    0 ≤ Real.log (x / n) / Real.log x ∧ Real.log (x / n) / Real.log x ≤ 1 := by
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hn0 : 0 < n := by linarith
  constructor
  · apply div_nonneg _ hlx.le
    apply Real.log_nonneg
    rw [le_div_iff₀ hn0]; linarith
  · rw [div_le_one hlx]
    apply Real.log_le_log (by positivity)
    exact div_le_self (by linarith) hn1

theorem aw_bounds {y : ℝ} (hy : 1 < y) {p : ℕ} (hp : p ∈ primesUpTo y) :
    0 ≤ aw y p ∧ aw y p ≤ 1 ∧ aw y p ^ 2 ≤ 1 / (p : ℝ) := by
  have hpp := (mem_primesUpTo.mp hp).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpx : (p : ℝ) ≤ y := le_of_mem_primesUpTo (by linarith) hp
  have hlx : 0 < Real.log y := Real.log_pos hy
  obtain ⟨hw0, hw1⟩ := weight_mem hy hp1 hpx
  have hr0 : 0 ≤ (p : ℝ) ^ (-(1 / 2 + 1 / Real.log y)) := Real.rpow_nonneg hp0.le _
  have hr1 : (p : ℝ) ^ (-(1 / 2 + 1 / Real.log y)) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by have := one_div_pos.mpr hlx; linarith)
  have hc0 : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hp0.le _
  have hc1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
  have h2 : ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (p : ℝ) := by
    have he : (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, he, Real.rpow_neg_one, one_div]
  have hle : aw y p ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul hr1 hw1 hw0 hc0
  have h0 : 0 ≤ aw y p := mul_nonneg hr0 hw0
  refine ⟨h0, by linarith, ?_⟩
  calc aw y p ^ 2 ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ)) * 1) ^ 2 := pow_le_pow_left₀ h0 hle 2
    _ = 1 / (p : ℝ) := by rw [mul_one, h2]

theorem cw_bounds {y : ℝ} (hy : 1 < y) {p : ℕ} (hp : p ∈ primesUpTo (Real.sqrt y)) :
    0 ≤ cw y p ∧ cw y p ≤ 1 / (2 * (p : ℝ)) := by
  have hpp := (mem_primesUpTo.mp hp).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hps : (p : ℝ) ≤ Real.sqrt y := le_of_mem_primesUpTo (Real.sqrt_nonneg y) hp
  have hp2x : (p : ℝ) ^ 2 ≤ y := by
    have := pow_le_pow_left₀ hp0.le hps 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hlx : 0 < Real.log y := Real.log_pos hy
  obtain ⟨hw0, hw1⟩ := weight_mem hy (by nlinarith : (1 : ℝ) ≤ (p : ℝ) ^ 2) hp2x
  have hr0 : 0 ≤ (p : ℝ) ^ (-(2 * (1 / 2 + 1 / Real.log y))) := Real.rpow_nonneg hp0.le _
  have hr1 : (p : ℝ) ^ (-(2 * (1 / 2 + 1 / Real.log y))) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by have := one_div_pos.mpr hlx; linarith)
  rw [Real.rpow_neg_one] at hr1
  have hinv : (0:ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  constructor
  · unfold cw; exact mul_nonneg (mul_nonneg (by norm_num) hr0) hw0
  · calc cw y p ≤ 1 / 2 * (p : ℝ)⁻¹ * 1 := by
          unfold cw
          apply mul_le_mul _ hw1 hw0 (by positivity)
          exact mul_le_mul_of_nonneg_left hr1 (by norm_num)
      _ = 1 / (2 * (p : ℝ)) := by rw [mul_one, one_div, one_div, mul_inv]

theorem bw_bounds {x0 y : ℝ} (hy : 1 < y) (p : ℕ) :
    0 ≤ bw x0 y p ∧ bw x0 y p ≤ 1 / (2 * (p : ℝ)) := by
  unfold bw
  split_ifs with h
  · exact cw_bounds hy (Finset.mem_inter.mp h).1
  · exact ⟨le_rfl, by positivity⟩

end ZetaMoments.HDa
