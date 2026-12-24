/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.MB.Main
public import ClaimProof.ZetaMoments.HDa.Sums
public import ClaimProof.ZetaMoments.HDa.Params

@[expose] public section

namespace ZetaMoments.HDa

open Complex

/-- Mean square of the polynomial over squares of large primes. -/
theorem int_Q_le (hDP : DirichletPolyMoment) {x0 y T : ℝ} (hx0 : 2 ≤ x0) (hy : 2 ≤ y)
    (hyT : y ≤ T) : ∫ t in T..(2 * T), ‖Qp x0 y t‖ ^ 2 ≤ T / x0 := by
  have hT : 0 ≤ T := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun u : ℝ =>
      ‖∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0,
          ((cw y p : ℝ) : ℂ) * (p : ℂ) ^ (-((u : ℂ) * I))‖ ^ 2 := ⟨_, rfl⟩
  have e : ∀ t : ℝ, (-(2 * (t : ℂ) * I)) = -(((2 * t : ℝ) : ℂ) * I) := fun t => by simp
  have h1 : ∀ t : ℝ, ‖Qp x0 y t‖ ^ 2 = q (2 * t) := by
    intro t
    rw [hq]
    simp only [Qp, e t]
  have h2 : ∫ t in T..(2 * T), ‖Qp x0 y t‖ ^ 2 = ∫ t in T..(2 * T), q (2 * t) :=
    intervalIntegral.integral_congr (fun t _ => h1 t)
  rw [h2, intervalIntegral.integral_comp_mul_left q two_ne_zero, smul_eq_mul]
  have hmem : ∀ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0,
      p.Prime ∧ (p : ℝ) ≤ Real.sqrt y := by
    intro p hp
    have h := (Finset.mem_sdiff.mp hp).1
    exact ⟨(mem_primesUpTo.mp h).1, le_of_mem_primesUpTo (Real.sqrt_nonneg y) h⟩
  have hD := hDP 1 (Real.sqrt y) (2 * T) (2 * (2 * T)) (primesUpTo (Real.sqrt y) \ primesUpTo x0)
    (fun p => ((cw y p : ℝ) : ℂ)) (by linarith) hmem
  simp only [mul_one, Nat.factorial_one, Nat.cast_one, pow_one] at hD
  rw [Real.sq_sqrt (by linarith)] at hD
  have hfl : 1 ≤ ⌊x0⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl2 : x0 / 2 ≤ (⌊x0⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor x0
    linarith
  have hsum : ∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0, ‖((cw y p : ℝ) : ℂ)‖ ^ 2
      ≤ 1 / (2 * x0) := by
    calc ∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0, ‖((cw y p : ℝ) : ℂ)‖ ^ 2
        ≤ ∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0, (1 / 4) * (1 / (p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨c0, c1⟩ := cw_bounds (by linarith : 1 < y) (Finset.mem_sdiff.mp hp).1
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hp0 : (0 : ℝ) < p := by exact_mod_cast (hmem p hp).1.pos
          have h2 := pow_le_pow_left₀ c0 c1 2
          have e : (1 / (2 * (p : ℝ))) ^ 2 = (1 / 4) * (1 / (p : ℝ) ^ 2) := by
            field_simp; ring
          linarith
      _ = (1 / 4) * ∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0, 1 / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 4) * (1 / (⌊x0⌋₊ : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_inv_sq_le _ _ hfl
          intro p hp
          have h := Finset.mem_sdiff.mp hp
          by_contra hc
          exact h.2 (mem_primesUpTo.mpr ⟨(hmem p hp).1, not_lt.mp hc⟩)
      _ ≤ (1 / 4) * (2 / x0) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [div_le_div_iff₀ (by exact_mod_cast hfl) (by linarith)]
          linarith
      _ = 1 / (2 * x0) := by field_simp; ring
  have hsum0 : 0 ≤ ∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0, ‖((cw y p : ℝ) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hx0pos : 0 < x0 := by linarith
  have h3 : ((2 * (2 * T) - 2 * T) + 2 * y)
      * ∑ p ∈ primesUpTo (Real.sqrt y) \ primesUpTo x0, ‖((cw y p : ℝ) : ℂ)‖ ^ 2
      ≤ (4 * T) * (1 / (2 * x0)) := by
    apply mul_le_mul _ hsum hsum0 (by linarith)
    linarith
  have e : (4 * T) * (1 / (2 * x0)) = 2 * (T / x0) := by field_simp; ring
  have h4 : ∫ u in (2 * T)..(2 * (2 * T)), q u ≤ 2 * (T / x0) := by
    rw [hq]
    exact hD.trans (h3.trans_eq e)
  linarith

/-- High moments of the prime polynomial over block 0. -/
theorem int_P_le (hDP : DirichletPolyMoment) {CMU : ℝ}
    (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    {x0 y T : ℝ} (d : ℕ) (hx0 : 2 ≤ x0) (hxy : x0 ≤ y) (hxT : x0 ≤ T) :
    ∫ t in T..(2 * T), ‖Pp (primesUpTo x0) y t‖ ^ (2 * d)
      ≤ (T * (d.factorial : ℝ) + 2 * x0 ^ (2 * d)) * (Real.log (Real.log T) + CMU) ^ d := by
  have hT : 0 ≤ T := by linarith
  have h := hDP d x0 T (2 * T) (primesUpTo x0) (fun p => ((aw y p : ℝ) : ℂ)) (by linarith)
    (fun p hp => ⟨(mem_primesUpTo.mp hp).1, le_of_mem_primesUpTo (by linarith) hp⟩)
  unfold Pp
  refine h.trans ?_
  have hsum : ∑ p ∈ primesUpTo x0, ‖((aw y p : ℝ) : ℂ)‖ ^ 2 ≤ Real.log (Real.log T) + CMU := by
    calc ∑ p ∈ primesUpTo x0, ‖((aw y p : ℝ) : ℂ)‖ ^ 2 ≤ ∑ p ∈ primesUpTo x0, (1 : ℝ) / p := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          exact (aw_bounds (by linarith) (primesUpTo_mono hxy hp)).2.2
      _ ≤ Real.log (Real.log x0) + CMU := hMU x0 hx0
      _ ≤ _ := by
          have : Real.log (Real.log x0) ≤ Real.log (Real.log T) :=
            Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hxT)
          linarith
  have h0 : 0 ≤ ∑ p ∈ primesUpTo x0, ‖((aw y p : ℝ) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have e : 2 * T - T = T := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hsum d)
  have h1 : (0:ℝ) ≤ x0 ^ (2 * d) := by positivity
  have h2 : 0 ≤ T * (d.factorial : ℝ) := mul_nonneg hT (Nat.cast_nonneg _)
  linarith

/-- The square part inside block 0 is at most half the Mertens sum. -/
theorem norm_blockPoly_zero_le {CMU : ℝ}
    (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU)
    {x0 y : ℝ} (hx0 : 2 ≤ x0) (hy : 1 < y) (t : ℝ) :
    ‖blockPoly (primesUpTo x0) (aw y) (bw x0 y) t‖
      ≤ ‖Pp (primesUpTo x0) y t‖ + (Real.log (Real.log x0) + CMU) / 2 := by
  have e : blockPoly (primesUpTo x0) (aw y) (bw x0 y) t
      = Pp (primesUpTo x0) y t
        + ∑ p ∈ primesUpTo x0, ((bw x0 y p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I)) := by
    unfold blockPoly Pp
    rw [Finset.sum_add_distrib]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∑ p ∈ primesUpTo x0, ((bw x0 y p : ℝ) : ℂ) * (p : ℂ) ^ (-(2 * (t : ℂ) * I))‖
      ≤ ∑ p ∈ primesUpTo x0, (1 / 2) * ((1 : ℝ) / p) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p hp => ?_))
    have hpp := (mem_primesUpTo.mp hp).1
    obtain ⟨b0, b1⟩ := bw_bounds (x0 := x0) hy p
    have hn : ‖(p : ℂ) ^ (-(2 * (t : ℂ) * I))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos]
      simp
    rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg b0]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have e2 : 1 / (2 * (p : ℝ)) = (1 / 2) * ((1 : ℝ) / p) := by field_simp
    linarith
  rw [← Finset.mul_sum] at h1
  have h2 := hMU x0 hx0
  linarith

/-- The 4k-th moment on [T, 2T] from Soundararajan's bound (used with Cauchy–Schwarz/AM–GM). -/
theorem int_zeta_sq_le (hMB : MomentBound) {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      ∫ t in T..(2 * T), (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)) ^ 2
        ≤ C * T * Real.log T ^ (4 * k ^ 2 + 1) := by
  obtain ⟨C, hC⟩ := hMB (2 * k) 1 (by positivity) one_pos
  refine ⟨max C 0 * 2 * 2 ^ (4 * k ^ 2 + 1), by positivity, fun T hT => ?_⟩
  have hcont := MB.continuous_F (k := 2 * k) (by positivity)
  have hF0 := MB.F_nonneg (2 * k)
  have e1 : ∀ t : ℝ, (‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)) ^ 2 = MB.F (2 * k) t := by
    intro t
    unfold MB.F
    rw [mul_comm I (t : ℂ), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  simp only [e1]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) T (2 * T))
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, MB.F (2 * k) t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => hF0 t)
  have h3 : ∫ t in (0 : ℝ)..(2 * T), MB.F (2 * k) t
      ≤ C * (2 * T) * Real.log (2 * T) ^ ((2 * k) ^ 2 + 1) := hC (2 * T) (by linarith)
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos hT
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have hl0 : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hpow : Real.log (2 * T) ^ ((2 * k) ^ 2 + 1)
      ≤ 2 ^ (4 * k ^ 2 + 1) * Real.log T ^ (4 * k ^ 2 + 1) := by
    have e : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    rw [e, ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hl0 hl (by positivity)
  have hC0 : C ≤ max C 0 := le_max_left _ _
  have hm0 : 0 ≤ max C 0 := le_max_right _ _
  have hR0 : 0 ≤ Real.log (2 * T) ^ ((2 * k) ^ 2 + 1) := Real.rpow_nonneg hl0 _
  have hT0 : 0 ≤ 2 * T := by linarith
  have s1 : C * (2 * T) * Real.log (2 * T) ^ ((2 * k) ^ 2 + 1)
      ≤ max C 0 * (2 * T) * Real.log (2 * T) ^ ((2 * k) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0 hT0) hR0
  have s2 : max C 0 * (2 * T) * Real.log (2 * T) ^ ((2 * k) ^ 2 + 1)
      ≤ max C 0 * (2 * T) * (2 ^ (4 * k ^ 2 + 1) * Real.log T ^ (4 * k ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_left hpow (mul_nonneg hm0 hT0)
  have e3 : max C 0 * (2 * T) * (2 ^ (4 * k ^ 2 + 1) * Real.log T ^ (4 * k ^ 2 + 1))
      = max C 0 * 2 * 2 ^ (4 * k ^ 2 + 1) * T * Real.log T ^ (4 * k ^ 2 + 1) := by ring
  linarith

theorem continuous_zeta_pow {k : ℝ} (hk : 0 < k) :
    Continuous (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)) := by
  have h := MB.continuous_F hk
  have e : (fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)) = MB.F k := by
    funext t
    unfold MB.F
    rw [mul_comm I (t : ℂ)]
  rw [e]
  exact h

end ZetaMoments.HDa
