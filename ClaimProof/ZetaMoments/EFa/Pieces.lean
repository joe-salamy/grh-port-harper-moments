/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.EFa.Blocks

@[expose] public section

/-!
# The Dirichlet-series piece `∑ Λ(n) n^{-s} ℓ(n u)` and its Mellin transform
-/

namespace ZetaMoments.EFa

open Complex Set MeasureTheory Filter Topology
open ArithmeticFunction (vonMangoldt)

/-- Term of the Dirichlet-series piece. -/
noncomputable def Aterm (s : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  (vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * ell (n * u)

theorem Aterm_zero (s : ℂ) (u : ℝ) : Aterm s 0 u = 0 := by
  simp [Aterm]

theorem hasMellin_Aterm (s : ℂ) (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    HasMellin (Aterm s n) w
      ((vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * ((n : ℂ) ^ (-w) * (1 / w ^ 2))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : Aterm s 0 = fun _ => (0 : ℂ) := funext (Aterm_zero s)
    rw [h0]
    refine ⟨?_, ?_⟩
    · simp [MellinConvergent]
    · simp [mellin]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h := hasMellin_ell hw
    have hc : MellinConvergent (fun t : ℝ => ell (n * t)) w :=
      (MellinConvergent.comp_mul_left hn').2 h.1
    have hm : mellin (fun t : ℝ => ell (n * t)) w = (n : ℂ) ^ (-w) * (1 / w ^ 2) := by
      rw [mellin_comp_mul_left _ _ hn', h.2, smul_eq_mul, Complex.ofReal_natCast]
    exact hasMellin_const_mul ⟨hc, hm⟩ ((vonMangoldt n : ℂ) * (n : ℂ) ^ (-s))

theorem summable_vonMangoldt_rpow {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-x)) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (x : ℂ))
    (by simpa using hx)).norm
  refine h.congr (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne']
    simp only [norm_div, Complex.norm_natCast_cpow_of_pos hn, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem norm_Aterm_le (s : ℂ) (n : ℕ) {w : ℂ} (hw : 1 ≤ w.re) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (w - 1) • Aterm s n t‖
      ≤ vonMangoldt n * (n : ℝ) ^ (-(s.re + w.re - 1)) * ellR t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Aterm_zero]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hΛ : 0 ≤ vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hpn : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg hn'.le _
  by_cases h1 : (n : ℝ) * t ∈ Ioc (0 : ℝ) 1
  · have ht1 : t ≤ 1 / n := by
      rw [le_div_iff₀ hn']
      linarith [h1.2]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ht1' : t ≤ 1 := ht1.trans (by rw [div_le_one hn']; exact hn1)
    have hle : Real.log (n * t) ≤ 0 := Real.log_nonpos h1.1.le h1.2
    have hlog : -Real.log (n * t) ≤ -Real.log t := by
      rw [Real.log_mul hn'.ne' ht.ne']
      have := Real.log_nonneg hn1
      linarith
    have hpow : t ^ (w.re - 1) ≤ (n : ℝ) ^ (-(w.re - 1)) := by
      calc t ^ (w.re - 1) ≤ (1 / (n : ℝ)) ^ (w.re - 1) :=
            Real.rpow_le_rpow ht.le ht1 (by linarith)
        _ = (n : ℝ) ^ (-(w.re - 1)) := by
            rw [one_div, Real.inv_rpow hn'.le, Real.rpow_neg hn'.le]
    have a1 : ‖(t : ℂ) ^ (w - 1)‖ = t ^ (w.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp
    have a2 : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hn]; simp
    have a3 : ‖((vonMangoldt n : ℝ) : ℂ)‖ = vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_of_nonneg hΛ]
    have a4 : ‖-((Real.log (n * t) : ℝ) : ℂ)‖ = -Real.log (n * t) := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hle]
    have e : vonMangoldt n * (n : ℝ) ^ (-(s.re + w.re - 1))
        = (n : ℝ) ^ (-(w.re - 1)) * (vonMangoldt n * (n : ℝ) ^ (-s.re)) := by
      rw [show -(s.re + w.re - 1) = -(w.re - 1) + -s.re by ring, Real.rpow_add hn']
      ring
    rw [Aterm, ell_of_mem h1, smul_eq_mul, norm_mul, norm_mul, norm_mul, a1, a2, a3, a4, ellR,
      indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1'⟩), e]
    refine le_trans (mul_le_mul hpow (mul_le_mul_of_nonneg_left hlog (mul_nonneg hΛ hpn))
      (mul_nonneg (mul_nonneg hΛ hpn) (by linarith)) (Real.rpow_nonneg hn'.le _))
      (le_of_eq (by ring))
  · rw [Aterm, ell_of_notMem h1]
    simp only [mul_zero, smul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hΛ (Real.rpow_nonneg hn'.le _)) (ellR_nonneg t)

/-- Mellin transform of the Dirichlet-series piece: `-(ζ'/ζ)(s+w)/w²`. -/
theorem hasMellin_A (s : ℂ) {w : ℂ} (hs : 0 < s.re) (hw : 2 ≤ w.re) :
    HasMellin (fun u => ∑' n, Aterm s n u) w (-(1 / w ^ 2) * logDeriv riemannZeta (s + w)) := by
  have hw0 : 0 < w.re := by linarith
  have hsw : 1 < (s + w).re := by rw [add_re]; linarith
  obtain ⟨h1, h2⟩ := hasMellin_tsum (F := Aterm s) (w := w) (g := ellR)
    (M := fun n : ℕ => vonMangoldt n * (n : ℝ) ^ (-(s.re + w.re - 1)))
    (fun n => hasMellin_Aterm s n hw0) integrableOn_ellR
    (summable_vonMangoldt_rpow (by linarith)) (fun n t ht => norm_Aterm_le s n (by linarith) ht)
  refine ⟨h2, ?_⟩
  have h3 : HasSum (fun n : ℕ => (1 / w ^ 2) *
        LSeries.term (fun n => (vonMangoldt n : ℂ)) (s + w) n)
      ((1 / w ^ 2) * LSeries (fun n => (vonMangoldt n : ℂ)) (s + w)) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hsw).hasSum.mul_left _
  have e : (fun n : ℕ => (vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * ((n : ℂ) ^ (-w) * (1 / w ^ 2)))
      = fun n : ℕ => (1 / w ^ 2) * LSeries.term (fun n => (vonMangoldt n : ℂ)) (s + w) n := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_add _ _ hn0, Complex.cpow_neg,
        Complex.cpow_neg]
      ring
  rw [e] at h1
  rw [h1.unique h3, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hsw,
    logDeriv_apply]
  ring

theorem Aterm_eq_zero_of_lt (s : ℂ) {n : ℕ} {u : ℝ} (h : 1 < (n : ℝ) * u) : Aterm s n u = 0 := by
  rw [Aterm, ell_of_notMem (fun h' => absurd h'.2 (not_le.2 h)), mul_zero]

theorem tsum_Aterm_eq_sum (s : ℂ) {u : ℝ} {N : ℕ} (hu : 0 ≤ u) (h : 1 < (N : ℝ) * u) :
    ∑' n, Aterm s n u = ∑ n ∈ Finset.range N, Aterm s n u := by
  refine tsum_eq_sum (fun n hn => Aterm_eq_zero_of_lt s ?_)
  have h1 : N ≤ n := by simpa using hn
  have h2 : (N : ℝ) ≤ n := by exact_mod_cast h1
  exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_right h2 hu)

theorem continuousOn_Aterm (s : ℂ) (n : ℕ) : ContinuousOn (Aterm s n) (Ioi 0) := by
  have h : ContinuousOn (fun u : ℝ => ell (n * u)) (Ioi 0) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_mul]
      exact continuousOn_const
    · refine continuousOn_ell.comp (continuousOn_const.mul continuousOn_id) (fun u hu => ?_)
      have hu0 : (0 : ℝ) < u := hu
      exact mul_pos (Nat.cast_pos.2 hn) hu0
  exact continuousOn_const.mul h

theorem continuousOn_tsum_Aterm (s : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun u => ∑' n, Aterm s n u) (Ioi δ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN' : 1 < (N : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hN
  have h : ContinuousOn (fun u => ∑ n ∈ Finset.range N, Aterm s n u) (Ioi δ) :=
    continuousOn_finsetSum _ (fun n _ => (continuousOn_Aterm s n).mono
      (fun u (hu : δ < u) => hδ.trans hu))
  refine h.congr (fun u hu => ?_)
  have hu' : δ < u := hu
  exact tsum_Aterm_eq_sum s (hδ.trans hu').le
    (hN'.trans_le (mul_le_mul_of_nonneg_left hu'.le (Nat.cast_nonneg N)))

end ZetaMoments.EFa
