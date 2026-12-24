/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.TK.Toolkit
public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# Basic facts about the nontrivial zeros

Also here: `xiZero_ne_one`, `not_trivial_zero_of_re_pos`,
`xiZero_finite_norm_le`, `summable_xiMult_div_sub_sq`, `summable_xiMult_mul_inv_sub_re`,
`hasSum_zeroSumRe`, `summable_xiMult_mul_inv_re`, `xiZero_inv_sub_re`, `xiZero_inv_re`,
`norm_sub_xiZero_sq`, `sub_xiZero_ne_zero`, `norm_sub_xiZero_le_of_re_le`,
`re_sub_half_le_norm_sub_xiZero`, `norm_cpow_sub_xiZero_le`, `norm_cpow_xiZero_sub`,
`summable_xiMult_mul_cpow_div_sub_sq`, `tsum_xiMult_div_norm_sub_sq_le`, `zeroSumRe_mul_le`,
`tsum_xiMult_div_norm_sub_sq_eq`.
-/

namespace ZetaMoments

open Complex ZetaMoments.TK

theorem xiZero_re_pos (ρ : XiZero) : 0 < (ρ : ℂ).re := (re_mem_Ioo_of_riemannXi_eq_zero ρ.2).1

theorem xiZero_re_lt_one (ρ : XiZero) : (ρ : ℂ).re < 1 := (re_mem_Ioo_of_riemannXi_eq_zero ρ.2).2

theorem xiZero_ne_zero (ρ : XiZero) : (ρ : ℂ) ≠ 0 := fun h => by
  have := xiZero_re_pos ρ
  rw [h] at this
  simp at this

theorem xiZero_ne_one (ρ : XiZero) : (ρ : ℂ) ≠ 1 := fun h => by
  have := xiZero_re_lt_one ρ
  rw [h] at this
  simp at this

theorem xiMult_pos (ρ : XiZero) : 0 < xiMult ρ := analyticOrderNatAt_riemannXi_pos ρ.2

theorem riemannZeta_eq_zero_of_xiZero (ρ : XiZero) : riemannZeta (ρ : ℂ) = 0 :=
  riemannZeta_eq_zero_of_riemannXi_eq_zero ρ.2

theorem riemannXi_ne_zero_of_riemannZeta_ne_zero {s : ℂ} (hs : 0 < s.re) (h : riemannZeta s ≠ 0) :
    riemannXi s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, riemannXi_one]
    norm_num
  · exact fun hx => h ((riemannXi_eq_zero_iff_riemannZeta_eq_zero hs h1).mp hx)

theorem riemannXi_eq_zero_of_riemannZeta_eq_zero {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (h : riemannZeta s = 0) : riemannXi s = 0 :=
  (riemannXi_eq_zero_iff_riemannZeta_eq_zero hs hs1).mpr h

/-- A point with positive real part is not a trivial zero. -/
theorem not_trivial_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
  rintro ⟨n, hn⟩
  rw [hn] at hs
  have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
  rw [this] at hs
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem xiZero_re_eq_half (hRH : RiemannHypothesis) (ρ : XiZero) : (ρ : ℂ).re = 1 / 2 :=
  hRH (ρ : ℂ) (riemannZeta_eq_zero_of_xiZero ρ) (not_trivial_zero_of_re_pos (xiZero_re_pos ρ))
    (xiZero_ne_one ρ)

theorem riemannZeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  intro h
  have h1 : s ≠ 1 := fun h1 => riemannZeta_ne_zero_of_one_le_re (s := s) (by rw [h1]; simp) h
  have := hRH s h (not_trivial_zero_of_re_pos (by linarith)) h1
  linarith

/-! ## Finiteness and summability (unconditional) -/

theorem summable_xiMult_div_norm_sq :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  have hs := summable_riemannXi_zeroMult_mul_norm_rpow_neg (σ := 2) one_lt_two
  refine hs.congr fun ρ => ?_
  simp only [xiMult, div_eq_mul_inv, Real.rpow_neg (norm_nonneg _), Real.rpow_two]

/-- Only finitely many nontrivial zeros in a disc. -/
theorem xiZero_finite_norm_le (R : ℝ) : {ρ : XiZero | ‖(ρ : ℂ)‖ ≤ R}.Finite := by
  have ht := summable_xiMult_div_norm_sq.tendsto_cofinite_zero
  have hpos : (0 : ℝ) < 1 / (|R| + 1) ^ 2 := by positivity
  have hev := (tendsto_order.1 ht).2 _ hpos
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun ρ hρ => ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hρ ⊢
  have hρ0 : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.2 (xiZero_ne_zero ρ)
  have hR : ‖(ρ : ℂ)‖ ≤ |R| + 1 := by linarith [le_abs_self R]
  have hm : (1 : ℝ) ≤ xiMult ρ := by exact_mod_cast xiMult_pos ρ
  have hsq : 0 < ‖(ρ : ℂ)‖ ^ 2 := pow_pos hρ0 2
  calc 1 / (|R| + 1) ^ 2 ≤ 1 / ‖(ρ : ℂ)‖ ^ 2 :=
        one_div_le_one_div_of_le hsq (pow_le_pow_left₀ hρ0.le hR 2)
    _ ≤ (xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2 := by
        rw [div_le_div_iff_of_pos_right hsq]; exact hm

theorem summable_xiMult_div_norm_sub_sq (s : ℂ) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2) := by
  have hg : Summable (fun ρ : XiZero => 4 * ((xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) :=
    summable_xiMult_div_norm_sq.mul_left 4
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin := xiZero_finite_norm_le (2 * ‖s‖)
  rw [Filter.eventually_cofinite]
  refine hfin.subset fun ρ hρ => ?_
  simp only [Set.mem_ofPred_eq] at hρ ⊢
  by_contra hlt
  have hlt' : 2 * ‖s‖ < ‖(ρ : ℂ)‖ := not_le.mp hlt
  apply hρ
  have hρ0 : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.2 (xiZero_ne_zero ρ)
  have h1 : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (ρ : ℂ)‖ := by
    have := norm_sub_norm_le (ρ : ℂ) s
    rw [norm_sub_rev] at this
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : (‖(ρ : ℂ)‖ / 2) ^ 2 ≤ ‖s - (ρ : ℂ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : 0 < (‖(ρ : ℂ)‖ / 2) ^ 2 := by positivity
  calc (xiMult ρ : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2 ≤ (xiMult ρ : ℝ) / (‖(ρ : ℂ)‖ / 2) ^ 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) h3 h2
    _ = 4 * ((xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by field_simp; ring

/-- Complex form: absolute convergence of `∑ m_ρ / (s - ρ)²`. -/
theorem summable_xiMult_div_sub_sq (s : ℂ) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℂ) / (s - (ρ : ℂ)) ^ 2) := by
  refine Summable.of_norm ?_
  refine (summable_xiMult_div_norm_sub_sq s).congr fun ρ => ?_
  simp

/-- The series defining `zeroSumRe s` converges absolutely (no RH needed). -/
theorem summable_xiMult_mul_inv_sub_re (s : ℂ) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * (1 / (s - (ρ : ℂ))).re) := by
  refine Summable.of_norm_bounded
    ((summable_xiMult_div_norm_sub_sq s).mul_left (|s.re| + 1)) fun ρ => ?_
  have hre : |(s - (ρ : ℂ)).re| ≤ |s.re| + 1 := by
    rw [Complex.sub_re, abs_le]
    have := xiZero_re_pos ρ
    have := xiZero_re_lt_one ρ
    have := le_abs_self s.re
    have := neg_abs_le s.re
    constructor <;> linarith
  have hsq : 0 ≤ ‖s - (ρ : ℂ)‖ ^ 2 := by positivity
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, Real.norm_eq_abs, abs_mul, abs_div,
    Nat.abs_cast, abs_of_nonneg hsq]
  calc (xiMult ρ : ℝ) * (|(s - (ρ : ℂ)).re| / ‖s - (ρ : ℂ)‖ ^ 2)
      ≤ (xiMult ρ : ℝ) * ((|s.re| + 1) / ‖s - (ρ : ℂ)‖ ^ 2) := by gcongr
    _ = (|s.re| + 1) * ((xiMult ρ : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2) := by ring

theorem hasSum_zeroSumRe (s : ℂ) :
    HasSum (fun ρ : XiZero => (xiMult ρ : ℝ) * (1 / (s - (ρ : ℂ))).re) (zeroSumRe s) :=
  (summable_xiMult_mul_inv_sub_re s).hasSum

/-- `∑ m_ρ Re (1/ρ)` converges absolutely (no RH needed). -/
theorem summable_xiMult_mul_inv_re :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * (1 / (ρ : ℂ)).re) := by
  refine (summable_xiMult_mul_inv_sub_re 0).neg.congr fun ρ => ?_
  rw [zero_sub, one_div, one_div, inv_neg, Complex.neg_re]
  ring

/-! ## Under RH -/

theorem xiZero_inv_sub_re (hRH : RiemannHypothesis) (s : ℂ) (ρ : XiZero) :
    (1 / (s - (ρ : ℂ))).re = (s.re - 1 / 2) / ‖s - (ρ : ℂ)‖ ^ 2 := by
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re, xiZero_re_eq_half hRH ρ]

theorem xiZero_inv_re (hRH : RiemannHypothesis) (ρ : XiZero) :
    (1 / (ρ : ℂ)).re = (1 / 2) / ‖(ρ : ℂ)‖ ^ 2 := by
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, xiZero_re_eq_half hRH ρ]

theorem norm_sub_xiZero_sq (hRH : RiemannHypothesis) (s : ℂ) (ρ : XiZero) :
    ‖s - (ρ : ℂ)‖ ^ 2 = (s.re - 1 / 2) ^ 2 + (s.im - (ρ : ℂ).im) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    xiZero_re_eq_half hRH ρ]
  ring

theorem sub_xiZero_ne_zero (hRH : RiemannHypothesis) {s : ℂ} (hs : s.re ≠ 1 / 2) (ρ : XiZero) :
    s - (ρ : ℂ) ≠ 0 := by
  intro h
  apply hs
  rw [sub_eq_zero.mp h, xiZero_re_eq_half hRH ρ]

/-- Moving to the right at fixed height increases the distance to every zero. -/
theorem norm_sub_xiZero_le_of_re_le (hRH : RiemannHypothesis) {s s' : ℂ} (ρ : XiZero)
    (him : s.im = s'.im) (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ s'.re) :
    ‖s - (ρ : ℂ)‖ ≤ ‖s' - (ρ : ℂ)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sub_xiZero_sq hRH, norm_sub_xiZero_sq hRH, him]
  nlinarith

theorem re_sub_half_le_norm_sub_xiZero (hRH : RiemannHypothesis) (s : ℂ) (ρ : XiZero) :
    s.re - 1 / 2 ≤ ‖s - (ρ : ℂ)‖ := by
  have h := Complex.abs_re_le_norm (s - (ρ : ℂ))
  rw [Complex.sub_re, xiZero_re_eq_half hRH ρ] at h
  exact (le_abs_self _).trans h

theorem zeroSumRe_eq (hRH : RiemannHypothesis) (s : ℂ) :
    zeroSumRe s = (s.re - 1 / 2) * ∑' ρ : XiZero, (xiMult ρ : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2 := by
  rw [zeroSumRe, ← tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  rw [xiZero_inv_sub_re hRH]
  ring

theorem zeroSumRe_nonneg (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    0 ≤ zeroSumRe s := by
  rw [zeroSumRe_eq hRH]
  exact mul_nonneg (by linarith) (tsum_nonneg fun ρ => by positivity)

/-! ## Derivative of `log |ζ|` along horizontal lines -/

theorem hasDerivAt_log_norm_riemannZeta (σ t : ℝ) (h1 : (σ : ℂ) + t * I ≠ 1)
    (h : riemannZeta ((σ : ℂ) + t * I) ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta ((u : ℂ) + t * I)‖)
      (logDeriv riemannZeta ((σ : ℂ) + t * I)).re σ := by
  have hζ : HasDerivAt riemannZeta (deriv riemannZeta ((σ : ℂ) + t * I)) ((σ : ℂ) + t * I) :=
    (differentiableAt_riemannZeta h1).hasDerivAt
  have hg : HasDerivAt (fun u : ℝ => riemannZeta ((u : ℂ) + t * I))
      (deriv riemannZeta ((σ : ℂ) + t * I)) σ :=
    (HasDerivAt.comp_add_const (σ : ℂ) (t * I) hζ).comp_ofReal
  have hn := hg.norm_sq
  have hne : ‖riemannZeta ((σ : ℂ) + t * I)‖ ≠ 0 := norm_ne_zero_iff.2 h
  have hpos : ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hl := (hn.log hpos).const_mul (1 / 2 : ℝ)
  refine (hl.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  · rw [logDeriv_apply, Complex.inner, Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  · simp only [Real.log_pow, Nat.cast_ofNat]
    ring

/-! ## Further helpers -/

theorem norm_cpow_sub_xiZero_le {x : ℝ} (hx : 0 < x) (s : ℂ) (ρ : XiZero) :
    ‖(x : ℂ) ^ ((ρ : ℂ) - s)‖ ≤ max 1 x * x ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, sub_eq_add_neg, Real.rpow_add hx]
  have h1 : x ^ (ρ : ℂ).re ≤ max 1 x := by
    rcases le_total 1 x with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le h (xiZero_re_lt_one ρ).le).trans
        (by rw [Real.rpow_one]; exact le_max_right _ _)
    · exact (Real.rpow_le_one hx.le h (xiZero_re_pos ρ).le).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.le _)

/-- Under RH, `|x^(ρ - s)| = x^(1/2 - Re s)`. -/
theorem norm_cpow_xiZero_sub (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) (s : ℂ) (ρ : XiZero) :
    ‖(x : ℂ) ^ ((ρ : ℂ) - s)‖ = x ^ (1 / 2 - s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, xiZero_re_eq_half hRH ρ]

/-- Absolute convergence of the zero sum in the explicit formula (no RH needed). -/
theorem summable_xiMult_mul_cpow_div_sub_sq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    Summable (fun ρ : XiZero =>
      (xiMult ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - s) / ((ρ : ℂ) - s) ^ 2) := by
  refine Summable.of_norm_bounded
    ((summable_xiMult_div_norm_sub_sq s).mul_left (max 1 x * x ^ (-s.re))) fun ρ => ?_
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_sub_rev (ρ : ℂ) s]
  have h := norm_cpow_sub_xiZero_le hx s ρ
  have hsq : 0 ≤ ‖s - (ρ : ℂ)‖ ^ 2 := by positivity
  calc (xiMult ρ : ℝ) * ‖(x : ℂ) ^ ((ρ : ℂ) - s)‖ / ‖s - (ρ : ℂ)‖ ^ 2
      ≤ (xiMult ρ : ℝ) * (max 1 x * x ^ (-s.re)) / ‖s - (ρ : ℂ)‖ ^ 2 := by gcongr
    _ = max 1 x * x ^ (-s.re) * ((xiMult ρ : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2) := by ring

/-- Under RH, `∑ m_ρ / |s - ρ|²` decreases when `s` moves to the right at fixed height. -/
theorem tsum_xiMult_div_norm_sub_sq_le (hRH : RiemannHypothesis) {s s' : ℂ} (him : s.im = s'.im)
    (h1 : 1 / 2 < s.re) (h2 : s.re ≤ s'.re) :
    ∑' ρ : XiZero, (xiMult ρ : ℝ) / ‖s' - (ρ : ℂ)‖ ^ 2
      ≤ ∑' ρ : XiZero, (xiMult ρ : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2 := by
  refine Summable.tsum_le_tsum (fun ρ => ?_) (summable_xiMult_div_norm_sub_sq s')
    (summable_xiMult_div_norm_sub_sq s)
  have h0 : 0 < ‖s - (ρ : ℂ)‖ := norm_pos_iff.2 (sub_xiZero_ne_zero hRH h1.ne' ρ)
  have hle := norm_sub_xiZero_le_of_re_le hRH ρ him h1.le h2
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos h0 2) (pow_le_pow_left₀ h0.le hle 2)

/-- Under RH, for `1/2 ≤ σ ≤ σ'` at the same height:
`F(σ + it) ≥ ((σ - 1/2) / (σ' - 1/2)) F(σ' + it)`, in cross-multiplied form. -/
theorem zeroSumRe_mul_le (hRH : RiemannHypothesis) {s s' : ℂ} (him : s.im = s'.im)
    (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ s'.re) :
    (s.re - 1 / 2) * zeroSumRe s' ≤ (s'.re - 1 / 2) * zeroSumRe s := by
  rcases h1.eq_or_lt with h | h
  · rw [zeroSumRe_eq hRH s, ← h]
    simp
  · rw [zeroSumRe_eq hRH s, zeroSumRe_eq hRH s']
    have ht := tsum_xiMult_div_norm_sub_sq_le hRH him h h2
    have ha : 0 ≤ (s.re - 1 / 2) * (s'.re - 1 / 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left ht ha]

/-- Under RH, `∑ m_ρ / |s - ρ|² = F(s) / (σ - 1/2)` to the right of the critical line. -/
theorem tsum_xiMult_div_norm_sub_sq_eq (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∑' ρ : XiZero, (xiMult ρ : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2 = zeroSumRe s / (s.re - 1 / 2) := by
  have h : s.re - 1 / 2 ≠ 0 := by linarith
  rw [zeroSumRe_eq hRH s, mul_div_cancel_left₀ _ h]

#print axioms summable_xiMult_div_norm_sub_sq
#print axioms summable_xiMult_mul_inv_re
#print axioms norm_sub_xiZero_le_of_re_le
#print axioms zeroSumRe_nonneg
#print axioms hasDerivAt_log_norm_riemannZeta
#print axioms summable_xiMult_mul_cpow_div_sub_sq
#print axioms zeroSumRe_mul_le
#print axioms tsum_xiMult_div_norm_sub_sq_eq

end ZetaMoments
