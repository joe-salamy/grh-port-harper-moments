/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.LZa.Limits
public import ClaimProof.ZetaMoments.ZeroBasics

@[expose] public section

/-!
# LZa, Step 2: from `σ₀` to `+∞`
`Φ(u) = log|ζ(u+it)| - Re soundPoly + Re ζ'/ζ / log x - x^{1/2-u} S / log² x - (x^{1-u}/t² + x^{-u}) / log² x`
is nondecreasing on `[σ₀, ∞)` and tends to `0`.
-/

namespace ZetaMoments.LZa

open Complex Filter Topology ArithmeticFunction ZetaMoments

/-- `G_s(x) = ∑_{n ≤ x} Λ(n) n^{-s} log (x/n)`, the left side of the explicit formula. -/
noncomputable def gSum (x : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x / n) : ℂ)

private lemma alg1 (c L a X N : ℂ) (hL : L ≠ 0) :
    c / L * (a / X) * (N * L * -1) = -(c * N * a) / X := by
  calc c / L * (a / X) * (N * L * -1) = -(c * N * a) / X * (L / L) := by ring
    _ = -(c * N * a) / X := by rw [div_self hL, mul_one]

lemma hasDerivAt_soundPoly (x : ℝ) (s : ℂ) :
    HasDerivAt (fun w : ℂ => soundPoly x w) (-(gSum x s) / (Real.log x : ℂ)) s := by
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, HasDerivAt
      (fun w : ℂ => (Λ n : ℂ) / ((n : ℂ) ^ w * (Real.log n : ℂ)) *
        ((Real.log (x / n) / Real.log x : ℝ) : ℂ))
      (-((Λ n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x / n) : ℂ)) / (Real.log x : ℂ)) s := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    rcases hn1.eq_or_lt with h | h
    · have e1 : (Λ n : ℂ) = 0 := by rw [← h]; simp
      simp only [e1, zero_div, zero_mul, neg_zero]
      exact hasDerivAt_const _ _
    · have hn0 : (n : ℂ) ≠ 0 := by
        have : n ≠ 0 := by omega
        exact_mod_cast this
      have hlog : (Real.log n : ℂ) ≠ 0 := by
        have h1n : (1 : ℝ) < n := by exact_mod_cast h
        have : Real.log n ≠ 0 := (Real.log_pos h1n).ne'
        exact_mod_cast this
      have h1 : HasDerivAt (fun w : ℂ => (n : ℂ) ^ (-w))
          ((n : ℂ) ^ (-s) * Complex.log n * (-1)) s :=
        (hasDerivAt_neg' s).const_cpow (Or.inl hn0)
      have h2 := h1.const_mul
        ((Λ n : ℂ) / (Real.log n : ℂ) * ((Real.log (x / n) / Real.log x : ℝ) : ℂ))
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      · rw [← Complex.natCast_log, Complex.ofReal_div]
        exact alg1 _ _ _ _ _ hlog
      · simp only [Complex.cpow_neg]
        ring
  have h := HasDerivAt.fun_sum hterm
  refine h.congr_deriv ?_
  simp only [gSum, neg_div, Finset.sum_div, Finset.sum_neg_distrib]

/-- The zero sum of the explicit formula is `≤ x^{1/2-u} F(s₀)/(σ₀-1/2)` for `u ≥ σ₀` (RH). -/
lemma norm_zeroSum_le (hRH : RiemannHypothesis) {x t u σ₀ : ℝ} (hx : 0 < x) (hσ₀ : 1 / 2 < σ₀)
    (hu : σ₀ ≤ u) :
    ‖∑' ρ : XiZero, (xiMult ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - pt t u) / ((ρ : ℂ) - pt t u) ^ 2‖
      ≤ x ^ (1 / 2 - u) * (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) := by
  have hsum : HasSum (fun ρ : XiZero =>
      x ^ (1 / 2 - u) * ((xiMult ρ : ℝ) / ‖pt t σ₀ - (ρ : ℂ)‖ ^ 2))
      (x ^ (1 / 2 - u) * (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2))) := by
    have h := (summable_xiMult_div_norm_sub_sq (pt t σ₀)).hasSum
    rw [tsum_xiMult_div_norm_sub_sq_eq hRH (s := pt t σ₀) (by rw [pt_re]; exact hσ₀), pt_re] at h
    exact h.mul_left _
  refine tsum_of_norm_bounded hsum fun ρ => ?_
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_cpow_xiZero_sub hRH hx, pt_re,
    norm_sub_rev (ρ : ℂ) (pt t u)]
  have h0 : 0 < ‖pt t σ₀ - (ρ : ℂ)‖ :=
    norm_pos_iff.2 (sub_xiZero_ne_zero hRH (by rw [pt_re]; exact hσ₀.ne') ρ)
  have hle : ‖pt t σ₀ - (ρ : ℂ)‖ ≤ ‖pt t u - (ρ : ℂ)‖ :=
    norm_sub_xiZero_le_of_re_le hRH ρ (by rw [pt_im, pt_im]) (by rw [pt_re]; exact hσ₀.le)
      (by rw [pt_re, pt_re]; exact hu)
  have hxp : 0 ≤ x ^ (1 / 2 - u) := (Real.rpow_pos_of_pos hx _).le
  calc (xiMult ρ : ℝ) * x ^ (1 / 2 - u) / ‖pt t u - (ρ : ℂ)‖ ^ 2
      ≤ (xiMult ρ : ℝ) * x ^ (1 / 2 - u) / ‖pt t σ₀ - (ρ : ℂ)‖ ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hxp) (pow_pos h0 2)
          (pow_le_pow_left₀ h0.le hle 2)
    _ = x ^ (1 / 2 - u) * ((xiMult ρ : ℝ) / ‖pt t σ₀ - (ρ : ℂ)‖ ^ 2) := by ring

/-- The pole term. -/
lemma norm_pole_le {x t u : ℝ} (hx : 0 < x) (ht : 1 ≤ t) :
    ‖(x : ℂ) ^ (1 - pt t u) / (1 - pt t u) ^ 2‖ ≤ x ^ (1 - u) / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : (1 - pt t u).re = 1 - u := by rw [Complex.sub_re, pt_re, Complex.one_re]
  have him : |(1 - pt t u).im| = t := by
    rw [Complex.sub_im, pt_im, Complex.one_im, zero_sub, abs_neg, abs_of_pos ht0]
  have hle : t ≤ ‖1 - pt t u‖ := by
    have := Complex.abs_im_le_norm (1 - pt t u)
    rw [him] at this
    exact this
  rw [hre]
  exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hx _).le (pow_pos ht0 2)
    (pow_le_pow_left₀ ht0.le hle 2)

/-- The trivial-zero sum. -/
lemma norm_trivSum_le {x t u : ℝ} (hx : 2 ≤ x) (ht : 1 ≤ t) :
    ‖∑' k : ℕ, (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - pt t u) / (2 * ((k : ℂ) + 1) + pt t u) ^ 2‖
      ≤ x ^ (0 - u) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hsum : HasSum (fun k : ℕ => x ^ (0 - u) * (1 / 2) * ((1 : ℝ) / 2) ^ k) (x ^ (0 - u)) := by
    have h := hasSum_geometric_two.mul_left (x ^ (0 - u) * (1 / 2))
    have e : x ^ (0 - u) * (1 / 2) * 2 = x ^ (0 - u) := by ring
    rw [e] at h
    exact h
  refine tsum_of_norm_bounded hsum fun k => ?_
  have e2 : (2 * ((k : ℂ) + 1)) = (((2 * (k + 1) : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0, e2]
  have hre : (-(((2 * (k + 1) : ℕ) : ℝ) : ℂ) - pt t u).re = (0 - u) + -((2 * (k + 1) : ℕ) : ℝ) := by
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, pt_re]; ring
  have him : |((((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u).im| = t := by
    rw [Complex.add_im, Complex.ofReal_im, pt_im, zero_add, abs_of_pos ht0]
  have hle : 1 ≤ ‖(((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u‖ := by
    have := Complex.abs_im_le_norm ((((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u)
    rw [him] at this
    linarith
  have hden : 1 ≤ ‖(((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u‖ ^ 2 := one_le_pow₀ hle
  rw [hre]
  have hnum : x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) ≤ x ^ (0 - u) * (1 / 2) * ((1 : ℝ) / 2) ^ k := by
    rw [Real.rpow_add hx0, Real.rpow_neg hx0.le ((2 * (k + 1) : ℕ) : ℝ), Real.rpow_natCast,
      mul_assoc (x ^ (0 - u))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx0 _).le
    have h2 : (2 : ℝ) ^ (k + 1) ≤ x ^ (2 * (k + 1)) := by
      calc (2 : ℝ) ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hx _
        _ ≤ x ^ (2 * (k + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
    have e3 : ((2 : ℝ) ^ (k + 1))⁻¹ = 1 / 2 * ((1 : ℝ) / 2) ^ k := by
      have e4 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      rw [e4, mul_inv, one_div, inv_pow]
    calc (x ^ (2 * (k + 1)))⁻¹ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ := inv_anti₀ (by positivity) h2
      _ = 1 / 2 * ((1 : ℝ) / 2) ^ k := e3
  calc x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) / ‖(((2 * (k + 1) : ℕ) : ℝ) : ℂ) + pt t u‖ ^ 2
      ≤ x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) / 1 :=
        div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hx0 _).le one_pos hden
    _ = x ^ ((0 - u) + -((2 * (k + 1) : ℕ) : ℝ)) := div_one _
    _ ≤ x ^ (0 - u) * (1 / 2) * ((1 : ℝ) / 2) ^ k := hnum

private lemma re_identity (G L D Z P E : ℂ) (r : ℝ) (h : G = -L * (r : ℂ) - D - Z + P - E) :
    G.re = -L.re * r - D.re - Z.re + P.re - E.re := by
  subst h
  simp only [Complex.sub_re, Complex.add_re, Complex.re_mul_ofReal, Complex.neg_re]

private lemma phi_alg (A Gre Dre Zre Pre Ere X1 X2 X3 S Lx T2 : ℝ) (hL : 0 < Lx) (hT : T2 ≠ 0)
    (hG : Gre = -A * Lx - Dre - Zre + Pre - Ere) (hZ : |Zre| ≤ X1 * S) (hP : |Pre| ≤ X2 / T2)
    (hE : |Ere| ≤ X3) :
    0 ≤ A - (-Gre / Lx) + Dre / Lx - (-Lx * X1) * S / Lx ^ 2
      - ((-Lx * X2) / T2 + (-Lx * X3)) / Lx ^ 2 := by
  have hLne : Lx ≠ 0 := hL.ne'
  have e : A - (-Gre / Lx) + Dre / Lx - (-Lx * X1) * S / Lx ^ 2
      - ((-Lx * X2) / T2 + (-Lx * X3)) / Lx ^ 2
      = (-Zre + Pre - Ere + X1 * S + X2 / T2 + X3) / Lx := by
    rw [hG]
    field_simp
    ring
  rw [e]
  refine div_nonneg ?_ hL.le
  linarith [le_abs_self Zre, neg_abs_le Pre, le_abs_self Ere]

/-- The auxiliary function `Φ` of Step 2. -/
noncomputable def Phi (t x S : ℝ) (u : ℝ) : ℝ :=
  Real.log ‖riemannZeta (pt t u)‖ - (soundPoly x (pt t u)).re
    + (logDeriv riemannZeta (pt t u)).re / Real.log x
    - x ^ (1 / 2 - u) * S / Real.log x ^ 2
    - (x ^ (1 - u) / t ^ 2 + x ^ (0 - u)) / Real.log x ^ 2

/-- The derivative of `Φ`. -/
noncomputable def PhiD (t x S : ℝ) (u : ℝ) : ℝ :=
  (logDeriv riemannZeta (pt t u)).re - (-(gSum x (pt t u)).re / Real.log x)
    + (deriv (logDeriv riemannZeta) (pt t u)).re / Real.log x
    - (-(Real.log x) * x ^ (1 / 2 - u)) * S / Real.log x ^ 2
    - ((-(Real.log x) * x ^ (1 - u)) / t ^ 2 + (-(Real.log x) * x ^ (0 - u))) / Real.log x ^ 2

lemma hasDerivAt_Phi (hRH : RiemannHypothesis) (hDD : LogDerivDeriv) {t x : ℝ} (S : ℝ)
    (ht0 : t ≠ 0) (hx0 : 0 < x) {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt (Phi t x S) (PhiD t x S u) u := by
  have hζ : riemannZeta (pt t u) ≠ 0 :=
    riemannZeta_ne_zero_of_half_lt_re hRH (by rw [pt_re]; exact hu)
  have h1 : HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta (pt t u)‖)
      (logDeriv riemannZeta (pt t u)).re u :=
    hasDerivAt_log_norm_riemannZeta u t (pt_ne_one ht0 u) hζ
  have h2 : HasDerivAt (fun v : ℝ => (soundPoly x (pt t v)).re)
      (-(gSum x (pt t u)).re / Real.log x) u :=
    (hasDerivAt_re_comp_pt (hasDerivAt_soundPoly x (pt t u))).congr_deriv
      (by rw [Complex.div_ofReal_re, Complex.neg_re])
  have hDDu := hDD (pt t u) (by rw [pt_re]; linarith) (pt_ne_one ht0 u) hζ
  have h3 : HasDerivAt (fun v : ℝ => (logDeriv riemannZeta (pt t v)).re / Real.log x)
      ((deriv (logDeriv riemannZeta) (pt t u)).re / Real.log x) u :=
    (hasDerivAt_re_comp_pt hDDu.1.hasDerivAt).div_const _
  have h4 : HasDerivAt (fun v : ℝ => x ^ (1 / 2 - v) * S / Real.log x ^ 2)
      ((-(Real.log x) * x ^ (1 / 2 - u)) * S / Real.log x ^ 2) u :=
    ((hasDerivAt_rpow_const_sub hx0 (1 / 2) u).mul_const S).div_const _
  have h5 : HasDerivAt (fun v : ℝ => (x ^ (1 - v) / t ^ 2 + x ^ (0 - v)) / Real.log x ^ 2)
      (((-(Real.log x) * x ^ (1 - u)) / t ^ 2 + (-(Real.log x) * x ^ (0 - u)))
        / Real.log x ^ 2) u :=
    (((hasDerivAt_rpow_const_sub hx0 1 u).div_const (t ^ 2)).add
      (hasDerivAt_rpow_const_sub hx0 0 u)).div_const _
  have h12 : HasDerivAt (fun v : ℝ => Real.log ‖riemannZeta (pt t v)‖ - (soundPoly x (pt t v)).re)
      ((logDeriv riemannZeta (pt t u)).re - (-(gSum x (pt t u)).re / Real.log x)) u := h1.sub h2
  have h123 : HasDerivAt (fun v : ℝ => Real.log ‖riemannZeta (pt t v)‖ - (soundPoly x (pt t v)).re
        + (logDeriv riemannZeta (pt t v)).re / Real.log x)
      ((logDeriv riemannZeta (pt t u)).re - (-(gSum x (pt t u)).re / Real.log x)
        + (deriv (logDeriv riemannZeta) (pt t u)).re / Real.log x) u := h12.add h3
  have h1234 : HasDerivAt (fun v : ℝ => Real.log ‖riemannZeta (pt t v)‖ - (soundPoly x (pt t v)).re
        + (logDeriv riemannZeta (pt t v)).re / Real.log x
        - x ^ (1 / 2 - v) * S / Real.log x ^ 2)
      ((logDeriv riemannZeta (pt t u)).re - (-(gSum x (pt t u)).re / Real.log x)
        + (deriv (logDeriv riemannZeta) (pt t u)).re / Real.log x
        - (-(Real.log x) * x ^ (1 / 2 - u)) * S / Real.log x ^ 2) u := h123.sub h4
  exact h1234.sub h5

lemma PhiD_nonneg (hRH : RiemannHypothesis) (hEF : ExplicitFormula) {t x σ₀ u : ℝ}
    (ht : 1 ≤ t) (hx : 2 ≤ x) (hσ₀ : 1 / 2 < σ₀) (hu : σ₀ ≤ u) :
    0 ≤ PhiD t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) u := by
  have ht0 : t ≠ 0 := by linarith
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hζ : riemannZeta (pt t u) ≠ 0 :=
    riemannZeta_ne_zero_of_half_lt_re hRH (by rw [pt_re]; linarith)
  obtain ⟨-, -, heq⟩ := hEF x (pt t u) (by linarith) (by rw [pt_re]; linarith)
    (pt_ne_one ht0 u) hζ
  have hG : (gSum x (pt t u)).re = _ := re_identity _ _ _ _ _ _ _ heq
  have hZ := (Complex.abs_re_le_norm _).trans (norm_zeroSum_le hRH (t := t) hx0 hσ₀ hu)
  have hP := (Complex.abs_re_le_norm _).trans (norm_pole_le (u := u) hx0 ht)
  have hE := (Complex.abs_re_le_norm _).trans (norm_trivSum_le (u := u) hx ht)
  exact phi_alg (logDeriv riemannZeta (pt t u)).re (gSum x (pt t u)).re
    (deriv (logDeriv riemannZeta) (pt t u)).re _ _ _ (x ^ (1 / 2 - u)) (x ^ (1 - u))
    (x ^ (0 - u)) (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) (Real.log x) (t ^ 2) hlx
    (pow_ne_zero 2 ht0) hG hZ hP hE

lemma tendsto_Phi {x : ℝ} (hx1 : 1 < x) (t S : ℝ) : Tendsto (Phi t x S) atTop (𝓝 0) := by
  have e0 : ∀ a b c : ℝ, (0 - 0 + 0 / a - 0 * b / a ^ 2 - (0 / c + 0) / a ^ 2 : ℝ) = 0 := by
    intro a b c; simp
  have l1 := tendsto_log_norm_zeta_pt t
  have l2 := tendsto_re_zero (tendsto_soundPoly_pt x t)
  have l3 := (tendsto_re_zero (tendsto_logDeriv_zeta_pt t)).div_const (Real.log x)
  have l4 := ((tendsto_rpow_const_sub hx1 (1 / 2)).mul_const S).div_const (Real.log x ^ 2)
  have l5 := (((tendsto_rpow_const_sub hx1 1).div_const (t ^ 2)).add
    (tendsto_rpow_const_sub hx1 0)).div_const (Real.log x ^ 2)
  have h := (((l1.sub l2).add l3).sub l4).sub l5
  rw [e0] at h
  exact h

theorem step2 (hRH : RiemannHypothesis) (hDD : LogDerivDeriv) (hEF : ExplicitFormula)
    {t x σ₀ : ℝ} (ht : 1 ≤ t) (hx : 2 ≤ x) (hσ₀ : 1 / 2 < σ₀) :
    Real.log ‖riemannZeta (pt t σ₀)‖ ≤ (soundPoly x (pt t σ₀)).re
      - (logDeriv riemannZeta (pt t σ₀)).re / Real.log x
      + x ^ (1 / 2 - σ₀) * (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) / Real.log x ^ 2
      + (x ^ (1 - σ₀) / t ^ 2 + x ^ (0 - σ₀)) / Real.log x ^ 2 := by
  have ht0 : t ≠ 0 := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hmono : ∀ b : ℝ, σ₀ ≤ b →
      Phi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) σ₀
        ≤ Phi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) b := fun b hb =>
    le_of_hasDerivAt_nonneg (f := Phi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)))
      (f' := PhiD t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2))) hb
      (fun u hu => hasDerivAt_Phi hRH hDD _ ht0 hx0 (lt_of_lt_of_le hσ₀ hu.1))
      (fun u hu => PhiD_nonneg hRH hEF ht hx hσ₀ hu.1)
  have hfinal : Phi t x (zeroSumRe (pt t σ₀) / (σ₀ - 1 / 2)) σ₀ ≤ 0 :=
    ge_of_tendsto (tendsto_Phi hx1 t _) ((eventually_ge_atTop σ₀).mono fun b hb => hmono b hb)
  unfold Phi at hfinal
  linarith [hfinal]

end ZetaMoments.LZa
