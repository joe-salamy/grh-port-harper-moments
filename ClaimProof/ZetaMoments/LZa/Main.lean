/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.LZa.Step1
public import ClaimProof.ZetaMoments.LZa.Step2

@[expose] public section

/-!
# LZa: Soundararajan's Proposition (`LogZetaUpperBound`) from RH, (M'), (A), (B)
-/

namespace ZetaMoments.LZa

open Complex ZetaMoments

private lemma final_alg (Y Z R D F a l e E lt lT CA c2 Labs : ℝ) (ha : 0 < a) (haL : a ≤ Labs)
    (hl : c2 ≤ l) (hc2 : 0 < c2) (hF : 0 ≤ F) (he : e ≤ a + a ^ 2 / 2) (hE : E ≤ 2)
    (hlt : lt ≤ lT + c2)
    (H1 : Y ≤ Z + (1 / 2 * lt + CA) * (a / l) - F * (a / l) / 2)
    (H2 : Z ≤ R - D / l + e * (F / (a / l)) / l ^ 2 + E / l ^ 2)
    (H3 : -D ≤ 1 / 2 * lt + CA - F) :
    Y ≤ R + (1 + a) / 2 * (lT / l) + (|CA| * (1 + Labs) + 2 / c2 + (1 + Labs) / 2 * c2) / l := by
  have hl0 : 0 < l := lt_of_lt_of_le hc2 hl
  have hlne : l ≠ 0 := hl0.ne'
  have hane : a ≠ 0 := ha.ne'
  have hc2ne : c2 ≠ 0 := hc2.ne'
  have hi : 0 < l⁻¹ := inv_pos.2 hl0
  have hic : l⁻¹ ≤ c2⁻¹ := inv_anti₀ hc2 hl
  have h2 : e * (F / (a / l)) / l ^ 2 = e / a * F * l⁻¹ := by
    field_simp
  have hea : e / a ≤ 1 + a / 2 := by
    rw [div_le_iff₀ ha]; nlinarith [he]
  have f1 : -D * l⁻¹ ≤ (1 / 2 * lt + CA - F) * l⁻¹ := mul_le_mul_of_nonneg_right H3 hi.le
  have f2 : e / a * F * l⁻¹ ≤ (1 + a / 2) * F * l⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hea hF) hi.le
  have f3 : E * l⁻¹ * l⁻¹ ≤ 2 * c2⁻¹ * l⁻¹ :=
    calc E * l⁻¹ * l⁻¹ ≤ 2 * l⁻¹ * l⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hi.le) hi.le
      _ ≤ 2 * c2⁻¹ * l⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hic (by norm_num)) hi.le
  have f4 : (1 + a) * (1 / 2 * lt) * l⁻¹ ≤ (1 + a) * (1 / 2 * (lT + c2)) * l⁻¹ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : 1 / 2 * lt ≤ 1 / 2 * (lT + c2))
        (by linarith : 0 ≤ 1 + a)) hi.le
  have f5 : (1 + a) * CA * l⁻¹ ≤ (1 + Labs) * |CA| * l⁻¹ := by
    refine mul_le_mul_of_nonneg_right ?_ hi.le
    calc (1 + a) * CA ≤ (1 + a) * |CA| :=
          mul_le_mul_of_nonneg_left (le_abs_self CA) (by linarith)
      _ ≤ (1 + Labs) * |CA| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg CA)
  have f6 : (1 + a) * (1 / 2 * c2) * l⁻¹ ≤ (1 + Labs) * (1 / 2 * c2) * l⁻¹ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 1 + a ≤ 1 + Labs)
        (by linarith : 0 ≤ 1 / 2 * c2)) hi.le
  rw [h2] at H2
  have g1 : Z + (1 / 2 * lt + CA) * (a / l) - F * (a / l) / 2
      = Z + a * (1 / 2 * lt) * l⁻¹ + a * CA * l⁻¹ - a / 2 * F * l⁻¹ := by ring
  have g2 : R - D / l + e / a * F * l⁻¹ + E / l ^ 2
      = R + -D * l⁻¹ + e / a * F * l⁻¹ + E * l⁻¹ * l⁻¹ := by ring
  have g3 : R + (1 + a) / 2 * (lT / l) + (|CA| * (1 + Labs) + 2 / c2 + (1 + Labs) / 2 * c2) / l
      = R + (1 + a) * (1 / 2 * lT) * l⁻¹ + (1 + Labs) * |CA| * l⁻¹ + 2 * c2⁻¹ * l⁻¹
        + (1 + Labs) * (1 / 2 * c2) * l⁻¹ := by ring
  rw [g1] at H1
  rw [g2] at H2
  rw [g3]
  have f4' : (1 + a) * (1 / 2 * lt) * l⁻¹
      = (1 / 2 * lt) * l⁻¹ + a * (1 / 2 * lt) * l⁻¹ := by ring
  have f4'' : (1 + a) * (1 / 2 * (lT + c2)) * l⁻¹
      = (1 + a) * (1 / 2 * lT) * l⁻¹ + (1 + a) * (1 / 2 * c2) * l⁻¹ := by ring
  have f5' : (1 + a) * CA * l⁻¹ = CA * l⁻¹ + a * CA * l⁻¹ := by ring
  have f1' : (1 / 2 * lt + CA - F) * l⁻¹ = (1 / 2 * lt) * l⁻¹ + CA * l⁻¹ - F * l⁻¹ := by ring
  have f2' : (1 + a / 2) * F * l⁻¹ = F * l⁻¹ + a / 2 * F * l⁻¹ := by ring
  linarith

/-- **Soundararajan's Proposition.** -/
theorem logZetaUpperBound (hRH : RiemannHypothesis) (hDD : ZetaMoments.LogDerivDeriv)
    (hOS : ZetaMoments.OneSidedBound) (hEF : ZetaMoments.ExplicitFormula) :
    ZetaMoments.LogZetaUpperBound := by
  intro L
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨CA, hCA⟩ := hOS (1 / 2 + |L| / Real.log 2)
  refine ⟨|CA| * (1 + |L|) + 2 / Real.log 2 + (1 + |L|) / 2 * Real.log 2, 1, ?_⟩
  intro T t x lam hT hTt htT hx hxT hlam hlamL hexp
  have hT0 : 0 < T := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx : 0 < Real.log x := lt_of_lt_of_le hlog2 hlx2
  have hlxne : Real.log x ≠ 0 := hlx.ne'
  by_cases hz : riemannZeta (1 / 2 + t * I) = 0
  · rw [hz, norm_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < ‖riemannZeta (1 / 2 + t * I)‖ := norm_pos_iff.2 hz
  refine (Real.log_le_iff_le_exp hpos).1 ?_
  have hpt : pt t (1 / 2) = 1 / 2 + t * I := by simp [pt]
  have hq : 0 < lam / Real.log x := div_pos hlam hlx
  have hσ₀ : (1 / 2 : ℝ) < 1 / 2 + lam / Real.log x := by linarith
  have hσmax : 1 / 2 + lam / Real.log x ≤ 1 / 2 + |L| / Real.log 2 := by
    have h1 : lam / Real.log x ≤ lam / Real.log 2 :=
      div_le_div_of_nonneg_left hlam.le hlog2 hlx2
    have h2 : lam / Real.log 2 ≤ |L| / Real.log 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hlamL.trans (le_abs_self L)) (inv_nonneg.2 hlog2.le)
    linarith
  have hζ₀ : riemannZeta (pt t (1 / 2 + lam / Real.log x)) ≠ 0 :=
    riemannZeta_ne_zero_of_half_lt_re hRH (by rw [pt_re]; exact hσ₀)
  have H1 := step1 hRH hCA ht1 hσ₀ hσmax (by rw [hpt]; exact hz)
  have H2 := step2 hRH hDD hEF (x := x) ht1 hx hσ₀
  have H3 := hCA (pt t (1 / 2 + lam / Real.log x)) (by rw [pt_re]; exact hσ₀.le)
    (by rw [pt_re]; exact hσmax) (by rw [pt_im, abs_of_pos ht0]; exact ht1) hζ₀
  rw [pt_im, abs_of_pos ht0] at H3
  have ed : (1 / 2 + lam / Real.log x - 1 / 2 : ℝ) = lam / Real.log x := by ring
  have hexpo : x ^ (1 / 2 - (1 / 2 + lam / Real.log x)) = Real.exp (-lam) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    field_simp
    ring
  rw [hpt, ed] at H1
  rw [ed, hexpo] at H2
  -- the error term
  have hE : x ^ (1 - (1 / 2 + lam / Real.log x)) / t ^ 2 + x ^ (0 - (1 / 2 + lam / Real.log x))
      ≤ 2 := by
    have hTsq : (T ^ 2) ^ ((1 : ℝ) / 2) = T := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hT0.le]
    have h1 : x ^ (1 - (1 / 2 + lam / Real.log x)) ≤ x ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : x ^ ((1 : ℝ) / 2) ≤ T := by
      rw [← hTsq]
      exact Real.rpow_le_rpow hx0.le hxT (by norm_num)
    have h3 : t ≤ t ^ 2 := by nlinarith
    have h4 : x ^ (1 - (1 / 2 + lam / Real.log x)) / t ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos ht0 2)]
      linarith
    have h5 : x ^ (0 - (1 / 2 + lam / Real.log x)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    linarith
  have hF : 0 ≤ zeroSumRe (pt t (1 / 2 + lam / Real.log x)) :=
    zeroSumRe_nonneg hRH (by rw [pt_re]; exact hσ₀.le)
  have hlt : Real.log t ≤ Real.log T + Real.log 2 := by
    have h := Real.log_le_log ht0 htT
    rw [Real.log_mul (by norm_num) hT0.ne'] at h
    linarith
  exact final_alg _ _ _ _ _ lam (Real.log x) _ _ _ _ CA (Real.log 2) |L| hlam
    (hlamL.trans (le_abs_self L)) hlx2 hlog2 hF hexp hE hlt H1 H2 H3

end ZetaMoments.LZa

#print axioms ZetaMoments.LZa.logZetaUpperBound
