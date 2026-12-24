/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# DDa: auxiliary facts for the termwise differentiation of the partial fraction expansion
-/

namespace ZetaMoments.DDa

open Complex ZetaMoments.TK ZetaMoments

theorem xiZero_ne_zero (ρ : XiZero) : (ρ : ℂ) ≠ 0 := fun h => by
  have := ρ.2
  rw [h] at this
  exact riemannXi_zero_ne_zero this

theorem zeta_eq_zero_of_xi {ρ : ℂ} (hρ : riemannXi ρ = 0) : riemannZeta ρ = 0 :=
  riemannZeta_eq_zero_of_riemannXi_eq_zero hρ

theorem summable_mult_div_sq :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  have hs := summable_riemannXi_zeroMult_mul_norm_rpow_neg (σ := 2) one_lt_two
  refine hs.congr fun ρ => ?_
  simp only [xiMult, div_eq_mul_inv, Real.rpow_neg (norm_nonneg _), Real.rpow_two]

theorem exists_ball {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball s (2 * r), 0 < w.re ∧ w ≠ 1 ∧ riemannZeta w ≠ 0 := by
  have h1 : ∀ᶠ w in nhds s, 0 < w.re := continuous_re.continuousAt.eventually (lt_mem_nhds hs)
  have h2 : ∀ᶠ w in nhds s, w ≠ 1 := eventually_ne_nhds hs1
  have h3 : ∀ᶠ w in nhds s, riemannZeta w ≠ 0 :=
    (differentiableAt_riemannZeta hs1).continuousAt.eventually_ne hζ
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and h3))
  refine ⟨ε / 2, by positivity, fun w hw => h w ?_⟩
  have : 2 * (ε / 2) = ε := by ring
  rwa [this] at hw

theorem norm_zeroTerm_le {w ρ : ℂ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hw : ‖w‖ ≤ R)
    (hρ : ρ ≠ 0) (hd : r ≤ ‖w - ρ‖) :
    ‖1 / (w - ρ) + 1 / ρ‖ ≤ 2 * R ^ 2 / r / ‖ρ‖ ^ 2 := by
  have hdpos : 0 < ‖w - ρ‖ := hr.trans_le hd
  have hwρ : w - ρ ≠ 0 := norm_pos_iff.1 hdpos
  have hρpos : 0 < ‖ρ‖ := norm_pos_iff.2 hρ
  have hR : 0 < R := hr.trans_le hrR
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have key : r * ‖ρ‖ ≤ 2 * R * ‖w - ρ‖ := by
    have htri : ‖ρ‖ ≤ ‖w‖ + ‖w - ρ‖ := by
      have := norm_sub_le w (w - ρ)
      rwa [sub_sub_cancel] at this
    rcases le_or_gt (2 * R) ‖ρ‖ with h | h
    · nlinarith [mul_nonneg hR.le (sub_nonneg.2 hrR), mul_nonneg (sub_nonneg.2 hrR) hρpos.le]
    · nlinarith [mul_nonneg hR.le (sub_nonneg.2 hd), mul_pos hr (sub_pos.2 h)]
  have heq : 1 / (w - ρ) + 1 / ρ = w / ((w - ρ) * ρ) := by field_simp; ring
  rw [heq, norm_div, norm_mul, div_le_div_iff₀ (by positivity) (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ hr]
  have h1 : ‖w‖ * ‖ρ‖ ^ 2 * r ≤ R * ‖ρ‖ ^ 2 * r := by gcongr
  have h2 : R * ‖ρ‖ ^ 2 * r ≤ 2 * R ^ 2 * (‖w - ρ‖ * ‖ρ‖) := by
    nlinarith [mul_le_mul_of_nonneg_left key (mul_nonneg hR.le hρpos.le)]
  linarith

theorem triv_ne_zero {w : ℂ} (hre : 0 < w.re) (k : ℕ) : 2 * ((k : ℂ) + 1) + w ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

theorem norm_trivTerm_le {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (hre : 0 < w.re) (k : ℕ) :
    ‖trivTerm w k‖ ≤ R / 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcast : (2 * ((k : ℂ) + 1)) = ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  have hn : ‖2 * ((k : ℂ) + 1)‖ = 2 * ((k : ℝ) + 1) := by
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hne1 : (2 * ((k : ℂ) + 1)) ≠ 0 := by
    rw [← norm_pos_iff, hn]; positivity
  have hre2 : 2 * ((k : ℝ) + 1) ≤ ‖2 * ((k : ℂ) + 1) + w‖ := by
    have h1 : (2 * ((k : ℂ) + 1) + w).re = 2 * ((k : ℝ) + 1) + w.re := by simp
    have h2 := Complex.re_le_norm (2 * ((k : ℂ) + 1) + w)
    linarith
  have hne2 : 2 * ((k : ℂ) + 1) + w ≠ 0 := triv_ne_zero hre k
  have hR0 : 0 ≤ R := (norm_nonneg w).trans hw
  have heq : trivTerm w k = w / (2 * ((k : ℂ) + 1) * (2 * ((k : ℂ) + 1) + w)) := by
    unfold trivTerm; field_simp; ring
  rw [heq, norm_div, norm_mul, hn]
  calc ‖w‖ / (2 * ((k : ℝ) + 1) * ‖2 * ((k : ℂ) + 1) + w‖)
      ≤ R / (2 * ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1))) := by gcongr
    _ = R / 4 * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp; ring

theorem hasDerivAt_zeroTerm {s ρ : ℂ} (m : ℂ) (h : s - ρ ≠ 0) :
    HasDerivAt (fun w : ℂ => m * (1 / (w - ρ) + 1 / ρ)) (-(m / (s - ρ) ^ 2)) s := by
  have h1 : HasDerivAt (fun w : ℂ => (w - ρ)⁻¹) (-1 / (s - ρ) ^ 2) s :=
    ((hasDerivAt_id s).sub_const ρ).inv h
  have h2 := (h1.add_const (1 / ρ)).const_mul m
  convert h2 using 1
  · ext w; simp [one_div]
  · ring

theorem hasDerivAt_trivTerm {s : ℂ} (k : ℕ) (h : 2 * ((k : ℂ) + 1) + s ≠ 0) :
    HasDerivAt (fun w : ℂ => trivTerm w k) (1 / (2 * ((k : ℂ) + 1) + s) ^ 2) s := by
  have h1 : HasDerivAt (fun w : ℂ => (2 * ((k : ℂ) + 1) + w)⁻¹)
      (-1 / (2 * ((k : ℂ) + 1) + s) ^ 2) s :=
    ((hasDerivAt_id s).const_add (2 * ((k : ℂ) + 1))).inv h
  have h2 := h1.const_sub (1 / (2 * ((k : ℂ) + 1)))
  convert h2 using 1
  · ext w; simp [trivTerm, one_div]
  · ring

theorem summable_inv_succ_sq (c : ℝ) :
    Summable (fun k : ℕ => c * (1 / ((k : ℝ) + 1) ^ 2)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine (h.mul_left c).congr fun k => ?_
  push_cast
  rfl

end ZetaMoments.DDa
