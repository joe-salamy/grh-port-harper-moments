/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.EFa.Inversion

@[expose] public section

/-!
# Soundararajan's Lemma 1 (smoothed explicit formula) by Mellin uniqueness
-/

namespace ZetaMoments.EFa

open Complex Set MeasureTheory Filter Topology
open ZetaMoments.TK

theorem ell_inv {x : ℝ} (hx : 1 < x) : ell x⁻¹ = (Real.log x : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hmem : x⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx.le⟩
  rw [ell_of_mem hmem, Real.log_inv, ofReal_neg, neg_neg]

theorem e1_inv {x : ℝ} (hx : 1 < x) : e1 x⁻¹ = 1 := by
  have hx0 : 0 < x := by linarith
  exact e1_of_mem ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx.le⟩

theorem pw_inv {x : ℝ} (hx : 1 < x) (a : ℂ) : pw a x⁻¹ = (x : ℂ) ^ (-a) := by
  have hx0 : 0 < x := by linarith
  have hmem : x⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx.le⟩
  rw [pw_of_mem hmem, ofReal_inv, inv_cpow _ _ (by
    rw [arg_ofReal_of_nonneg hx0.le]
    exact Real.pi_pos.ne), cpow_neg]

theorem tsum_Aterm_inv (s : ℂ) {x : ℝ} (hx : 1 < x) :
    ∑' n, Aterm s n x⁻¹ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (x / n) : ℂ) := by
  have hx0 : 0 < x := by linarith
  have hz : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊, Aterm s n x⁻¹ = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact Aterm_zero s _
    · apply Aterm_eq_zero_of_lt
      have h1 : ⌊x⌋₊ < n := by
        by_contra h
        exact hn (Finset.mem_Icc.2 ⟨hn0, not_lt.1 h⟩)
      have h2 : x < n := (Nat.floor_lt hx0.le).1 h1
      rw [← div_eq_mul_inv, lt_div_iff₀ hx0]
      linarith
  rw [tsum_eq_sum hz]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
  have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).1 hn2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hmem : (n : ℝ) * x⁻¹ ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hn0 (inv_pos.2 hx0), by rw [← div_eq_mul_inv, div_le_one hx0]; exact hnx⟩
  have hlog : Real.log (x / n) = -Real.log (n * x⁻¹) := by
    rw [← Real.log_inv]
    congr 1
    field_simp
  rw [Aterm, ell_of_mem hmem, hlog, ofReal_neg]

/-- Soundararajan's Lemma 1: the smoothed explicit formula. -/
theorem explicitFormula (hPF : ZetaMoments.PartialFractions) (hDD : ZetaMoments.LogDerivDeriv) :
    ZetaMoments.ExplicitFormula := by
  intro x s hx hs hs1 hζ
  have hx0 : 0 < x := by linarith
  obtain ⟨-, hρd, hkd, hDs⟩ := hDD s hs hs1 hζ
  have hZ : Summable (fun ρ : ZetaMoments.XiZero =>
      ‖(ZetaMoments.xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2‖) := by
    refine hρd.norm.congr (fun ρ => ?_)
    rw [sub_sq_comm]
  have hT := hkd.norm
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded (hZ.mul_right (x ^ (1 - s.re))) (fun ρ => ?_)
    rw [mul_div_right_comm, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (norm_nonneg _)
    have := xiZero_re_lt_one ρ
    rw [sub_re]
    linarith
  · refine Summable.of_norm_bounded hT (fun k => ?_)
    rw [norm_div, norm_div, norm_one, norm_cpow_eq_rpow_re_of_pos hx0]
    refine div_le_div_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hx ?_) (norm_nonneg _)
    have := re_two_mul_pos k
    rw [sub_re, neg_re]
    linarith
  · rcases eq_or_lt_of_le hx with rfl | hx1
    · -- x = 1: this is the identity (M')
      have hG : ∑ n ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * (n : ℂ) ^ (-s) * (Real.log (1 / n) : ℂ) = 0 := by
        simp
      have hz : ∑' ρ : ZetaMoments.XiZero, (ZetaMoments.xiMult ρ : ℂ) *
          ((1 : ℝ) : ℂ) ^ ((ρ : ℂ) - s) / ((ρ : ℂ) - s) ^ 2
          = ∑' ρ : ZetaMoments.XiZero, (ZetaMoments.xiMult ρ : ℂ) / (s - (ρ : ℂ)) ^ 2 :=
        tsum_congr (fun ρ => by rw [ofReal_one, one_cpow, mul_one, sub_sq_comm])
      have hk : ∑' k : ℕ, ((1 : ℝ) : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (2 * ((k : ℂ) + 1) + s) ^ 2
          = ∑' k : ℕ, 1 / (2 * ((k : ℂ) + 1) + s) ^ 2 :=
        tsum_congr (fun k => by rw [ofReal_one, one_cpow])
      rw [hG, hz, hk, hDs, Real.log_one, ofReal_one, one_cpow, ofReal_zero, sub_sq_comm 1 s]
      ring
    · have hD0 := Dfun_eq_zero hPF hDD hs hs1 hζ (inv_pos.2 hx0) (inv_lt_one_of_one_lt₀ hx1)
      have hZ' : ∑' ρ : ZetaMoments.XiZero, (ZetaMoments.xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2 *
            pw (s - (ρ : ℂ)) x⁻¹
          = ∑' ρ : ZetaMoments.XiZero, (ZetaMoments.xiMult ρ : ℂ) *
            (x : ℂ) ^ ((ρ : ℂ) - s) / ((ρ : ℂ) - s) ^ 2 :=
        tsum_congr (fun ρ => by
          rw [pw_inv hx1, neg_sub]
          ring)
      have hT' : ∑' k : ℕ, 1 / (2 * ((k : ℂ) + 1) + s) ^ 2 * pw (2 * ((k : ℂ) + 1) + s) x⁻¹
          = ∑' k : ℕ, (x : ℂ) ^ (-(2 * ((k : ℂ) + 1)) - s) / (2 * ((k : ℂ) + 1) + s) ^ 2 :=
        tsum_congr (fun k => by
          rw [pw_inv hx1, show -(2 * ((k : ℂ) + 1) + s) = -(2 * ((k : ℂ) + 1)) - s by ring]
          ring)
      have hP' : pw (s - 1) x⁻¹ = (x : ℂ) ^ (1 - s) := by rw [pw_inv hx1, neg_sub]
      rw [Dfun, tsum_Aterm_inv s hx1, ell_inv hx1, e1_inv hx1, hZ', hT', hP'] at hD0
      linear_combination hD0

end ZetaMoments.EFa

#print axioms ZetaMoments.EFa.explicitFormula
