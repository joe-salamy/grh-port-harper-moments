/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.OSb.Triv

@[expose] public section

/-!
# OSb: the one-sided bound (A) from the partial fraction expansion (M)

RH is not needed: only 0 < Re ρ < 1 for the zeros of ξ is used.
-/

namespace ZetaMoments.OSb

open ZetaMoments Complex ZetaMoments.TK

lemma one_div_re_nonneg {z : ℂ} (h : 0 ≤ z.re) : 0 ≤ (1 / z).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg h (Complex.normSq_nonneg z)

lemma natCast_mul_re' (m : ℕ) (z : ℂ) : ((m : ℂ) * z).re = (m : ℝ) * z.re := by
  simp

/-- ∑ m_ρ Re (1/ρ) converges: compare with the real part of the zero sum of (M) at s = 2. -/
lemma summable_xiMult_re_inv
    (h2 : Summable (fun ρ : XiZero => (xiMult ρ : ℂ) * (1 / ((2 : ℂ) - (ρ : ℂ)) + 1 / (ρ : ℂ)))) :
    Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * (1 / (ρ : ℂ)).re) := by
  have hre := (Complex.hasSum_re h2.hasSum).summable
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hre
  · exact mul_nonneg (Nat.cast_nonneg _) (one_div_re_nonneg (re_mem_Ioo_of_riemannXi_eq_zero ρ.2).1.le)
  · rw [natCast_mul_re', Complex.add_re, mul_add]
    have : 0 ≤ (xiMult ρ : ℝ) * (1 / ((2 : ℂ) - (ρ : ℂ))).re := by
      apply mul_nonneg (Nat.cast_nonneg _) (one_div_re_nonneg _)
      have := (re_mem_Ioo_of_riemannXi_eq_zero ρ.2).2
      simp only [Complex.sub_re, Complex.re_ofNat]
      linarith
    linarith

lemma re_one_div_sub_one_le {s : ℂ} (ht : 1 ≤ |s.im|) : (1 / (s - 1)).re ≤ 1 := by
  have h1 : 1 ≤ ‖s - 1‖ := by
    have := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
    linarith
  calc (1 / (s - 1)).re ≤ ‖1 / (s - 1)‖ := Complex.re_le_norm _
    _ = 1 / ‖s - 1‖ := by rw [norm_div, norm_one]
    _ ≤ 1 := by rw [div_le_one (by linarith)]; exact h1

theorem oneSidedBound (hPF : ZetaMoments.PartialFractions) : ZetaMoments.OneSidedBound := by
  obtain ⟨K, hK⟩ := hPF
  have hS0 : Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * (1 / (ρ : ℂ)).re) := by
    have h := hK 2 (by simp) (by norm_num) (riemannZeta_ne_zero_of_one_le_re (by simp))
    exact summable_xiMult_re_inv h.1
  intro σmax
  refine ⟨-K.re + 1 + (|σmax| / 2 + 1 / 2 + 1 / 4 * Real.log 5), ?_⟩
  intro s hs1 hs2 ht hz
  have hre : 0 < s.re := by linarith
  have hne : s ≠ 1 := by
    intro h
    rw [h] at ht
    simp at ht
    linarith
  obtain ⟨hSρ, hSk, heq⟩ := hK s hre hne hz
  -- the trivial zeros
  have hT := re_tsum_trivTerm_le s |σmax| hre.le (hs2.trans (le_abs_self _)) ht hSk
  -- the pole
  have hP := re_one_div_sub_one_le ht
  -- the nontrivial zeros
  have hreρ := (Complex.hasSum_re hSρ.hasSum).summable
  have hS1 : Summable (fun ρ : XiZero => (xiMult ρ : ℝ) * (1 / (s - (ρ : ℂ))).re) := by
    have := hreρ.sub hS0
    refine this.congr fun ρ => ?_
    rw [natCast_mul_re', Complex.add_re]
    ring
  have hZ : (∑' ρ : XiZero, (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re
      = zeroSumRe s + ∑' ρ : XiZero, (xiMult ρ : ℝ) * (1 / (ρ : ℂ)).re := by
    rw [Complex.re_tsum hSρ]
    unfold zeroSumRe
    rw [← hS1.tsum_add hS0]
    refine tsum_congr fun ρ => ?_
    rw [natCast_mul_re', Complex.add_re]
    ring
  have hZ0 : 0 ≤ ∑' ρ : XiZero, (xiMult ρ : ℝ) * (1 / (ρ : ℂ)).re :=
    tsum_nonneg fun ρ =>
      mul_nonneg (Nat.cast_nonneg _) (one_div_re_nonneg (re_mem_Ioo_of_riemannXi_eq_zero ρ.2).1.le)
  have hre_eq : (logDeriv riemannZeta s).re = K.re - (1 / (s - 1)).re
      + (∑' ρ : XiZero, (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re
      - (∑' k : ℕ, trivTerm s k).re := by
    rw [heq]
    simp only [Complex.sub_re, Complex.add_re]
  rw [hre_eq, hZ]
  linarith

end ZetaMoments.OSb

#print axioms ZetaMoments.OSb.oneSidedBound
