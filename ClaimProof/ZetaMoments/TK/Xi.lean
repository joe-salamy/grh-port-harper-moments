/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.CompletedXi

@[expose] public section

/-!
# Zeros of Riemann's ξ

The entire function used throughout is `Complex.riemannXi` of PrimeNumberTheoremAnd,
`ξ(s) = s (s - 1) Λ(s) / 2` with `Λ` Mathlib's `completedRiemannZeta`; so `ξ(0) = ξ(1) = 1/2`.
This file records where `ξ` vanishes: exactly at the zeros of `ζ` in the open critical strip.
-/

namespace ZetaMoments.TK

open Complex

/-- `ξ(1) = 1/2`, by the functional equation from `ξ(0) = 1/2`. -/
theorem riemannXi_one : riemannXi 1 = 1 / 2 := by
  have h := riemannXi_one_sub 0
  rw [sub_zero] at h
  rw [h, riemannXi_zero]

theorem riemannXi_zero_ne_zero : riemannXi 0 ≠ 0 := by
  rw [riemannXi_zero]
  norm_num

/-- Away from `0` and `1`, `ξ` vanishes exactly where the completed zeta function does. -/
theorem riemannXi_eq_zero_iff {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    riemannXi s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs : s * (s - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1)
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1]
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h2 | h2
    · exact (mul_eq_zero.mp h2).resolve_left hs
    · exact absurd h2 two_ne_zero
  · intro h
    rw [h, mul_zero, zero_div]

/-- A zero of `ξ` is neither `0` nor `1`. -/
theorem ne_zero_and_ne_one_of_riemannXi_eq_zero {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    ρ ≠ 0 ∧ ρ ≠ 1 := by
  constructor
  · rintro rfl
    exact riemannXi_zero_ne_zero hρ
  · rintro rfl
    rw [riemannXi_one] at hρ
    norm_num at hρ

/-- In the half-plane `Re s > 0`, away from the pole, `ξ` and `ζ` have the same zeros. -/
theorem riemannXi_eq_zero_iff_riemannZeta_eq_zero {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannXi s = 0 ↔ riemannZeta s = 0 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  rw [riemannXi_eq_zero_iff h0 h1, riemannZeta_def_of_ne_zero h0, div_eq_zero_iff]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · exact absurd h (Gammaℝ_ne_zero_of_re_pos hs)

/-- The completed zeta function does not vanish on `Re s ≥ 1`. -/
theorem re_lt_one_of_completedRiemannZeta_eq_zero {s : ℂ} (h : completedRiemannZeta s = 0) :
    s.re < 1 := by
  by_contra hc
  have hre : 1 ≤ s.re := not_lt.mp hc
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hre
    linarith
  have hζ := riemannZeta_def_of_ne_zero hs0
  rw [h, zero_div] at hζ
  exact riemannZeta_ne_zero_of_one_le_re hre hζ

/-- The zeros of `ξ` lie in the open critical strip `0 < Re ρ < 1`. -/
theorem re_mem_Ioo_of_riemannXi_eq_zero {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    ρ.re ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ne_zero_and_ne_one_of_riemannXi_eq_zero hρ
  have hΛ : completedRiemannZeta ρ = 0 := (riemannXi_eq_zero_iff h0 h1).mp hρ
  have hΛ' : completedRiemannZeta (1 - ρ) = 0 := (completedRiemannZeta_one_sub ρ).trans hΛ
  have ha := re_lt_one_of_completedRiemannZeta_eq_zero hΛ
  have hb := re_lt_one_of_completedRiemannZeta_eq_zero hΛ'
  rw [Complex.sub_re, Complex.one_re] at hb
  exact ⟨by linarith, ha⟩

/-- A zero of `ξ` is a zero of `ζ`. -/
theorem riemannZeta_eq_zero_of_riemannXi_eq_zero {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    riemannZeta ρ = 0 :=
  (riemannXi_eq_zero_iff_riemannZeta_eq_zero (re_mem_Ioo_of_riemannXi_eq_zero hρ).1
    (ne_zero_and_ne_one_of_riemannXi_eq_zero hρ).2).mp hρ

end ZetaMoments.TK
