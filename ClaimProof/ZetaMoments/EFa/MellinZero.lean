/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.EFa.Pieces

@[expose] public section

/-!
# The difference function `D` and the vanishing of its Mellin transform
-/

namespace ZetaMoments.EFa

open Complex Set MeasureTheory Filter Topology
open ZetaMoments.TK

theorem xiZero_re_pos (ρ : XiZero) : 0 < (ρ : ℂ).re := (re_mem_Ioo_of_riemannXi_eq_zero ρ.2).1

theorem xiZero_re_lt_one (ρ : XiZero) : (ρ : ℂ).re < 1 := (re_mem_Ioo_of_riemannXi_eq_zero ρ.2).2

instance : Countable XiZero := countable_riemannXi_zeros

theorem ne0_of_re_pos {z : ℂ} (h : 0 < z.re) : z ≠ 0 := fun h0 => by
  rw [h0] at h
  simp at h

theorem ne_xiZero {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) (ρ : XiZero) :
    s - (ρ : ℂ) ≠ 0 := by
  intro h
  have hsρ : s = (ρ : ℂ) := sub_eq_zero.1 h
  have hx : riemannXi s = 0 := by rw [hsρ]; exact ρ.2
  exact hζ ((riemannXi_eq_zero_iff_riemannZeta_eq_zero hs hs1).mp hx)

theorem re_two_mul (k : ℕ) : (2 * ((k : ℂ) + 1)).re = 2 * ((k : ℝ) + 1) := by
  simp

theorem re_two_mul_pos (k : ℕ) : 0 < (2 * ((k : ℂ) + 1)).re := by
  rw [re_two_mul]
  positivity

/-- `D(u) = G(1/u) - H(1/u)` for `u ≤ 1` and `0` for `u > 1`. -/
noncomputable def Dfun (s : ℂ) (u : ℝ) : ℂ :=
  ∑' n, Aterm s n u + logDeriv riemannZeta s * ell u + deriv (logDeriv riemannZeta) s * e1 u
    + ∑' ρ : XiZero, (xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2 * pw (s - (ρ : ℂ)) u
    - 1 / (1 - s) ^ 2 * pw (s - 1) u
    + ∑' k : ℕ, 1 / (2 * ((k : ℂ) + 1) + s) ^ 2 * pw (2 * ((k : ℂ) + 1) + s) u

theorem hasMellin_Dfun_aux (s : ℂ) (hs : 0 < s.re)
    (hZ : Summable (fun ρ : XiZero => ‖(xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2‖))
    (hT : Summable (fun k : ℕ => ‖1 / (2 * ((k : ℂ) + 1) + s) ^ 2‖))
    {w : ℂ} (hw : 2 ≤ w.re) :
    ∃ SZ ST : ℂ,
      HasSum (fun ρ : XiZero =>
        (xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2 * (1 / (w + (s - (ρ : ℂ))))) SZ ∧
      HasSum (fun k : ℕ =>
        1 / (2 * ((k : ℂ) + 1) + s) ^ 2 * (1 / (w + (2 * ((k : ℂ) + 1) + s)))) ST ∧
      HasMellin (Dfun s) w
        (-(1 / w ^ 2) * logDeriv riemannZeta (s + w) + logDeriv riemannZeta s * (1 / w ^ 2)
          + deriv (logDeriv riemannZeta) s * (1 / w) + SZ
          - 1 / (1 - s) ^ 2 * (1 / (w + (s - 1))) + ST) := by
  have hw0 : 0 < w.re := by linarith
  have hA := hasMellin_A s hs hw
  have hL := hasMellin_const_mul (hasMellin_ell hw0) (logDeriv riemannZeta s)
  have hD := hasMellin_const_mul (hasMellin_e1 hw0) (deriv (logDeriv riemannZeta) s)
  have hP := hasMellin_const_mul (hasMellin_pw (s - 1) (w := w)
    (by rw [sub_re, one_re]; linarith)) (1 / (1 - s) ^ 2)
  obtain ⟨hZs, hZc⟩ := hasMellin_tsum_pw (fun ρ : XiZero => (xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2)
    (fun ρ : XiZero => s - (ρ : ℂ)) (w := w) (b := w.re + s.re - 2) (by linarith)
    (fun ρ => by
      have := xiZero_re_lt_one ρ
      rw [sub_re]
      linarith) hZ
  obtain ⟨hTs, hTc⟩ := hasMellin_tsum_pw (fun k : ℕ => 1 / (2 * ((k : ℂ) + 1) + s) ^ 2)
    (fun k : ℕ => 2 * ((k : ℂ) + 1) + s) (w := w) (b := w.re - 1) (by linarith)
    (fun k => by
      have := re_two_mul_pos k
      rw [add_re]
      linarith) hT
  exact ⟨_, _, hZs, hTs, hasMellin_add' (hasMellin_sub' (hasMellin_add' (hasMellin_add'
    (hasMellin_add' hA hL) hD) ⟨hZc, rfl⟩) hP) ⟨hTc, rfl⟩⟩

theorem alg_zero (m s w r : ℂ) (hw : w ≠ 0) (h1 : s + w - r ≠ 0) (h2 : s - r ≠ 0) (hr : r ≠ 0) :
    -(1 / w ^ 2) * (m * (1 / (s + w - r) + 1 / r)) + m * (1 / (s - r) + 1 / r) * (1 / w ^ 2)
      - m / (s - r) ^ 2 * (1 / w) + m / (r - s) ^ 2 * (1 / (w + (s - r))) = 0 := by
  have h3 : r - s ≠ 0 := fun h => h2 (by linear_combination -h)
  have h4 : w + (s - r) ≠ 0 := fun h => h1 (by linear_combination h)
  field_simp
  ring

theorem alg_triv (c s w : ℂ) (hw : w ≠ 0) (hc : c ≠ 0) (h1 : c + (s + w) ≠ 0) (h2 : c + s ≠ 0) :
    1 / w ^ 2 * (1 / c - 1 / (c + (s + w))) - (1 / c - 1 / (c + s)) * (1 / w ^ 2)
      - 1 / (c + s) ^ 2 * (1 / w) + 1 / (c + s) ^ 2 * (1 / (w + (c + s))) = 0 := by
  have h4 : w + (c + s) ≠ 0 := fun h => h1 (by linear_combination h)
  field_simp
  ring

theorem alg_polar (K s w : ℂ) (hw : w ≠ 0) (h1 : s + w - 1 ≠ 0) (h2 : s - 1 ≠ 0) :
    -(1 / w ^ 2) * (K - 1 / (s + w - 1)) + (K - 1 / (s - 1)) * (1 / w ^ 2)
      + 1 / (s - 1) ^ 2 * (1 / w) - 1 / (1 - s) ^ 2 * (1 / (w + (s - 1))) = 0 := by
  have h3 : 1 - s ≠ 0 := fun h => h2 (by linear_combination -h)
  have h4 : w + (s - 1) ≠ 0 := fun h => h1 (by linear_combination h)
  field_simp
  ring

/-- The Mellin transform of `D` vanishes for `Re w ≥ 2`. -/
theorem hasMellin_Dfun_zero (hPF : PartialFractions) (hDD : LogDerivDeriv) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) {w : ℂ} (hw : 2 ≤ w.re) :
    HasMellin (Dfun s) w 0 := by
  obtain ⟨K, hK⟩ := hPF
  have hw0 : w ≠ 0 := ne0_of_re_pos (by linarith)
  have hsw_re : 1 < (s + w).re := by rw [add_re]; linarith
  have hsw1 : s + w ≠ 1 := fun h => by rw [h] at hsw_re; simp at hsw_re
  obtain ⟨hρs, hks, hLs⟩ := hK s hs hs1 hζ
  obtain ⟨hρw, hkw, hLw⟩ := hK (s + w) (by linarith) hsw1
    (riemannZeta_ne_zero_of_one_le_re hsw_re.le)
  obtain ⟨-, hρd, hkd, hDs⟩ := hDD s hs hs1 hζ
  have hZ : Summable (fun ρ : XiZero => ‖(xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2‖) := by
    refine hρd.norm.congr (fun ρ => ?_)
    rw [sub_sq_comm]
  obtain ⟨SZ, ST, hSZ, hST, hM⟩ := hasMellin_Dfun_aux s hs hZ hkd.norm hw
  have hρ := (((hρw.hasSum.mul_left (-(1 / w ^ 2))).add (hρs.hasSum.mul_right (1 / w ^ 2))).sub
    (hρd.hasSum.mul_right (1 / w))).add hSZ
  have Eρ : _ = (0 : ℂ) := hρ.tsum_eq.symm.trans ((tsum_congr (fun ρ : XiZero =>
    alg_zero (xiMult ρ : ℂ) s w (ρ : ℂ) hw0
      (ne0_of_re_pos (by
        have := xiZero_re_lt_one ρ
        rw [sub_re, add_re]
        linarith))
      (ne_xiZero hs hs1 hζ ρ) (ne0_of_re_pos (xiZero_re_pos ρ)))).trans tsum_zero)
  have hk := (((hkw.hasSum.mul_left (1 / w ^ 2)).sub (hks.hasSum.mul_right (1 / w ^ 2))).sub
    (hkd.hasSum.mul_right (1 / w))).add hST
  have Ek : _ = (0 : ℂ) := hk.tsum_eq.symm.trans ((tsum_congr (fun k : ℕ =>
    alg_triv (2 * ((k : ℂ) + 1)) s w hw0 (ne0_of_re_pos (re_two_mul_pos k))
      (ne0_of_re_pos (by
        have := re_two_mul_pos k
        rw [add_re, add_re]
        linarith))
      (ne0_of_re_pos (by
        have := re_two_mul_pos k
        rw [add_re]
        linarith)))).trans tsum_zero)
  have hpol := alg_polar K s w hw0
    (ne0_of_re_pos (by rw [sub_re, add_re, one_re]; linarith)) (sub_ne_zero.2 hs1)
  have hV : -(1 / w ^ 2) * logDeriv riemannZeta (s + w) + logDeriv riemannZeta s * (1 / w ^ 2)
      + deriv (logDeriv riemannZeta) s * (1 / w) + SZ
      - 1 / (1 - s) ^ 2 * (1 / (w + (s - 1))) + ST = 0 := by
    rw [hLw, hLs, hDs]
    linear_combination Eρ + Ek + hpol
  rw [hV] at hM
  exact hM

end ZetaMoments.EFa
