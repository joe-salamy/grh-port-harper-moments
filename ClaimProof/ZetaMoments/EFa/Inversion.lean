/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.EFa.MellinZero

@[expose] public section

/-!
# Mellin inversion: `D` vanishes on `(0,1)`
-/

namespace ZetaMoments.EFa

open Complex Set MeasureTheory Filter Topology
open ZetaMoments.TK

theorem continuousAt_Dfun {s : ℂ} (hs : 0 < s.re)
    (hZ : Summable (fun ρ : XiZero => ‖(xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2‖))
    (hT : Summable (fun k : ℕ => ‖1 / (2 * ((k : ℂ) + 1) + s) ^ 2‖))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : ContinuousAt (Dfun s) u := by
  have hδ : 0 < u / 2 := by linarith
  have hA : ContinuousOn (fun u => ∑' n, Aterm s n u) (Ioo (u / 2) 1) :=
    (continuousOn_tsum_Aterm s hδ).mono Ioo_subset_Ioi_self
  have hell : ContinuousOn ell (Ioo (u / 2) 1) :=
    continuousOn_ell.mono (fun t ht => hδ.trans ht.1)
  have he1 : ContinuousOn e1 (Ioo (u / 2) 1) := continuousOn_e1.mono (Ioo_subset_Ioo_left hδ.le)
  have hP : ContinuousOn (pw (s - 1)) (Ioo (u / 2) 1) :=
    (continuousOn_pw (s - 1)).mono (Ioo_subset_Ioo_left hδ.le)
  have hZc := continuousOn_tsum_pw (fun ρ : XiZero => (xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2)
    (fun ρ : XiZero => s - (ρ : ℂ)) hδ
    (fun ρ => by
      have := xiZero_re_lt_one ρ
      rw [sub_re]
      linarith) hZ
  have hTc := continuousOn_tsum_pw (fun k : ℕ => 1 / (2 * ((k : ℂ) + 1) + s) ^ 2)
    (fun k : ℕ => 2 * ((k : ℂ) + 1) + s) hδ
    (fun k => by
      have := re_two_mul_pos k
      rw [add_re]
      linarith) hT
  have hall : ContinuousOn (Dfun s) (Ioo (u / 2) 1) :=
    ((((hA.add (continuousOn_const.mul hell)).add (continuousOn_const.mul he1)).add hZc).sub
      (continuousOn_const.mul hP)).add hTc
  exact hall.continuousAt (Ioo_mem_nhds (by linarith) hu1)

/-- `D` vanishes on `(0,1)` by Mellin inversion. -/
theorem Dfun_eq_zero (hPF : PartialFractions) (hDD : LogDerivDeriv) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Dfun s u = 0 := by
  obtain ⟨-, hρd, hkd, -⟩ := hDD s hs hs1 hζ
  have hZ : Summable (fun ρ : XiZero => ‖(xiMult ρ : ℂ) / ((ρ : ℂ) - s) ^ 2‖) := by
    refine hρd.norm.congr (fun ρ => ?_)
    rw [sub_sq_comm]
  have hM : ∀ w : ℂ, 2 ≤ w.re → HasMellin (Dfun s) w 0 := fun w hw =>
    hasMellin_Dfun_zero hPF hDD hs hs1 hζ hw
  have hre : ∀ y : ℝ, 2 ≤ (((2 : ℝ) : ℂ) + (y : ℂ) * I).re := fun y => by simp
  have hv : ∀ y : ℝ, mellin (Dfun s) (((2 : ℝ) : ℂ) + (y : ℂ) * I) = 0 := fun y => (hM _ (hre y)).2
  have hfun : (fun y : ℝ => mellin (Dfun s) (((2 : ℝ) : ℂ) + (y : ℂ) * I)) = fun _ => 0 :=
    funext hv
  have hVI : Complex.VerticalIntegrable (mellin (Dfun s)) 2 := by
    unfold Complex.VerticalIntegrable
    rw [hfun]
    exact integrable_zero _ _ _
  have hinv := mellinInv_mellin_eq 2 (Dfun s) hu0 (hM ((2 : ℝ) : ℂ) (by simp)).1 hVI
    (continuousAt_Dfun hs hZ hkd.norm hu0 hu1)
  rw [← hinv, mellinInv]
  simp only [hv, smul_zero, integral_zero]

end ZetaMoments.EFa
