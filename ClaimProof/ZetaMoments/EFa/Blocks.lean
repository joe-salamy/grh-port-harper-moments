/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.EFa.MellinTsum

@[expose] public section

/-!
# Building blocks on `(0,1]` and their Mellin transforms
-/

namespace ZetaMoments.EFa

open Complex Set MeasureTheory Filter Topology

/-- Indicator of `(0,1]`. -/
noncomputable def e1 : ℝ → ℂ := indicator (Ioc 0 1) (fun _ => (1 : ℂ))

/-- `ℓ(t) = max(0, -log t)` on `(0,∞)`. -/
noncomputable def ell : ℝ → ℂ := indicator (Ioc 0 1) (fun t : ℝ => -(Real.log t : ℂ))

/-- `t ↦ t^a` cut off to `(0,1]`. -/
noncomputable def pw (a : ℂ) : ℝ → ℂ := indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ a)

/-- real version of `ell`. -/
noncomputable def ellR : ℝ → ℝ := indicator (Ioc 0 1) (fun t : ℝ => -Real.log t)

/-- real power cut off to `(0,1]`. -/
noncomputable def pwR (b : ℝ) : ℝ → ℝ := indicator (Ioc 0 1) (fun t : ℝ => t ^ b)

theorem ell_of_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : ell t = -(Real.log t : ℂ) :=
  indicator_of_mem ht _

theorem ell_of_notMem {t : ℝ} (ht : t ∉ Ioc (0 : ℝ) 1) : ell t = 0 :=
  indicator_of_notMem ht _

theorem e1_of_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : e1 t = 1 :=
  indicator_of_mem ht _

theorem pw_of_mem {a : ℂ} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : pw a t = (t : ℂ) ^ a :=
  indicator_of_mem ht _

theorem pw_of_notMem {a : ℂ} {t : ℝ} (ht : t ∉ Ioc (0 : ℝ) 1) : pw a t = 0 :=
  indicator_of_notMem ht _

theorem ellR_nonneg (t : ℝ) : 0 ≤ ellR t := by
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · have := Real.log_nonpos ht.1.le ht.2
    rw [ellR, indicator_of_mem ht]
    linarith
  · rw [ellR, indicator_of_notMem ht]

theorem hasMellin_const_mul {f : ℝ → ℂ} {w m : ℂ} (h : HasMellin f w m) (c : ℂ) :
    HasMellin (fun t => c * f t) w (c * m) := by
  have h2 := hasMellin_const_smul h.1 c
  rw [h.2] at h2
  simpa only [smul_eq_mul] using h2

theorem hasMellin_add' {f g : ℝ → ℂ} {w a b : ℂ} (hf : HasMellin f w a) (hg : HasMellin g w b) :
    HasMellin (fun t => f t + g t) w (a + b) := by
  have := hasMellin_add hf.1 hg.1
  rwa [hf.2, hg.2] at this

theorem hasMellin_sub' {f g : ℝ → ℂ} {w a b : ℂ} (hf : HasMellin f w a) (hg : HasMellin g w b) :
    HasMellin (fun t => f t - g t) w (a - b) := by
  have := hasMellin_sub hf.1 hg.1
  rwa [hf.2, hg.2] at this

theorem norm_ell (t : ℝ) : ‖ell t‖ = ellR t := by
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · have := Real.log_nonpos ht.1.le ht.2
    rw [ell_of_mem ht, ellR, indicator_of_mem ht, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos this]
  · rw [ell_of_notMem ht, ellR, indicator_of_notMem ht, norm_zero]

theorem hasMellin_e1 {w : ℂ} (hw : 0 < w.re) : HasMellin e1 w (1 / w) := hasMellin_one_Ioc hw

theorem hasMellin_pw (a : ℂ) {w : ℂ} (hw : 0 < w.re + a.re) : HasMellin (pw a) w (1 / (w + a)) :=
  hasMellin_cpow_Ioc a hw

theorem ell_eq : ell = fun t : ℝ => (-1 : ℂ) • (Real.log t • e1 t) := by
  funext t
  by_cases ht : t ∈ Ioc (0 : ℝ) 1
  · rw [ell_of_mem ht, e1_of_mem ht]; simp
  · rw [ell_of_notMem ht, e1, indicator_of_notMem ht]; simp

theorem hasMellin_ell {w : ℂ} (hw : 0 < w.re) : HasMellin ell w (1 / w ^ 2) := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hint : Integrable e1 :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have htop : e1 =O[atTop] (fun t : ℝ => t ^ (-(w.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have : t ∉ Ioc (0 : ℝ) 1 := fun h => absurd h.2 (not_le.2 ht)
    simp [e1, indicator_of_notMem this]
  have hbot : e1 =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp [e1_of_mem ht]
    · simp [e1, indicator_of_notMem ht]
  obtain ⟨hc, hd⟩ := mellin_hasDerivAt_of_isBigO_rpow (hint.locallyIntegrable.locallyIntegrableOn _)
    htop (by linarith : w.re < w.re + 1) hbot hw
  have hd2 : HasDerivAt (mellin e1) (-(w ^ 2)⁻¹) w := by
    refine (hasDerivAt_inv hw0).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show w ∈ {z : ℂ | 0 < z.re} from hw)] with z hz
    rw [(hasMellin_e1 hz).2, one_div]
  have hval : mellin (fun t : ℝ => Real.log t • e1 t) w = -(w ^ 2)⁻¹ := hd.unique hd2
  rw [ell_eq]
  have := hasMellin_const_smul hc (-1 : ℂ)
  rw [hval] at this
  convert this using 1
  simp

theorem integrableOn_ellR : IntegrableOn ellR (Ioi 0) := by
  have h := (hasMellin_ell (w := 1) (by simp)).1
  have h2 : IntegrableOn ell (Ioi 0) := by
    simpa [MellinConvergent] using h
  have h3 := h2.norm
  simp only [norm_ell] at h3
  exact h3

theorem integrableOn_pwR {b : ℝ} (hb : -1 < b) : IntegrableOn (pwR b) (Ioi 0) := by
  have h : IntervalIntegrable (fun t : ℝ => t ^ b) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hb
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
  exact ((integrable_indicator_iff measurableSet_Ioc).2 h).integrableOn

/-- Termwise Mellin transform of a series of cut-off powers. -/
theorem hasMellin_tsum_pw {ι : Type*} [Countable ι] (cf a : ι → ℂ) {w : ℂ} {b : ℝ} (hb : -1 < b)
    (ha : ∀ i, b ≤ w.re - 1 + (a i).re) (hc : Summable (fun i => ‖cf i‖)) :
    HasSum (fun i => cf i * (1 / (w + a i))) (mellin (fun t => ∑' i, cf i * pw (a i) t) w) ∧
      MellinConvergent (fun t => ∑' i, cf i * pw (a i) t) w := by
  refine hasMellin_tsum (F := fun i t => cf i * pw (a i) t) (g := pwR b) (M := fun i => ‖cf i‖)
    (fun i => ?_) (integrableOn_pwR hb) hc (fun i t ht => ?_)
  · exact hasMellin_const_mul (hasMellin_pw (a i) (w := w) (by have := ha i; linarith)) (cf i)
  · by_cases ht1 : t ∈ Ioc (0 : ℝ) 1
    · have ht0 : 0 < t := ht1.1
      rw [pw_of_mem ht1, pwR, indicator_of_mem ht1, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have h1 : t ^ (w - 1).re * t ^ (a i).re ≤ t ^ b := by
        rw [← Real.rpow_add ht0]
        refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1.2 ?_
        simpa using ha i
      calc t ^ (w - 1).re * (‖cf i‖ * t ^ (a i).re)
          = ‖cf i‖ * (t ^ (w - 1).re * t ^ (a i).re) := by ring
        _ ≤ ‖cf i‖ * t ^ b := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    · rw [pw_of_notMem ht1, pwR, indicator_of_notMem ht1]
      simp

theorem continuousOn_ell : ContinuousOn ell (Ioi 0) := by
  have hmin : Continuous (fun y : ℝ => -(min y 0)) := (continuous_id.min continuous_const).neg
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono (fun t (ht : (0 : ℝ) < t) => ne_of_gt ht)
  have h : ContinuousOn (fun t : ℝ => ((-(min (Real.log t) 0) : ℝ) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (hmin.comp_continuousOn hlog)
  refine h.congr (fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  dsimp only
  by_cases ht1 : t ≤ 1
  · rw [ell_of_mem ⟨ht0, ht1⟩, min_eq_left (Real.log_nonpos ht0.le ht1)]
    simp
  · have h1 : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
    rw [ell_of_notMem h1, min_eq_right (Real.log_nonneg (not_le.1 ht1).le)]
    simp

theorem continuousOn_e1 : ContinuousOn e1 (Ioo 0 1) :=
  (continuousOn_const (c := (1 : ℂ))).congr (fun _ ht => e1_of_mem ⟨ht.1, ht.2.le⟩)

theorem continuousOn_pw (a : ℂ) : ContinuousOn (pw a) (Ioo 0 1) := by
  have h : ContinuousOn (fun t : ℝ => (t : ℂ) ^ a) (Ioo 0 1) := fun t ht =>
    (Complex.continuousAt_ofReal_cpow_const t a (Or.inr (ne_of_gt ht.1))).continuousWithinAt
  exact h.congr (fun _ ht => pw_of_mem ⟨ht.1, ht.2.le⟩)

/-- Continuity of a series of cut-off powers away from `0`. -/
theorem continuousOn_tsum_pw {ι : Type*} (cf a : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ i, -1 ≤ (a i).re) (hc : Summable (fun i => ‖cf i‖)) :
    ContinuousOn (fun t => ∑' i, cf i * pw (a i) t) (Ioo δ 1) := by
  refine continuousOn_tsum (u := fun i => ‖cf i‖ * δ⁻¹)
    (fun i => continuousOn_const.mul ((continuousOn_pw (a i)).mono
      (Ioo_subset_Ioo_left hδ.le))) (hc.mul_right _) (fun i t ht => ?_)
  have ht0 : 0 < t := hδ.trans ht.1
  rw [pw_of_mem ⟨ht0, ht.2.le⟩, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc t ^ (a i).re ≤ t ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht0 ht.2.le (ha i)
    _ = t⁻¹ := Real.rpow_neg_one t
    _ ≤ δ⁻¹ := inv_anti₀ hδ ht.1.le

end ZetaMoments.EFa
