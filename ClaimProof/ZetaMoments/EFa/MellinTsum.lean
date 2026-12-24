/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Mellin transform of an absolutely convergent series of functions
-/

namespace ZetaMoments.EFa

open Complex Set MeasureTheory Filter Topology

/-- Dominated termwise integration: if `‖Φ i t‖ ≤ M i * g t` with `g` integrable, `M` summable. -/
theorem integrable_tsum_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    [Countable ι] {Φ : ι → α → ℂ} {g : α → ℝ} {M : ι → ℝ}
    (hΦ : ∀ i, Integrable (Φ i) μ) (hg : Integrable g μ) (hM : Summable M)
    (hb : ∀ i, ∀ᵐ t ∂μ, ‖Φ i t‖ ≤ M i * g t) :
    Integrable (fun t => ∑' i, Φ i t) μ ∧
      HasSum (fun i => ∫ t, Φ i t ∂μ) (∫ t, ∑' i, Φ i t ∂μ) := by
  have hb' : ∀ᵐ t ∂μ, ∀ i, ‖Φ i t‖ ≤ M i * g t := ae_all_iff.2 hb
  have hsum : ∀ᵐ t ∂μ, Summable (fun i => Φ i t) := by
    filter_upwards [hb'] with t ht
    exact Summable.of_norm_bounded (hM.mul_right (g t)) ht
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (hg.const_mul (∑' i, M i)) ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
        (f := fun s t => ∑ i ∈ s, Φ i t) ?_ ?_
      · intro s
        exact Finset.aestronglyMeasurable_fun_sum s (fun i _ => (hΦ i).1)
      · filter_upwards [hsum] with t ht using ht.hasSum
    · filter_upwards [hb'] with t ht
      have hn : Summable (fun i => ‖Φ i t‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht (hM.mul_right _)
      calc ‖∑' i, Φ i t‖ ≤ ∑' i, ‖Φ i t‖ := norm_tsum_le_tsum_norm hn
        _ ≤ ∑' i, M i * g t := hn.tsum_le_tsum ht (hM.mul_right _)
        _ = (∑' i, M i) * g t := tsum_mul_right
  · refine hasSum_integral_of_summable_integral_norm hΦ ?_
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => ?_) (hM.mul_right (∫ t, g t ∂μ))
    calc ∫ t, ‖Φ i t‖ ∂μ ≤ ∫ t, M i * g t ∂μ :=
          integral_mono_ae (hΦ i).norm (hg.const_mul _) (hb i)
      _ = M i * ∫ t, g t ∂μ := integral_const_mul _ _

/-- Termwise Mellin transform of a series dominated by `M i * g t`. -/
theorem hasMellin_tsum {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {w : ℂ} {m : ι → ℂ}
    (hF : ∀ i, HasMellin (F i) w (m i)) {g : ℝ → ℝ} {M : ι → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (hM : Summable M)
    (hb : ∀ i, ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (w - 1) • F i t‖ ≤ M i * g t) :
    HasSum m (mellin (fun t => ∑' i, F i t) w) ∧ MellinConvergent (fun t => ∑' i, F i t) w := by
  have key := integrable_tsum_of_bound (μ := volume.restrict (Ioi (0 : ℝ)))
    (Φ := fun i t => (t : ℂ) ^ (w - 1) • F i t) (fun i => (hF i).1) hg hM
    (fun i => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (hb i)))
  have e : (fun t : ℝ => ∑' i, (t : ℂ) ^ (w - 1) • F i t)
      = fun t : ℝ => (t : ℂ) ^ (w - 1) • ∑' i, F i t := by
    funext t
    simp only [smul_eq_mul]
    exact tsum_mul_left
  have hm : (fun i => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) • F i t) = m :=
    funext fun i => (hF i).2
  obtain ⟨k1, k2⟩ := key
  simp only [e, hm] at k1 k2
  exact ⟨k2, k1⟩

end ZetaMoments.EFa
