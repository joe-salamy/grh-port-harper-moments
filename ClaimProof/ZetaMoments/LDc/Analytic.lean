/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# LDc: Markov's inequality fed by the Dirichlet polynomial moment bound
-/

namespace ZetaMoments.LDc
open MeasureTheory Complex

/-- A Dirichlet polynomial over a finite set of integers. -/
noncomputable def dpoly (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))

lemma continuous_dpoly (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ p ∈ S, p ≠ 0) :
    Continuous (dpoly S c) := by
  unfold dpoly
  refine continuous_finsetSum _ fun p hp => continuous_const.mul ?_
  exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.2 (hS p hp)))

lemma markov_dp (hDP : DirichletPolyMoment) (S : Finset ℕ) (c : ℕ → ℂ) (y a b D U : ℝ) (m : ℕ)
    (hab : a ≤ b) (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) (hD : ∑ p ∈ S, ‖c p‖ ^ 2 ≤ D)
    (hU : 0 < U) :
    volume.real {t : ℝ | t ∈ Set.Icc a b ∧ U ≤ ‖dpoly S c t‖}
      ≤ ((b - a) * (m.factorial : ℝ) + 2 * y ^ (2 * m)) * D ^ m / U ^ (2 * m) := by
  have hcont : Continuous (fun t => ‖dpoly S c t‖ ^ (2 * m)) :=
    (continuous_dpoly S c fun p hp => (hS p hp).1.ne_zero).norm.pow _
  have hint : Integrable (fun t => ‖dpoly S c t‖ ^ (2 * m)) (volume.restrict (Set.Icc a b)) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc a b))
    (Filter.Eventually.of_forall fun t => by positivity) hint (U ^ (2 * m))
  have hI : ∫ t, ‖dpoly S c t‖ ^ (2 * m) ∂(volume.restrict (Set.Icc a b))
      = ∫ t in a..b, ‖dpoly S c t‖ ^ (2 * m) := by
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  have hdp := hDP m y a b S c hab hS
  have hset : volume.real {t : ℝ | t ∈ Set.Icc a b ∧ U ≤ ‖dpoly S c t‖}
      ≤ (volume.restrict (Set.Icc a b)).real {t | U ^ (2 * m) ≤ ‖dpoly S c t‖ ^ (2 * m)} := by
    rw [measureReal_restrict_apply' measurableSet_Icc]
    apply measureReal_mono
    · rintro t ⟨ht, hUt⟩; exact ⟨pow_le_pow_left₀ hU.le hUt _, ht⟩
    · exact ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_right)
  have hsum0 : 0 ≤ ∑ p ∈ S, ‖c p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hy0 : 0 ≤ y ^ (2 * m) := by rw [pow_mul]; positivity
  have hfac0 : 0 ≤ (b - a) * (m.factorial : ℝ) + 2 * y ^ (2 * m) := by
    have : 0 ≤ (b - a) * (m.factorial : ℝ) := mul_nonneg (by linarith) (by positivity)
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc volume.real {t : ℝ | t ∈ Set.Icc a b ∧ U ≤ ‖dpoly S c t‖} * U ^ (2 * m)
      ≤ (volume.restrict (Set.Icc a b)).real {t | U ^ (2 * m) ≤ ‖dpoly S c t‖ ^ (2 * m)}
          * U ^ (2 * m) := by gcongr
    _ = U ^ (2 * m)
          * (volume.restrict (Set.Icc a b)).real {t | U ^ (2 * m) ≤ ‖dpoly S c t‖ ^ (2 * m)} :=
        mul_comm _ _
    _ ≤ ∫ t, ‖dpoly S c t‖ ^ (2 * m) ∂(volume.restrict (Set.Icc a b)) := hmk
    _ = ∫ t in a..b, ‖dpoly S c t‖ ^ (2 * m) := hI
    _ ≤ ((b - a) * (m.factorial : ℝ) + 2 * y ^ (2 * m)) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ m := hdp
    _ ≤ ((b - a) * (m.factorial : ℝ) + 2 * y ^ (2 * m)) * D ^ m := by gcongr

/-- Markov + DP when the off-diagonal term is dominated: `y^(2m) ≤ b - a`. -/
lemma markov_dp3 (hDP : DirichletPolyMoment) (S : Finset ℕ) (c : ℕ → ℂ) (y a b D U : ℝ) (m : ℕ)
    (hab : a ≤ b) (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) (hD : ∑ p ∈ S, ‖c p‖ ^ 2 ≤ D)
    (hU : 0 < U) (hy : y ^ (2 * m) ≤ b - a) :
    volume.real {t : ℝ | t ∈ Set.Icc a b ∧ U ≤ ‖dpoly S c t‖}
      ≤ 3 * (b - a) * ((m.factorial : ℝ) * D ^ m / U ^ (2 * m)) := by
  have h := markov_dp hDP S c y a b D U m hab hS hD hU
  have hsum0 : 0 ≤ ∑ p ∈ S, ‖c p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hD0 : 0 ≤ D := hsum0.trans hD
  have hf1 : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)
  have hba : 0 ≤ b - a := by linarith
  have h1 : (b - a) * (m.factorial : ℝ) + 2 * y ^ (2 * m) ≤ 3 * (b - a) * (m.factorial : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hf1 hba]
  refine h.trans ?_
  have hU0 : 0 < U ^ (2 * m) := by positivity
  have : 3 * (b - a) * ((m.factorial : ℝ) * D ^ m / U ^ (2 * m))
      = (3 * (b - a) * (m.factorial : ℝ)) * D ^ m / U ^ (2 * m) := by ring
  rw [this]
  gcongr

end ZetaMoments.LDc
