/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.LDc.Num
public import ClaimProof.ZetaMoments.LDc.Analytic
public import ClaimProof.ZetaMoments.LDc.Coeff

@[expose] public section

/-!
# LDc: measure bounds for the three exceptional sets
-/

namespace ZetaMoments.LDc
open MeasureTheory Complex

lemma rpow_pow_le {T a : ℝ} (hT1 : 1 ≤ T) (n : ℕ) (h : a * (n:ℝ) ≤ 1) : (T ^ a) ^ n ≤ T := by
  have hT0 : 0 ≤ T := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]
  have := Real.rpow_le_rpow_of_exponent_le hT1 h
  rwa [Real.rpow_one] at this

/-- Small primes: Gaussian + exponential bound from a single moment order. -/
lemma bound_small (hDP : DirichletPolyMoment) {κ η δ θ B Cm c₁ T V x σ z : ℝ}
    (hV0 : 0 < V) (hT : 2 ≤ T) (hW : 0 < Real.log (Real.log T))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ) (hB0 : 0 < B)
    (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + Cm)
    (hc₁ : c₁ = Real.log 2 + |Cm|)
    (hgauss : (1 - η) * (Real.log (Real.log T) + c₁) ≤ (1 - δ) * θ ^ 2 * Real.log (Real.log T))
    (hκB : κ ≤ (1 - δ) * B) (hx2 : 2 ≤ x) (hσ : 1 / 2 ≤ σ) (hzT : z ≤ T ^ 2)
    (hzpow : ∀ m : ℕ, (m:ℝ) ≤ B * V → z ^ (2 * m) ≤ T) :
    volume.real {t : ℝ | t ∈ Set.Icc T (2 * T) ∧
        θ * V ≤ ‖dpoly ((primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z)) (cP x σ) t‖}
      ≤ 3 * T * (Real.exp 2 / δ *
          (Real.exp (-(1 - η) * V ^ 2 / Real.log (Real.log T)) + Real.exp (-κ * V))) := by
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hWp0 : 0 < Real.log (Real.log T) + c₁ := by linarith
  have hS : ∀ p ∈ (primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z), p.Prime ∧ (p:ℝ) ≤ z :=
    fun p hp => by
      rw [Finset.mem_filter] at hp
      exact ⟨((mem_primesUpTo (by linarith)).1 hp.1).1, hp.2⟩
  have hD : ∑ p ∈ (primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z), ‖cP x σ p‖ ^ 2
      ≤ Real.log (Real.log T) + c₁ := by
    have h1 : ∑ p ∈ (primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z), ‖cP x σ p‖ ^ 2
        ≤ ∑ p ∈ (primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z), (1:ℝ) / p :=
      Finset.sum_le_sum fun p hp => by
        rw [Finset.mem_filter] at hp
        have := (mem_primesUpTo (x := x) (by linarith)).1 hp.1
        exact norm_cP_sq_le hx2 hσ this.1 this.2
    have h2 := var_small hMU hT hzT _ hS
    rw [hc₁]
    linarith [le_abs_self Cm]
  obtain ⟨m, hm⟩ : ∃ m : ℕ,
      m = ⌊min ((θ * V) ^ 2 / (Real.log (Real.log T) + c₁)) (B * V)⌋₊ := ⟨_, rfl⟩
  have hmle : (m:ℝ) ≤ B * V := by
    rw [hm]
    exact (Nat.floor_le (le_min (by positivity) (by positivity))).trans (min_le_right _ _)
  have hy : z ^ (2 * m) ≤ 2 * T - T := by
    have := hzpow m hmle
    linarith
  have h := markov_dp3 hDP _ (cP x σ) z T (2 * T) (Real.log (Real.log T) + c₁) (θ * V) m
    (by linarith) hS hD (by positivity) hy
  have hg := gauss_final (η := η) (κ := κ) hV0 hW hWp0 hδ hδ1 hθ hB0 hgauss hκB hm
  have hT0 : 0 ≤ 3 * T := by linarith
  have e : 3 * (2 * T - T) = 3 * T := by ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_left hg hT0)

/-- Large primes `z < p ≤ x ≤ z^M`: exponential bound. -/
lemma bound_large (hDP : DirichletPolyMoment) {κ A η' M Cp T V x σ z : ℝ}
    (hκ : 0 < κ) (hA0 : 0 < A) (hV0 : 0 < V) (hη' : 0 < η') (hT0 : 0 ≤ T) (hM1 : 1 ≤ M)
    (hPI : ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (primesUpTo (y ^ M)).filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p ≤ Cp)
    (hx2 : 2 ≤ x) (hσ : 1 / 2 ≤ σ) (hz0 : 0 < z) (hzM : x ≤ z ^ M)
    (hxm : x ^ (2 * ⌊V / (2 * A)⌋₊) ≤ T)
    (hD₂ : 1 / 2 + |Cp| ≤ 2 * A * η' ^ 2 * V * Real.exp (-(2 * A * κ))) :
    volume.real {t : ℝ | t ∈ Set.Icc T (2 * T) ∧
        η' * V ≤ ‖dpoly ((primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z)) (cP x σ) t‖}
      ≤ 3 * T * (Real.exp (2 * A * κ) * Real.exp (-κ * V)) := by
  have hS : ∀ p ∈ (primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z),
      p.Prime ∧ (p:ℝ) ≤ x ∧ z < (p:ℝ) := fun p hp => by
    rw [Finset.mem_filter] at hp
    have := (mem_primesUpTo (x := x) (by linarith)).1 hp.1
    exact ⟨this.1, this.2, not_le.1 hp.2⟩
  have hD : ∑ p ∈ (primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z), ‖cP x σ p‖ ^ 2
      ≤ 1 / 2 + |Cp| := by
    have h1 : ∑ p ∈ (primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z), ‖cP x σ p‖ ^ 2
        ≤ ∑ p ∈ (primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z), (1:ℝ) / p :=
      Finset.sum_le_sum fun p hp => norm_cP_sq_le hx2 hσ (hS p hp).1 (hS p hp).2.1
    have h2 := var_large hM1 hPI hz0 hzM _ hS
    linarith [le_abs_self Cp]
  have h := markov_dp3 hDP _ (cP x σ) x T (2 * T) (1 / 2 + |Cp|) (η' * V) ⌊V / (2 * A)⌋₊
    (by linarith) (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) hD (by positivity) (by linarith)
  have hg := expo_bound hκ hA0 hV0 hη' (by positivity) hD₂
  have hT3 : 0 ≤ 3 * T := by linarith
  have e : 3 * (2 * T - T) = 3 * T := by ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_left hg hT3)

/-- Prime squares (after the change of variables `u = 2t`): exponential bound. -/
lemma bound_sq (hDP : DirichletPolyMoment) {κ A η' T V x σ : ℝ}
    (hκ : 0 < κ) (hA0 : 0 < A) (hV0 : 0 < V) (hη' : 0 < η') (hT0 : 0 ≤ T)
    (hx2 : 2 ≤ x) (hσ : 1 / 2 ≤ σ)
    (hxm : x ^ (2 * ⌊V / (2 * A)⌋₊) ≤ T)
    (hD₃ : 2 ≤ 2 * A * η' ^ 2 * V * Real.exp (-(2 * A * κ))) :
    volume.real ((fun t : ℝ => 2 * t) ⁻¹' {u : ℝ | u ∈ Set.Icc (2 * T) (2 * (2 * T)) ∧
        η' * V ≤ ‖dpoly (primesUpTo (Real.sqrt x)) (cQ x σ) u‖})
      ≤ 3 * T * (Real.exp (2 * A * κ) * Real.exp (-κ * V)) := by
  have hx0 : 0 ≤ x := by linarith
  have hS : ∀ p ∈ primesUpTo (Real.sqrt x), p.Prime ∧ (p:ℝ) ≤ x := fun p hp => by
    have hp' := (mem_primesUpTo (Real.sqrt_nonneg x)).1 hp
    refine ⟨hp'.1, ?_⟩
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp'.1.one_le
    have h1 := pow_le_pow_left₀ (by linarith) hp'.2 2
    rw [Real.sq_sqrt hx0] at h1
    nlinarith
  have hD : ∑ p ∈ primesUpTo (Real.sqrt x), ‖cQ x σ p‖ ^ 2 ≤ 2 := by
    have h1 : ∑ p ∈ primesUpTo (Real.sqrt x), ‖cQ x σ p‖ ^ 2
        ≤ ∑ p ∈ primesUpTo (Real.sqrt x), ((p:ℝ) ^ 2)⁻¹ :=
      Finset.sum_le_sum fun p hp =>
        norm_cQ_sq_le hx2 hσ ((mem_primesUpTo (Real.sqrt_nonneg x)).1 hp).1
          ((mem_primesUpTo (Real.sqrt_nonneg x)).1 hp).2
    exact h1.trans (var_sq _)
  have h := markov_dp3 hDP _ (cQ x σ) x (2 * T) (2 * (2 * T)) 2 (η' * V) ⌊V / (2 * A)⌋₊
    (by linarith) hS hD (by positivity) (by linarith)
  have hg := expo_bound hκ hA0 hV0 hη' (by norm_num) hD₃
  rw [measureReal_def, Real.volume_preimage_mul_left (by norm_num), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]
  have e : 3 * (2 * (2 * T) - 2 * T) = 6 * T := by ring
  rw [e] at h
  have hT6 : 0 ≤ 6 * T := by linarith
  have h' := h.trans (mul_le_mul_of_nonneg_left hg hT6)
  have habs : |(2:ℝ)⁻¹| = 1 / 2 := by norm_num [abs_of_pos]
  rw [habs]
  linarith

/-- The union bound, as an inclusion of sets. -/
lemma union_sub {θ η' A C₀ T V x σ z : ℝ} (hV0 : 0 < V)
    (hθeq : θ + 2 * η' + 1 / A + η' ≤ 1) (hVC : C₀ ≤ η' * V)
    (hlTx : Real.log T / Real.log x = V / A)
    (hpw : ∀ t : ℝ, T ≤ t → t ≤ 2 * T → Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖ →
      V ≤ (dpoly (primesUpTo x) (cP x σ) t).re
        + (dpoly (primesUpTo (Real.sqrt x)) (cQ x σ) (2 * t)).re
        + Real.log T / Real.log x + C₀) :
    {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖}
      ⊆ {t : ℝ | t ∈ Set.Icc T (2 * T) ∧
            θ * V ≤ ‖dpoly ((primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z)) (cP x σ) t‖}
        ∪ ({t : ℝ | t ∈ Set.Icc T (2 * T) ∧
            η' * V ≤ ‖dpoly ((primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z)) (cP x σ) t‖}
          ∪ ((fun t : ℝ => 2 * t) ⁻¹' {u : ℝ | u ∈ Set.Icc (2 * T) (2 * (2 * T)) ∧
            η' * V ≤ ‖dpoly (primesUpTo (Real.sqrt x)) (cQ x σ) u‖})) := by
  rintro t ⟨ht, hexp⟩
  by_contra hne
  rw [Set.mem_union, Set.mem_union, not_or, not_or] at hne
  obtain ⟨h1, h2, h3⟩ := hne
  have h1' : ‖dpoly ((primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z)) (cP x σ) t‖ < θ * V := by
    by_contra hc; exact h1 ⟨ht, not_lt.1 hc⟩
  have h2' : ‖dpoly ((primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z)) (cP x σ) t‖
      < η' * V := by
    by_contra hc; exact h2 ⟨ht, not_lt.1 hc⟩
  have h3' : ‖dpoly (primesUpTo (Real.sqrt x)) (cQ x σ) (2 * t)‖ < η' * V := by
    by_contra hc
    refine h3 ⟨⟨?_, ?_⟩, not_lt.1 hc⟩
    · linarith [ht.1]
    · linarith [ht.2]
  have h := hpw t ht.1 ht.2 hexp
  rw [dpoly_split (primesUpTo x) (cP x σ) (fun p : ℕ => (p:ℝ) ≤ z) t, Complex.add_re, hlTx] at h
  have r1 := Complex.re_le_norm (dpoly ((primesUpTo x).filter (fun p : ℕ => (p:ℝ) ≤ z)) (cP x σ) t)
  have r2 := Complex.re_le_norm
    (dpoly ((primesUpTo x).filter (fun p : ℕ => ¬ (p:ℝ) ≤ z)) (cP x σ) t)
  have r3 := Complex.re_le_norm (dpoly (primesUpTo (Real.sqrt x)) (cQ x σ) (2 * t))
  have e : (θ + 2 * η' + 1 / A + η') * V = θ * V + 2 * (η' * V) + V / A + η' * V := by ring
  have e2 := mul_le_mul_of_nonneg_right hθeq hV0.le
  rw [e] at e2
  linarith

/-- Measure of a set covered by three subsets of a compact interval. -/
lemma measure_three {a b : ℝ} {S E₁ E₂ E₃ : Set ℝ} (hsub : S ⊆ E₁ ∪ (E₂ ∪ E₃))
    (h1 : E₁ ⊆ Set.Icc a b) (h2 : E₂ ⊆ Set.Icc a b) (h3 : E₃ ⊆ Set.Icc a b) :
    volume.real S ≤ volume.real E₁ + (volume.real E₂ + volume.real E₃) := by
  have hfin : volume (E₁ ∪ (E₂ ∪ E₃)) ≠ ⊤ :=
    ((measure_mono (Set.union_subset h1 (Set.union_subset h2 h3))).trans_lt
      measure_Icc_lt_top).ne
  have hA := measureReal_mono hsub hfin
  have hB := measureReal_union_le (μ := volume) E₁ (E₂ ∪ E₃)
  have hC := measureReal_union_le (μ := volume) E₂ E₃
  linarith

end ZetaMoments.LDc
