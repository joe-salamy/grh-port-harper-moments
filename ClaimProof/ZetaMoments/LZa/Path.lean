/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# LZa: generic calculus helpers along the horizontal path `u ↦ u + i t`
-/

namespace ZetaMoments.LZa

open Complex Filter Topology

/-- The point `σ + i t`. -/
noncomputable def pt (t σ : ℝ) : ℂ := (σ : ℂ) + t * I

@[simp] lemma pt_re (t σ : ℝ) : (pt t σ).re = σ := by simp [pt]
@[simp] lemma pt_im (t σ : ℝ) : (pt t σ).im = t := by simp [pt]

lemma pt_ne_one {t : ℝ} (ht : t ≠ 0) (σ : ℝ) : pt t σ ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact ht this

lemma hasDerivAt_re_comp_pt {g : ℂ → ℂ} {g' : ℂ} {t σ : ℝ} (h : HasDerivAt g g' (pt t σ)) :
    HasDerivAt (fun u : ℝ => (g (pt t u)).re) g'.re σ :=
  (HasDerivAt.comp_add_const (σ : ℂ) (t * I) h).real_of_complex

lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Set.Icc a b, HasDerivAt f (f' u) u) (h0 : ∀ u ∈ Set.Icc a b, 0 ≤ f' u) :
    f a ≤ f b := by
  have hmono : MonotoneOn f (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun u hu => (h u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (h u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(h u (interior_subset hu)).deriv]
      exact h0 u (interior_subset hu)
  exact hmono (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab

lemma tendsto_rpow_const_sub {x : ℝ} (hx : 1 < x) (c : ℝ) :
    Tendsto (fun σ : ℝ => x ^ (c - σ)) atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have h1 : Tendsto (fun σ : ℝ => Real.log x * (c - σ)) atTop atBot := by
    apply Tendsto.const_mul_atBot hlog
    have : Tendsto (fun σ : ℝ => -σ + c) atTop atBot :=
      tendsto_atBot_add_const_right _ _ tendsto_neg_atTop_atBot
    refine this.congr fun σ => ?_
    ring
  have := Real.tendsto_exp_atBot.comp h1
  refine this.congr fun σ => ?_
  simp [Real.rpow_def_of_pos hx0]

lemma hasDerivAt_rpow_const_sub {x : ℝ} (hx : 0 < x) (c σ : ℝ) :
    HasDerivAt (fun u : ℝ => x ^ (c - u)) (-(Real.log x) * x ^ (c - σ)) σ := by
  have h1 : HasDerivAt (fun u : ℝ => Real.log x * (c - u)) (Real.log x * (-1)) σ :=
    ((hasDerivAt_id σ).const_sub c).const_mul _
  have h2 := h1.exp
  have e : (fun u : ℝ => x ^ (c - u)) = fun u => Real.exp (Real.log x * (c - u)) := by
    funext u; rw [Real.rpow_def_of_pos hx]
  rw [e]
  convert h2 using 1
  rw [Real.rpow_def_of_pos hx]
  ring

end ZetaMoments.LZa
