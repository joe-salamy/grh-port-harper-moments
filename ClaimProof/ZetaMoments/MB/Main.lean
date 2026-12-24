/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic

@[expose] public section

/-!
# MB: the moment bound on [0, T] from dyadic intervals, and the natural-number form

* momentBound: MomentDyadic → MomentBound.
* moment_nat_bound: MomentBound gives the bound for the normalised moment
  1/T * ∫ t in (0:ℝ)..T, ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)  (k : ℕ, natural-number power),
  which is literally the body of RiemannZetaMoments.moment of formal-conjectures.
-/

namespace ZetaMoments.MB

open Complex MeasureTheory intervalIntegral

/-- The integrand |ζ(1/2+it)|^(2k) (real power). -/
noncomputable def F (k : ℝ) (t : ℝ) : ℝ := ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)

lemma half_add_ne_one (t : ℝ) : (1 / 2 + I * t : ℂ) ≠ 1 := by
  intro h
  have h2 := congrArg Complex.re h
  simp at h2

lemma continuous_F {k : ℝ} (hk : 0 < k) : Continuous (F k) := by
  unfold F
  refine Continuous.rpow_const ?_ (fun t => Or.inr (by positivity))
  refine continuous_norm.comp ?_
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : ContinuousAt riemannZeta (1 / 2 + I * t) :=
    (differentiableAt_riemannZeta (half_add_ne_one t)).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => (1 / 2 + I * t : ℂ)) t := by fun_prop
  exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 2 + I * t : ℂ)) h1 h2

lemma F_nonneg (k t : ℝ) : 0 ≤ F k t := by
  unfold F; positivity

/-- **MB.** The moment bound on [0, T] follows from the bound on dyadic intervals. -/
theorem momentBound (hMD : ZetaMoments.MomentDyadic) : ZetaMoments.MomentBound := by
  intro k ε hk hε
  obtain ⟨C, T₀, hC⟩ := hMD k ε hk hε
  have he0 : 0 < k ^ 2 + ε := by positivity
  generalize k ^ 2 + ε = e at hC he0 ⊢
  obtain ⟨C', hC'def⟩ : ∃ C' : ℝ, C' = max C 0 := ⟨_, rfl⟩
  have hCC' : C ≤ C' := hC'def ▸ le_max_left _ _
  have hC'0 : 0 ≤ C' := hC'def ▸ le_max_right _ _
  obtain ⟨T₁, hT₁def⟩ : ∃ T₁ : ℝ, T₁ = max T₀ 1 := ⟨_, rfl⟩
  have hT₀T₁ : T₀ ≤ T₁ := hT₁def ▸ le_max_left _ _
  have hT₁ : 1 ≤ T₁ := hT₁def ▸ le_max_right _ _
  have hcont := continuous_F hk
  have hint : ∀ a b : ℝ, IntervalIntegrable (F k) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hF0 : ∀ t, 0 ≤ F k t := F_nonneg k
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∫ t in (0:ℝ)..(2 * T₁), F k t := ⟨_, rfl⟩
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∫ t in (0:ℝ)..a, F k t ≤ ∫ t in (0:ℝ)..b, F k t := by
    intro a b ha hab
    have h1 := integral_add_adjacent_intervals (hint 0 a) (hint a b)
    have h2 : 0 ≤ ∫ t in a..b, F k t := integral_nonneg hab (fun t _ => hF0 t)
    linarith
  have hM0 : 0 ≤ M := by
    rw [hMdef]; exact integral_nonneg (by linarith) (fun t _ => hF0 t)
  -- the dyadic bound, in terms of F
  have hdy : ∀ T : ℝ, T₁ ≤ T → ∫ t in T..(2 * T), F k t ≤ C' * T * Real.log T ^ e := by
    intro T hT
    have h1 : ∫ t in T..(2 * T), F k t
        = ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      show ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k) = ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k)
      rw [mul_comm I (t : ℂ)]
    rw [h1]
    refine (hC T (hT₀T₁.trans hT)).trans ?_
    have hT1 : 1 ≤ T := hT₁.trans hT
    have hL : 0 ≤ Real.log T ^ e := Real.rpow_nonneg (Real.log_nonneg hT1) _
    have hTL : 0 ≤ T * Real.log T ^ e := mul_nonneg (by linarith) hL
    calc C * T * Real.log T ^ e = C * (T * Real.log T ^ e) := by ring
      _ ≤ C' * (T * Real.log T ^ e) := mul_le_mul_of_nonneg_right hCC' hTL
      _ = C' * T * Real.log T ^ e := by ring
  have hbase : ∀ T : ℝ, 1 ≤ T → T ≤ 2 * T₁ →
      ∫ t in (0:ℝ)..T, F k t ≤ M + 2 * C' * T * Real.log T ^ e := by
    intro T hT hT2
    have h1 := hmono T (2 * T₁) (by linarith) hT2
    have hL : 0 ≤ Real.log T ^ e := Real.rpow_nonneg (Real.log_nonneg hT) _
    have h2 : 0 ≤ 2 * C' * T * Real.log T ^ e :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC'0) (by linarith)) hL
    rw [← hMdef] at h1
    linarith
  have hind : ∀ n : ℕ, ∀ T : ℝ, 1 ≤ T → T ≤ 2 ^ n * (2 * T₁) →
      ∫ t in (0:ℝ)..T, F k t ≤ M + 2 * C' * T * Real.log T ^ e := by
    intro n
    induction n with
    | zero =>
      intro T hT hTn
      exact hbase T hT (by simpa using hTn)
    | succ n ih =>
      intro T hT hTn
      by_cases hsmall : T ≤ 2 * T₁
      · exact hbase T hT hsmall
      · rw [not_le] at hsmall
        have hT2 : T₁ ≤ T / 2 := by linarith
        have hT2' : 1 ≤ T / 2 := hT₁.trans hT2
        have h1 := ih (T / 2) hT2' (by rw [pow_succ] at hTn; linarith)
        have h2 := hdy (T / 2) hT2
        rw [show 2 * (T / 2) = T by ring] at h2
        have hadd := integral_add_adjacent_intervals (hint 0 (T / 2)) (hint (T / 2) T)
        have hlog : Real.log (T / 2) ^ e ≤ Real.log T ^ e :=
          Real.rpow_le_rpow (Real.log_nonneg hT2')
            (Real.log_le_log (by linarith) (by linarith)) he0.le
        have hCT : 0 ≤ C' * T := mul_nonneg hC'0 (by linarith)
        have h3 : C' * T * Real.log (T / 2) ^ e ≤ C' * T * Real.log T ^ e :=
          mul_le_mul_of_nonneg_left hlog hCT
        have h4 : 0 ≤ C' * T * Real.log T ^ e :=
          mul_nonneg hCT (Real.rpow_nonneg (Real.log_nonneg hT) _)
        linarith
  refine ⟨M / (2 * Real.log 2 ^ e) + 2 * C', fun T hT => ?_⟩
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hT₁pos : (0:ℝ) < 2 * T₁ := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (2 * T₁)) (one_lt_two (α := ℝ))
  have hTn : T ≤ 2 ^ n * (2 * T₁) := by
    rw [div_lt_iff₀ hT₁pos] at hn; exact hn.le
  have h := hind n T hT1 hTn
  have hL2 : 0 < Real.log 2 ^ e := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hLT : Real.log 2 ^ e ≤ Real.log T ^ e :=
    Real.rpow_le_rpow (Real.log_nonneg one_le_two) (Real.log_le_log two_pos hT) he0.le
  have hg : 2 * Real.log 2 ^ e ≤ T * Real.log T ^ e :=
    mul_le_mul hT hLT hL2.le (by linarith)
  have hMle : M ≤ M / (2 * Real.log 2 ^ e) * (T * Real.log T ^ e) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hg hM0
  have hring : (M / (2 * Real.log 2 ^ e) + 2 * C') * T * Real.log T ^ e
      = M / (2 * Real.log 2 ^ e) * (T * Real.log T ^ e) + 2 * C' * T * Real.log T ^ e := by
    ring
  calc ∫ t in (0:ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)
      ≤ M + 2 * C' * T * Real.log T ^ e := h
    _ ≤ (M / (2 * Real.log 2 ^ e) + 2 * C') * T * Real.log T ^ e := by
      rw [hring]; linarith

/-- Verbatim copy of the body of RiemannZetaMoments.moment
(formal-conjectures, FormalConjectures/Paper/RiemannZetaMoments.lean). -/
noncomputable def moment (k : ℕ) (T : ℝ) : ℝ :=
  1/T * ∫ t in (0 : ℝ)..(T), ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)

/-- The moment bound for natural k, for the formal-conjectures normalised moment
(natural-number power). -/
theorem moment_nat_bound (hMB : ZetaMoments.MomentBound) :
    ∀ (k : ℕ) (ε : ℝ), 0 < k → 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * k)
        ≤ C * Real.log T ^ ((k : ℝ) ^ 2 + ε) := by
  intro k ε hk hε
  obtain ⟨C, hC⟩ := hMB (k : ℝ) ε (by exact_mod_cast hk) hε
  refine ⟨C, fun T hT => ?_⟩
  have h := hC T hT
  have hEq : (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * k))
      = ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * (k : ℝ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    show ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * k)
      = ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * (k : ℝ))
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [hEq]
  have hT0 : 0 < T := by linarith
  calc 1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * (k : ℝ))
      ≤ 1 / T * (C * T * Real.log T ^ ((k : ℝ) ^ 2 + ε)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * Real.log T ^ ((k : ℝ) ^ 2 + ε) := by field_simp

/-- The same statement through the definition `moment`. -/
theorem moment_le (hMB : ZetaMoments.MomentBound) (k : ℕ) (ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → moment k T ≤ C * Real.log T ^ ((k : ℝ) ^ 2 + ε) :=
  moment_nat_bound hMB k ε hk hε

end ZetaMoments.MB

#print axioms ZetaMoments.MB.momentBound
#print axioms ZetaMoments.MB.moment_nat_bound
#print axioms ZetaMoments.MB.moment_le
