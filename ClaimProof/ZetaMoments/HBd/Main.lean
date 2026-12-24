/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic

@[expose] public section

/-!
# HBd: Harper's bound on [0, T] from dyadic intervals, and consequences

* dyadic_sum: the dyadic summation for an arbitrary exponent e ≥ 0 of log T
  (generalises the core of ZetaMoments/MB/Main.lean).
* harperBound: HarperDyadic → HarperBound.
* momentBound_of_harperBound: HarperBound → MomentBound (Soundararajan's ε-version).
* harper_moment_nat_bound: HarperBound gives the bound for the normalised moment
  1/T * ∫ t in (0:ℝ)..T, ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)  (k : ℕ, natural-number power),
  which is literally the body of RiemannZetaMoments.moment of formal-conjectures.
-/

namespace ZetaMoments.HBd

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

/-- Dyadic summation with an arbitrary exponent e ≥ 0 of log T: a bound on [T, 2T] for all
large T gives the bound on [0, T] for all T ≥ 2, with a nonnegative constant. -/
theorem dyadic_sum {k e : ℝ} (hk : 0 < k) (he0 : 0 ≤ e)
    (h : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T * Real.log T ^ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k) ≤ C * T * Real.log T ^ e := by
  obtain ⟨C, T₀, hC⟩ := h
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
            (Real.log_le_log (by linarith) (by linarith)) he0
        have hCT : 0 ≤ C' * T := mul_nonneg hC'0 (by linarith)
        have h3 : C' * T * Real.log (T / 2) ^ e ≤ C' * T * Real.log T ^ e :=
          mul_le_mul_of_nonneg_left hlog hCT
        have h4 : 0 ≤ C' * T * Real.log T ^ e :=
          mul_nonneg hCT (Real.rpow_nonneg (Real.log_nonneg hT) _)
        linarith
  have hL2 : 0 < Real.log 2 ^ e := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨M / (2 * Real.log 2 ^ e) + 2 * C', by positivity, fun T hT => ?_⟩
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hT₁pos : (0:ℝ) < 2 * T₁ := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (2 * T₁)) (one_lt_two (α := ℝ))
  have hTn : T ≤ 2 ^ n * (2 * T₁) := by
    rw [div_lt_iff₀ hT₁pos] at hn; exact hn.le
  have h := hind n T hT1 hTn
  have hLT : Real.log 2 ^ e ≤ Real.log T ^ e :=
    Real.rpow_le_rpow (Real.log_nonneg one_le_two) (Real.log_le_log two_pos hT) he0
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

/-- **HB.** Harper's bound on [0, T] follows from the bound on dyadic intervals. -/
theorem harperBound (hHD : ZetaMoments.HarperDyadic) : ZetaMoments.HarperBound := by
  intro k hk
  obtain ⟨C, -, hC⟩ := dyadic_sum hk (sq_nonneg k) (hHD k hk)
  exact ⟨C, hC⟩

/-- The ε-version on [0, T] from dyadic intervals (the same core; reproves MB.momentBound). -/
theorem momentBound_of_momentDyadic (hMD : ZetaMoments.MomentDyadic) : ZetaMoments.MomentBound := by
  intro k ε hk hε
  obtain ⟨C, -, hC⟩ := dyadic_sum hk (by positivity : (0:ℝ) ≤ k ^ 2 + ε) (hMD k ε hk hε)
  exact ⟨C, hC⟩

/-- Harper's bound implies Soundararajan's ε-version:
(log T)^(k²) ≤ (log 2)^(-ε) (log T)^(k²+ε) for T ≥ 2. -/
theorem momentBound_of_harperBound (hHB : ZetaMoments.HarperBound) : ZetaMoments.MomentBound := by
  intro k ε hk hε
  obtain ⟨C, hC⟩ := hHB k hk
  refine ⟨max C 0 * Real.log 2 ^ (-ε), fun T hT => ?_⟩
  have h := hC T hT
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos hT
  have hlT0 : 0 < Real.log T := hl2.trans_le hlT
  have hT0 : (0:ℝ) ≤ T := by linarith
  have hA : 0 ≤ Real.log T ^ (k ^ 2) := Real.rpow_nonneg hlT0.le _
  have h1 : Real.log T ^ (k ^ 2 + ε) = Real.log T ^ (k ^ 2) * Real.log T ^ ε :=
    Real.rpow_add hlT0 _ _
  have h2 : Real.log 2 ^ ε ≤ Real.log T ^ ε := Real.rpow_le_rpow hl2.le hlT hε.le
  have h3 : Real.log 2 ^ (-ε) * Real.log 2 ^ ε = 1 := by
    rw [← Real.rpow_add hl2]; simp
  have h4 : 1 ≤ Real.log 2 ^ (-ε) * Real.log T ^ ε := by
    rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hl2.le _)
  have hB : 0 ≤ max C 0 * T * Real.log T ^ (k ^ 2) :=
    mul_nonneg (mul_nonneg (le_max_right _ _) hT0) hA
  calc ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * t)‖ ^ (2 * k)
      ≤ C * T * Real.log T ^ (k ^ 2) := h
    _ ≤ max C 0 * T * Real.log T ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0) hA
    _ = max C 0 * T * Real.log T ^ (k ^ 2) * 1 := by ring
    _ ≤ max C 0 * T * Real.log T ^ (k ^ 2) * (Real.log 2 ^ (-ε) * Real.log T ^ ε) :=
        mul_le_mul_of_nonneg_left h4 hB
    _ = max C 0 * Real.log 2 ^ (-ε) * T * Real.log T ^ (k ^ 2 + ε) := by rw [h1]; ring

/-- Verbatim copy of the body of RiemannZetaMoments.moment
(formal-conjectures, FormalConjectures/Paper/RiemannZetaMoments.lean). -/
noncomputable def moment (k : ℕ) (T : ℝ) : ℝ :=
  1/T * ∫ t in (0 : ℝ)..(T), ‖riemannZeta (1/2 + I * t)‖ ^ (2 * k)

/-- Harper's bound for natural k, for the formal-conjectures normalised moment
(natural-number power): moment k T ≤ C (log T)^(k²) for T ≥ 2. -/
theorem harper_moment_nat_bound (hHB : ZetaMoments.HarperBound) :
    ∀ (k : ℕ), 0 < k → ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      1 / T * ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ (2 * k)
        ≤ C * Real.log T ^ ((k : ℝ) ^ 2) := by
  intro k hk
  obtain ⟨C, hC⟩ := hHB (k : ℝ) (by exact_mod_cast hk)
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
      ≤ 1 / T * (C * T * Real.log T ^ ((k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * Real.log T ^ ((k : ℝ) ^ 2) := by field_simp

/-- The same statement through the definition `moment`. -/
theorem harper_moment_le (hHB : ZetaMoments.HarperBound) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → moment k T ≤ C * Real.log T ^ ((k : ℝ) ^ 2) :=
  harper_moment_nat_bound hHB k hk

/-- The same with a natural-number power of log T, as in the formal-conjectures statements
(T.log ^ (k ^ 2)). -/
theorem harper_moment_le_natPow (hHB : ZetaMoments.HarperBound) (k : ℕ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → moment k T ≤ C * Real.log T ^ (k ^ 2) := by
  obtain ⟨C, hC⟩ := harper_moment_le hHB k hk
  refine ⟨C, fun T hT => ?_⟩
  have h := hC T hT
  have hcast : Real.log T ^ ((k : ℝ) ^ 2) = Real.log T ^ (k ^ 2) := by
    rw [← Real.rpow_natCast (Real.log T) (k ^ 2), Nat.cast_pow]
  rwa [hcast] at h

end ZetaMoments.HBd

#print axioms ZetaMoments.HBd.harperBound
#print axioms ZetaMoments.HBd.momentBound_of_harperBound
#print axioms ZetaMoments.HBd.harper_moment_nat_bound
#print axioms ZetaMoments.HBd.harper_moment_le
#print axioms ZetaMoments.HBd.harper_moment_le_natPow
