/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.LDc.Bounds

@[expose] public section

/-!
# LDc: the measure bound for `V < 2 log T` with abstract parameters

One uniform argument (no split into ranges of `V`): `x = T^(A/V)`, `z = x^(1/M)`, `M = 2AB`,
small primes with moment order `⌊min((θV)²/W⁺, BV)⌋`, large primes and prime squares with
moment order `⌊V/(2A)⌋`.
-/

namespace ZetaMoments.LDc
open MeasureTheory Complex

/-- Facts about `x = T^(A/V)` and `z = T^(A/(VM))`. -/
lemma params {A B M T V : ℝ} (hA : 2 ≤ A) (hB : 1 ≤ B) (hMdef : M = 2 * A * B)
    (hT : 2 ≤ T) (hV2 : V < 2 * Real.log T) (hVA : A / 2 ≤ V) :
    2 ≤ T ^ (A / V) ∧ T ^ (A / V) ≤ T ^ 2 ∧ Real.log T / Real.log (T ^ (A / V)) = V / A ∧
    0 < T ^ (A / (V * M)) ∧ (T ^ (A / (V * M))) ^ M = T ^ (A / V) ∧ T ^ (A / (V * M)) ≤ T ^ 2 ∧
    (∀ m : ℕ, (m:ℝ) ≤ B * V → (T ^ (A / (V * M))) ^ (2 * m) ≤ T) ∧
    (T ^ (A / V)) ^ (2 * ⌊V / (2 * A)⌋₊) ≤ T ∧ 1 ≤ Real.log (T ^ (A / V)) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hV0 : 0 < V := by linarith
  have hM0 : 0 < M := by rw [hMdef]; positivity
  have hx0 : 0 < T ^ (A / V) := Real.rpow_pos_of_pos hT0 _
  have hlx : Real.log (T ^ (A / V)) = A / V * Real.log T := Real.log_rpow hT0 _
  have hlx1 : 1 ≤ Real.log (T ^ (A / V)) := by
    rw [hlx, div_mul_eq_mul_div, le_div_iff₀ hV0]
    have := mul_le_mul_of_nonneg_right hA hlT.le
    linarith
  have hAB : (1:ℝ) ≤ A * B := by
    have := mul_le_mul_of_nonneg_left hB hA0.le
    linarith
  refine ⟨?_, ?_, ?_, Real.rpow_pos_of_pos hT0 _, ?_, ?_, ?_, ?_, hlx1⟩
  · have h1 : Real.log 2 ≤ Real.log (T ^ (A / V)) := by
      have := Real.log_two_lt_d9; linarith
    exact (Real.log_le_log_iff (by norm_num) hx0).1 h1
  · rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by rw [div_le_iff₀ hV0]; linarith)
  · rw [hlx]; field_simp
  · rw [← Real.rpow_mul hT0.le]; congr 1; field_simp
  · rw [← Real.rpow_two]
    refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
    rw [div_le_iff₀ (by positivity), hMdef]
    have h1 : (1:ℝ) ≤ V := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ A * B by positivity)
    have h3 : A ≤ A * B := by
      have := mul_le_mul_of_nonneg_left hB hA0.le
      linarith
    linarith
  · intro m hm
    refine rpow_pow_le hT1 _ ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity), hMdef]
    push_cast
    have := mul_le_mul_of_nonneg_left hm hA0.le
    linarith
  · refine rpow_pow_le hT1 _ ?_
    have hm₂le : ((⌊V / (2 * A)⌋₊ : ℕ) : ℝ) ≤ V / (2 * A) := Nat.floor_le (by positivity)
    rw [div_mul_eq_mul_div, div_le_one hV0]
    push_cast
    have := mul_le_mul_of_nonneg_left hm₂le (show (0:ℝ) ≤ 2 * A by positivity)
    rw [mul_div_cancel₀ _ (show (2 * A) ≠ 0 by positivity)] at this
    linarith

lemma core (hDP : DirichletPolyMoment) {κ η A η' δ θ B M Cm Cp C₀ c₁ T V : ℝ}
    (hκ : 0 < κ) (hA : 2 ≤ A) (hη' : 0 < η') (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hθ : 0 < θ)
    (hθeq : θ + 2 * η' + 1 / A + η' ≤ 1)
    (hB : 1 ≤ B) (hMdef : M = 2 * A * B)
    (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + Cm)
    (hPI : ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (primesUpTo (y ^ M)).filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p ≤ Cp)
    (hpw : ∀ t x : ℝ, T ≤ t → t ≤ 2 * T → 2 ≤ x → x ≤ T ^ 2 →
      Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖ →
      V ≤ (dpoly (primesUpTo x) (cP x (1 / 2 + 1 / Real.log x)) t).re
        + (dpoly (primesUpTo (Real.sqrt x)) (cQ x (1 / 2 + 1 / Real.log x)) (2 * t)).re
        + Real.log T / Real.log x + C₀)
    (hT : 2 ≤ T) (hW : 0 < Real.log (Real.log T))
    (hc₁ : c₁ = Real.log 2 + |Cm|)
    (hgauss : (1 - η) * (Real.log (Real.log T) + c₁) ≤ (1 - δ) * θ ^ 2 * Real.log (Real.log T))
    (hκB : κ ≤ (1 - δ) * B)
    (hV2 : V < 2 * Real.log T) (hVA : A / 2 ≤ V) (hVC : C₀ ≤ η' * V)
    (hD₂ : 1 / 2 + |Cp| ≤ 2 * A * η' ^ 2 * V * Real.exp (-(2 * A * κ)))
    (hD₃ : 2 ≤ 2 * A * η' ^ 2 * V * Real.exp (-(2 * A * κ))) :
    volume.real {t : ℝ | t ∈ Set.Icc T (2 * T) ∧ Real.exp V ≤ ‖riemannZeta (1 / 2 + t * I)‖}
      ≤ (3 * (Real.exp 2 / δ) + 6 * Real.exp (2 * A * κ)) * T *
        (Real.exp (-(1 - η) * V ^ 2 / Real.log (Real.log T)) + Real.exp (-κ * V)) := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hT0 : 0 < T := by linarith
  have hV0 : 0 < V := by linarith
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    have := mul_le_mul_of_nonneg_left hB hA0.le
    linarith
  obtain ⟨hx2, hxT, hlTx, hz0, hzM, hzT, hzpow, hxm, hlx1⟩ := params hA hB hMdef hT hV2 hVA
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = T ^ (A / V) := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ℝ, z = T ^ (A / (V * M)) := ⟨_, rfl⟩
  rw [← hxdef] at hx2 hxT hlTx hzM hxm hlx1
  rw [← hzdef] at hz0 hzM hzT hzpow
  have hσ : 1 / 2 ≤ 1 / 2 + 1 / Real.log x := by
    have : 0 ≤ 1 / Real.log x := by positivity
    linarith
  have hsub := union_sub (z := z) hV0 hθeq hVC hlTx
    (fun t ht1 ht2 hexp => hpw t x ht1 ht2 hx2 hxT hexp)
  have hb₁ := bound_small hDP (η := η) hV0 hT hW hδ hδ1 hθ hB0 hMU hc₁ hgauss hκB hx2 hσ hzT hzpow
  have hb₂ := bound_large hDP hκ hA0 hV0 hη' hT0.le hM1 hPI hx2 hσ hz0 hzM.ge hxm hD₂
  have hb₃ := bound_sq hDP hκ hA0 hV0 hη' hT0.le hx2 hσ hxm hD₃
  have hunion := measure_three (a := T) (b := 2 * T) hsub (fun t ht => ht.1) (fun t ht => ht.1)
    (fun t ht => ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (-κ * V) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.exp (-(1 - η) * V ^ 2 / Real.log (Real.log T)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (2 * A * κ) := ⟨_, rfl⟩
  have hG0 : 0 < G := hG ▸ Real.exp_pos _
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  rw [← hX, ← hG] at hb₁
  rw [← hX, ← hE] at hb₂ hb₃
  rw [← hX, ← hG, ← hE]
  have key : (3 * (Real.exp 2 / δ) + 6 * E) * T * (G + X)
      = 3 * T * (Real.exp 2 / δ * (G + X)) + (3 * T * (E * X) + 3 * T * (E * X))
        + 6 * (E * T * G) := by ring
  have hpos : 0 ≤ 6 * (E * T * G) := by positivity
  rw [key]
  linarith

end ZetaMoments.LDc
