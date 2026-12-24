/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Total
public import ClaimProof.ZetaMoments.HDa.Build

@[expose] public section

namespace ZetaMoments.HDa

open Complex

/-- Harper's sharp conditional moment bound on dyadic intervals, from the pointwise bound for
log |ζ| (hLZ), the mean value theorem (hHM), Soundararajan's bound with ε (hMB), and the
elementary prime-sum inputs. -/
theorem harperDyadic (hLZ : ZetaMoments.LogZetaUpperBound) (hSP : ZetaMoments.SoundPolySplit)
    (hMU : ZetaMoments.MertensUpper) (hPI : ZetaMoments.PrimeRecipInterval)
    (hDP : ZetaMoments.DirichletPolyMoment) (hMB : ZetaMoments.MomentBound)
    (hHM : ZetaMoments.HarperMeanValue) : ZetaMoments.HarperDyadic := by
  intro k hk
  obtain ⟨C, hC⟩ := hHM k hk
  have hC' : HMk k C := hC
  obtain ⟨CMU0, hMU0⟩ := hMU
  obtain ⟨CMU, hCMU⟩ : ∃ CMU : ℝ, CMU = max CMU0 0 := ⟨_, rfl⟩
  have hCMU0 : 0 ≤ CMU := by rw [hCMU]; exact le_max_right _ _
  have hCMU1 : CMU0 ≤ CMU := by rw [hCMU]; exact le_max_left _ _
  have hMU' : ∀ x : ℝ, 2 ≤ x →
      ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + CMU :=
    fun x hx => by have := hMU0 x hx; linarith
  obtain ⟨C₁, T₁, _, hpw⟩ := pointwise hLZ hSP
  obtain ⟨P0, hP0⟩ := hPI 4 (by norm_num)
  have hP' : ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (primesUpTo (y ^ (4 : ℝ))).filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p
        ≤ max P0 0 :=
    fun y hy => (hP0 y hy).trans (le_max_left _ _)
  obtain ⟨CMB, hCMB0, hCMB⟩ := int_zeta_sq_le hMB hk
  obtain ⟨K, hK2, hK8, hKP⟩ := exists_K k (le_max_right P0 0)
  obtain ⟨c₀, hc0, hc1, hc2, hc3⟩ := exists_c0 hk (by linarith : 0 < K)
  refine ⟨(Real.exp (2 * k * (4 / c₀ ^ 2 + C₁ + 1)) * Real.exp 2
            + Real.exp (2 * k * (C₁ + 1)) * Real.exp 2 * (2 * c₀))
            * (Real.exp (k ^ 2 * CMU + |C|) + 1)
          + CMB + (1 + 3 * Real.exp (4 * k ^ 2 + 2)),
    max T₁ (Real.exp (Real.exp
      (5 + 24 * (4 * k ^ 2 + 2) + 96 * (1 + 8 * k) + CMU + 1 / c₀))), ?_⟩
  intro T hT
  have hT1 : T₁ ≤ T := (le_max_left _ _).trans hT
  obtain ⟨c, hck, hcK, hcc, hcT, hWc⟩ :=
    exists_ctx hk hK2 hc0 hc1 hc2 hc3 hCMU0 ((le_max_right _ _).trans hT)
  subst hck hcK hcc hcT
  have h := c.total (C₁ := C₁) hC' hMU' hDP hCMU0 hWc (le_max_right P0 0) hKP (c.pri hP') hK8
    (hCMB c.T c.T_ge)
    (fun t ht j hj => hpw c.T t (c.x j) hT1 ht.1 ht.2 (c.x_ge j) (c.x_le_sq hj))
  exact h.trans (c.final_bound hCMB0)

end ZetaMoments.HDa

#print axioms ZetaMoments.HDa.harperDyadic
