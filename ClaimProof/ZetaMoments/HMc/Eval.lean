/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.HMc.N2
public import ClaimProof.ZetaMoments.HMc.Osc

@[expose] public section

/-!
# HMc: evaluation homomorphisms and the mean value theorem on the coefficient algebra
-/

namespace ZetaMoments.HMc

open Finset MonoidAlgebra Complex

/-- `n ↦ n^{-it}` as a monoid homomorphism. -/
noncomputable def chi (t : ℝ) : ℕ →* ℂ where
  toFun n := (n : ℂ) ^ (-(t * I))
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

theorem chi_apply (t : ℝ) (n : ℕ) : chi t n = (n : ℂ) ^ (-(t * I)) := rfl

/-- Evaluation of a formal Dirichlet polynomial at `s = it`. -/
noncomputable def ev (t : ℝ) : MonoidAlgebra ℂ ℕ →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ ℕ (chi t)

theorem ev_apply (t : ℝ) (F : MonoidAlgebra ℂ ℕ) :
    ev t F = ∑ n ∈ F.coeff.support, F.coeff n * (n : ℂ) ^ (-(t * I)) := by
  rw [ev, MonoidAlgebra.lift_apply]
  rfl

theorem ev_single (t : ℝ) (n : ℕ) (c : ℂ) :
    ev t (MonoidAlgebra.single n c) = c * (n : ℂ) ^ (-(t * I)) := by
  rw [ev, MonoidAlgebra.lift_single]
  rfl

theorem chi_sq (t : ℝ) (p : ℕ) : ((p ^ 2 : ℕ) : ℂ) ^ (-(t * I)) = (p : ℂ) ^ (-(2 * t * I)) := by
  have h := map_pow (chi t) p 2
  have h2 : (-(2 * t * I) : ℂ) = (-(t * I)) * ((2 : ℕ) : ℂ) := by push_cast; ring
  rw [h2, Complex.cpow_mul_nat]
  exact h

/-- Sum of the coefficients. -/
noncomputable def eps0 : MonoidAlgebra ℝ ℕ →ₐ[ℝ] ℝ := MonoidAlgebra.lift ℝ ℝ ℕ 1

/-- Sum of the coefficients weighted by `n`. -/
noncomputable def eps1 : MonoidAlgebra ℝ ℕ →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ ℝ ℕ ((Nat.castRingHom ℝ : ℕ →+* ℝ) : ℕ →* ℝ)

theorem eps0_single (n : ℕ) (c : ℝ) : eps0 (MonoidAlgebra.single n c) = c := by
  simp [eps0]

theorem eps1_single (n : ℕ) (c : ℝ) : eps1 (MonoidAlgebra.single n c) = c * n := by
  simp [eps1]

theorem eps0_apply (G : MonoidAlgebra ℝ ℕ) : eps0 G = ∑ n ∈ G.coeff.support, G.coeff n := by
  rw [eps0, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum]

theorem eps1_apply (G : MonoidAlgebra ℝ ℕ) :
    eps1 G = ∑ n ∈ G.coeff.support, G.coeff n * n := by
  rw [eps1, MonoidAlgebra.lift_apply]
  simp [Finsupp.sum]

section
variable {F : MonoidAlgebra ℂ ℕ} {G : MonoidAlgebra ℝ ℕ}

theorem Maj.sum_norm_le (h : Maj F G) : ∑ n ∈ F.coeff.support, ‖F.coeff n‖ ≤ eps0 G := by
  rw [eps0_apply]
  calc ∑ n ∈ F.coeff.support, ‖F.coeff n‖
      ≤ ∑ n ∈ F.coeff.support, G.coeff n := Finset.sum_le_sum fun n _ => h n
    _ ≤ ∑ n ∈ G.coeff.support, G.coeff n :=
        Finset.sum_le_sum_of_subset_of_nonneg h.support_subset fun n _ _ => h.nonneg n

theorem Maj.sum_weighted_le (h : Maj F G) :
    ∑ n ∈ F.coeff.support, (n : ℝ) * ‖F.coeff n‖ ≤ eps1 G := by
  rw [eps1_apply]
  calc ∑ n ∈ F.coeff.support, (n : ℝ) * ‖F.coeff n‖
      ≤ ∑ n ∈ F.coeff.support, G.coeff n * n := Finset.sum_le_sum fun n _ => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (h n) (Nat.cast_nonneg n)
    _ ≤ ∑ n ∈ G.coeff.support, G.coeff n * n :=
        Finset.sum_le_sum_of_subset_of_nonneg h.support_subset fun n _ _ =>
          mul_nonneg (h.nonneg n) (Nat.cast_nonneg n)

/-- Mean value theorem: diagonal `N2` of a majorant plus an off-diagonal term given by two
algebra homomorphisms of the majorant. -/
theorem mean_value {S : Finset ℕ} (h : Maj F G) (hS : Smooth S G) {A B : ℝ} (hAB : A ≤ B) :
    ∫ t in A..B, ‖ev t F‖ ^ 2 ≤ (B - A) * N2 G + 2 * eps1 G * eps0 G := by
  simp_rw [ev_apply]
  have hT : ∀ n ∈ F.coeff.support, n ≠ 0 := fun n hn => (hS n (h.support_subset hn)).1
  refine (dirichlet_mean_value F.coeff.support hT (fun n => F.coeff n) A B).trans ?_
  have h0 : 0 ≤ ∑ n ∈ F.coeff.support, ‖F.coeff n‖ := Finset.sum_nonneg fun n _ => norm_nonneg _
  have h1 : 0 ≤ ∑ n ∈ F.coeff.support, (n : ℝ) * ‖F.coeff n‖ :=
    Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
  have h1' : 0 ≤ eps1 G := h1.trans h.sum_weighted_le
  refine add_le_add (mul_le_mul_of_nonneg_left h.sum_sq_le (sub_nonneg.mpr hAB)) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left h.sum_weighted_le (by norm_num)) h.sum_norm_le h0
    (mul_nonneg (by norm_num) h1')

end

end ZetaMoments.HMc
