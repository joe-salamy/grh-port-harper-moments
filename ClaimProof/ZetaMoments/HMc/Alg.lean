/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# HMc: coefficient algebra of finite Dirichlet polynomials

`MonoidAlgebra 𝕜 ℕ` (ℕ multiplicative), coefficientwise majorants, truncated exponentials.
-/

namespace ZetaMoments.HMc

open Finset MonoidAlgebra

/-- Coefficientwise majorant. -/
def Maj {𝕜 : Type*} [RCLike 𝕜] (F : MonoidAlgebra 𝕜 ℕ) (G : MonoidAlgebra ℝ ℕ) : Prop :=
  ∀ n, ‖F.coeff n‖ ≤ G.coeff n

/-- Nonnegative coefficients. -/
def Nonneg (G : MonoidAlgebra ℝ ℕ) : Prop := ∀ n, 0 ≤ G.coeff n

section
variable {𝕜 : Type*} [RCLike 𝕜] {F F' : MonoidAlgebra 𝕜 ℕ} {G G' H : MonoidAlgebra ℝ ℕ}

theorem Maj.nonneg (h : Maj F G) : Nonneg G := fun n => (norm_nonneg _).trans (h n)

theorem maj_self (h : Nonneg G) : Maj G G := fun n => by rw [Real.norm_of_nonneg (h n)]

theorem maj_zero_left (h : Nonneg G) : Maj (0 : MonoidAlgebra 𝕜 ℕ) G := fun n => by simpa using h n

theorem Maj.zero : Maj (0 : MonoidAlgebra 𝕜 ℕ) 0 := fun n => by simp

theorem Maj.trans (h : Maj F G) (h' : Maj G G') : Maj F G' := fun n =>
  (h n).trans ((le_abs_self _).trans (h' n))

theorem Maj.add (h : Maj F G) (h' : Maj F' G') : Maj (F + F') (G + G') := fun n => by
  rw [coeff_add, coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (h n) (h' n))

theorem Maj.sum {ι : Type*} (s : Finset ι) {f : ι → MonoidAlgebra 𝕜 ℕ} {g : ι → MonoidAlgebra ℝ ℕ}
    (h : ∀ i ∈ s, Maj (f i) (g i)) : Maj (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Maj.zero (𝕜 := 𝕜))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Maj.single {c : 𝕜} {r : ℝ} (n : ℕ) (h : ‖c‖ ≤ r) :
    Maj (MonoidAlgebra.single n c) (MonoidAlgebra.single n r) := fun m => by
  rw [coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs
  · exact h
  · simp

theorem coeff_mul_of_subset {R : Type*} [Semiring R] (x y : MonoidAlgebra R ℕ) (m : ℕ)
    (s t : Finset ℕ) (hs : x.coeff.support ⊆ s) (ht : y.coeff.support ⊆ t) :
    (x * y).coeff m = ∑ a ∈ s, ∑ b ∈ t, if a * b = m then x.coeff a * y.coeff b else 0 := by
  rw [coeff_mul, Finsupp.sum_of_support_subset _ hs]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_of_support_subset _ ht]
    intro b _
    simp
  · intro a _
    simp

theorem Maj.mul (h : Maj F G) (h' : Maj F' G') : Maj (F * F') (G * G') := fun n => by
  classical
  rw [coeff_mul_of_subset F F' n (F.coeff.support ∪ G.coeff.support)
      (F'.coeff.support ∪ G'.coeff.support) subset_union_left subset_union_left,
    coeff_mul_of_subset G G' n (F.coeff.support ∪ G.coeff.support)
      (F'.coeff.support ∪ G'.coeff.support) subset_union_right subset_union_right]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul (h a) (h' b) (norm_nonneg _) (h.nonneg a)
  · simp

theorem Maj.one : Maj (1 : MonoidAlgebra 𝕜 ℕ) 1 := by
  rw [one_def, one_def]
  exact Maj.single 1 (by simp)

theorem Maj.pow (h : Maj F G) (n : ℕ) : Maj (F ^ n) (G ^ n) := by
  induction n with
  | zero => simpa using (Maj.one (𝕜 := 𝕜))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Maj.prod {ι : Type*} (s : Finset ι) {f : ι → MonoidAlgebra 𝕜 ℕ} {g : ι → MonoidAlgebra ℝ ℕ}
    (h : ∀ i ∈ s, Maj (f i) (g i)) : Maj (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Maj.one (𝕜 := 𝕜))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Maj.smul {c : 𝕜} {r : ℝ} (hc : ‖c‖ ≤ r) (h : Maj F G) : Maj (c • F) (r • G) := fun n => by
  rw [coeff_smul_apply, coeff_smul_apply, norm_smul, smul_eq_mul]
  exact mul_le_mul hc (h n) (norm_nonneg _) ((norm_nonneg _).trans hc)

theorem Maj.add_right (h : Maj F G) (h' : Nonneg H) : Maj F (G + H) := fun n => by
  rw [coeff_add, Finsupp.add_apply]
  linarith [h n, h' n]

end

/-- Truncated exponential (Taylor polynomial of degree `J`) in a `𝕜`-algebra. -/
noncomputable def expT (𝕜 : Type*) [Field 𝕜] {A : Type*} [Semiring A] [Algebra 𝕜 A] (J : ℕ)
    (x : A) : A :=
  ∑ j ∈ range (J + 1), ((j.factorial : 𝕜)⁻¹) • x ^ j

theorem map_expT {𝕜 : Type*} [Field 𝕜] {A B : Type*} [Semiring A] [Algebra 𝕜 A] [Semiring B]
    [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) (J : ℕ) (x : A) : φ (expT 𝕜 J x) = expT 𝕜 J (φ x) := by
  simp [expT, map_sum, map_smul, map_pow]

theorem expT_self {𝕜 : Type*} [Field 𝕜] (J : ℕ) (z : 𝕜) :
    expT 𝕜 J z = ∑ j ∈ range (J + 1), z ^ j / (j.factorial : 𝕜) := by
  rw [expT]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

theorem expT_zero {𝕜 : Type*} [Field 𝕜] {A : Type*} [Semiring A] [Algebra 𝕜 A] (J : ℕ) :
    expT 𝕜 J (0 : A) = 1 := by
  rw [expT, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro j _
    simp

theorem Maj.expT {𝕜 : Type*} [RCLike 𝕜] {F : MonoidAlgebra 𝕜 ℕ} {G : MonoidAlgebra ℝ ℕ}
    (h : Maj F G) (J : ℕ) : Maj (expT 𝕜 J F) (expT ℝ J G) := by
  refine Maj.sum _ fun j _ => ?_
  refine Maj.smul ?_ (h.pow j)
  rw [norm_inv, RCLike.norm_natCast]

theorem Nonneg.expT {G : MonoidAlgebra ℝ ℕ} (h : Nonneg G) (J : ℕ) : Nonneg (expT ℝ J G) :=
  ((maj_self h).expT J).nonneg

theorem expT_add_maj (J : ℕ) {x y : MonoidAlgebra ℝ ℕ} (hx : Nonneg x) (hy : Nonneg y) :
    Maj (expT ℝ J (x + y)) (expT ℝ J x * expT ℝ J y) := by
  classical
  set t : ℕ × ℕ → MonoidAlgebra ℝ ℕ := fun p =>
    (((p.1.factorial : ℝ)⁻¹) • x ^ p.1) * (((p.2.factorial : ℝ)⁻¹) • y ^ p.2) with ht
  have htn : ∀ p, Nonneg (t p) := fun p =>
    (((maj_self hx).pow p.1).smul (c := ((p.1.factorial : ℝ)⁻¹)) (r := ((p.1.factorial : ℝ)⁻¹))
        (by rw [Real.norm_of_nonneg (by positivity)])).mul
      (((maj_self hy).pow p.2).smul (c := ((p.2.factorial : ℝ)⁻¹)) (r := ((p.2.factorial : ℝ)⁻¹))
        (by rw [Real.norm_of_nonneg (by positivity)])) |>.nonneg
  have h1 : expT ℝ J (x + y)
      = ∑ p ∈ range (J + 1) ×ˢ range (J + 1), if p.1 + p.2 ∈ range (J + 1) then t p else 0 := by
    rw [expT]
    have hj : ∀ j ∈ range (J + 1), ((j.factorial : ℝ)⁻¹) • (x + y) ^ j
        = ∑ p ∈ range (J + 1) ×ˢ range (J + 1), if p.1 + p.2 = j then t p else 0 := by
      intro j hj
      rw [(Commute.all x y).add_pow', Finset.smul_sum, ← Finset.sum_filter]
      have hfil : (range (J + 1) ×ˢ range (J + 1)).filter (fun p => p.1 + p.2 = j)
          = antidiagonal j := by
        ext p
        rw [mem_range] at hj
        simp only [mem_filter, mem_product, mem_range, HasAntidiagonal.mem_antidiagonal]
        omega
      rw [hfil]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      subst hp
      rw [ht]
      simp only
      rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      have hc := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
      rw [← Nat.choose_symm_add] at hc
      have hc' : (((p.1 + p.2).choose p.1 : ℕ) : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)
          = ((p.1 + p.2).factorial : ℝ) := by exact_mod_cast hc
      have h1 : ((p.1 + p.2).factorial : ℝ) ≠ 0 := by positivity
      have h2 : (p.1.factorial : ℝ) ≠ 0 := by positivity
      have h3 : (p.2.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    rw [Finset.sum_congr rfl hj, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq]
  have h2 : expT ℝ J x * expT ℝ J y = ∑ p ∈ range (J + 1) ×ˢ range (J + 1), t p := by
    rw [expT, expT, Finset.sum_mul_sum, Finset.sum_product]
  rw [h1, h2]
  refine Maj.sum _ fun p _ => ?_
  split_ifs
  · exact maj_self (htn p)
  · exact maj_zero_left (htn p)

theorem expT_sum_maj (J : ℕ) (S : Finset ℕ) (z : ℕ → MonoidAlgebra ℝ ℕ)
    (hz : ∀ p ∈ S, Nonneg (z p)) :
    Maj (expT ℝ J (∑ p ∈ S, z p)) (∏ p ∈ S, expT ℝ J (z p)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, expT_zero]
    exact Maj.one
  | insert q S hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    have hzq : Nonneg (z q) := hz q (mem_insert_self q S)
    have hzS : ∀ p ∈ S, Nonneg (z p) := fun p hp => hz p (mem_insert_of_mem hp)
    have hsum : Nonneg (∑ p ∈ S, z p) := (Maj.sum S fun p hp => maj_self (hzS p hp)).nonneg
    exact (expT_add_maj J hzq hsum).trans ((maj_self (hzq.expT J)).mul (ih hzS))

end ZetaMoments.HMc
