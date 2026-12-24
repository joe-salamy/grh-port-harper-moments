/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.LDc.Analytic

@[expose] public section

/-!
# LDc: the prime and prime-square parts as Dirichlet polynomials; coefficient and variance bounds
-/

namespace ZetaMoments.LDc
open Complex

lemma mem_primesUpTo {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primesUpTo x ↔ p.Prime ∧ (p:ℝ) ≤ x := by
  unfold primesUpTo
  rw [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp.one_le, h⟩, hp⟩

lemma natCast_cpow_split (p : ℕ) (hp : p ≠ 0) (σ t : ℝ) :
    (p:ℂ) ^ (-((σ:ℂ) + t * I)) = (((p:ℝ) ^ (-σ) : ℝ) : ℂ) * (p:ℂ) ^ (-(t * I)) := by
  have hp' : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [neg_add, Complex.cpow_add _ _ hp', Complex.ofReal_cpow (Nat.cast_nonneg p)]
  simp only [Complex.ofReal_neg, Complex.ofReal_natCast]

/-- Coefficients of the prime part. -/
noncomputable def cP (x σ : ℝ) (p : ℕ) : ℂ :=
  (((p:ℝ) ^ (-σ) * (Real.log (x / p) / Real.log x) : ℝ) : ℂ)

/-- Coefficients of the prime-square part. -/
noncomputable def cQ (x σ : ℝ) (p : ℕ) : ℂ :=
  ((1 / 2 * (p:ℝ) ^ (-(2 * σ)) * (Real.log (x / (p:ℝ) ^ 2) / Real.log x) : ℝ) : ℂ)

lemma primePart_eq (x σ t : ℝ) (hx : 0 ≤ x) :
    primePart x ((σ:ℂ) + t * I) = dpoly (primesUpTo x) (cP x σ) t := by
  unfold primePart dpoly cP
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p ≠ 0 := ((mem_primesUpTo hx).1 hp).1.ne_zero
  rw [natCast_cpow_split p hp0]; push_cast; ring

lemma squarePart_eq (x σ t : ℝ) :
    squarePart x ((σ:ℂ) + t * I) = dpoly (primesUpTo (Real.sqrt x)) (cQ x σ) (2 * t) := by
  unfold squarePart dpoly cQ
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p ≠ 0 := ((mem_primesUpTo (Real.sqrt_nonneg x)).1 hp).1.ne_zero
  have h : -(2 * ((σ:ℂ) + t * I)) = -(((2 * σ : ℝ):ℂ) + ((2 * t : ℝ):ℂ) * I) := by
    push_cast; ring
  rw [h, natCast_cpow_split p hp0]; push_cast; ring

lemma dpoly_split (S : Finset ℕ) (c : ℕ → ℂ) (q : ℕ → Prop) [DecidablePred q] (t : ℝ) :
    dpoly S c t = dpoly (S.filter q) c t + dpoly (S.filter fun p => ¬ q p) c t := by
  unfold dpoly
  exact (Finset.sum_filter_add_sum_filter_not S q _).symm

lemma norm_cP_sq_le {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ) {p : ℕ} (hp : p.Prime)
    (hpx : (p:ℝ) ≤ x) : ‖cP x σ p‖ ^ 2 ≤ 1 / (p:ℝ) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hw0 : 0 ≤ Real.log (x / p) / Real.log x :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)) hlx.le
  have hw1 : Real.log (x / p) / Real.log x ≤ 1 := by
    rw [div_le_one hlx]
    exact Real.log_le_log (by positivity) (div_le_self (by linarith) hp1)
  have hr : (p:ℝ) ^ (-σ) ≤ (p:ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hr0 : 0 ≤ (p:ℝ) ^ (-σ) := Real.rpow_nonneg hp0.le _
  unfold cP
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : (p:ℝ) ^ (-σ) * (Real.log (x / p) / Real.log x) ≤ (p:ℝ) ^ (-(1 / 2 : ℝ)) :=
    (mul_le_of_le_one_right hr0 hw1).trans hr
  have h2 : ((p:ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (p:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
      show (-(1 / 2 : ℝ)) * ((2:ℕ):ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [← h2]
  exact pow_le_pow_left₀ (mul_nonneg hr0 hw0) h1 2

lemma norm_cQ_sq_le {x σ : ℝ} (hx : 2 ≤ x) (hσ : 1 / 2 ≤ σ) {p : ℕ} (hp : p.Prime)
    (hpx : (p:ℝ) ≤ Real.sqrt x) : ‖cQ x σ p‖ ^ 2 ≤ ((p:ℝ) ^ 2)⁻¹ := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hp0 : (0:ℝ) < p := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hp2 : (p:ℝ) ^ 2 ≤ x := by
    have := pow_le_pow_left₀ hp0.le hpx 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hp21 : (1:ℝ) ≤ (p:ℝ) ^ 2 := by nlinarith
  have hw0 : 0 ≤ Real.log (x / (p:ℝ) ^ 2) / Real.log x :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)) hlx.le
  have hw1 : Real.log (x / (p:ℝ) ^ 2) / Real.log x ≤ 1 := by
    rw [div_le_one hlx]
    exact Real.log_le_log (by positivity) (div_le_self (by linarith) hp21)
  have hr : (p:ℝ) ^ (-(2 * σ)) ≤ (p:ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have hr0 : 0 ≤ (p:ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg hp0.le _
  unfold cQ
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have haw : (p:ℝ) ^ (-(2 * σ)) * (Real.log (x / (p:ℝ) ^ 2) / Real.log x) ≤ (p:ℝ) ^ (-(2 * σ)) :=
    mul_le_of_le_one_right hr0 hw1
  have haw0 : 0 ≤ (p:ℝ) ^ (-(2 * σ)) * (Real.log (x / (p:ℝ) ^ 2) / Real.log x) :=
    mul_nonneg hr0 hw0
  have h1 : 1 / 2 * (p:ℝ) ^ (-(2 * σ)) * (Real.log (x / (p:ℝ) ^ 2) / Real.log x)
      ≤ (p:ℝ) ^ (-1 : ℝ) := by
    rw [mul_assoc]; linarith
  have h0 : 0 ≤ 1 / 2 * (p:ℝ) ^ (-(2 * σ)) * (Real.log (x / (p:ℝ) ^ 2) / Real.log x) := by
    rw [mul_assoc]; linarith
  have h2 : ((p:ℝ) ^ (-1 : ℝ)) ^ 2 = ((p:ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg_one, inv_pow]
  rw [← h2]
  exact pow_le_pow_left₀ h0 h1 2

/-- Variance of the small-prime polynomial (Mertens). -/
lemma var_small {Cm : ℝ}
    (hMU : ∀ x : ℝ, 2 ≤ x → ∑ p ∈ primesUpTo x, (1 : ℝ) / p ≤ Real.log (Real.log x) + Cm)
    {T z : ℝ} (hT : 2 ≤ T) (hz : z ≤ T ^ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ z) :
    ∑ p ∈ S, (1:ℝ) / p ≤ Real.log (Real.log T) + (Real.log 2 + Cm) := by
  have hy2 : (2:ℝ) ≤ max z 2 := le_max_right _ _
  have hyT : max z 2 ≤ T ^ 2 := max_le hz (by nlinarith)
  have hsub : S ⊆ primesUpTo (max z 2) := fun p hp =>
    (mem_primesUpTo (by linarith)).2 ⟨(hS p hp).1, (hS p hp).2.trans (le_max_left _ _)⟩
  have h1 : ∑ p ∈ S, (1:ℝ) / p ≤ ∑ p ∈ primesUpTo (max z 2), (1:ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log (max z 2) ≤ 2 * Real.log T := by
    have := Real.log_le_log (by linarith) hyT
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h3 : 0 < Real.log (max z 2) := lt_of_lt_of_le hl2 (Real.log_le_log (by norm_num) hy2)
  have h4 : Real.log (Real.log (max z 2)) ≤ Real.log 2 + Real.log (Real.log T) := by
    rw [← Real.log_mul (by norm_num) hlT.ne']
    exact Real.log_le_log h3 h2
  linarith [hMU _ hy2]

/-- Variance of the large-prime polynomial (primes in `(z, z^M]`). -/
lemma var_large {M Cp : ℝ} (hM : 1 ≤ M)
    (hPI : ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (primesUpTo (y ^ M)).filter (fun p : ℕ => y < (p : ℝ)), (1 : ℝ) / p ≤ Cp)
    {x z : ℝ} (hz : 0 < z) (hzx : x ≤ z ^ M) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ x ∧ z < (p:ℝ)) :
    ∑ p ∈ S, (1:ℝ) / p ≤ 1 / 2 + Cp := by
  have hy2 : (2:ℝ) ≤ max z 2 := le_max_right _ _
  have hyM : z ^ M ≤ (max z 2) ^ M :=
    Real.rpow_le_rpow hz.le (le_max_left _ _) (by linarith)
  have hsub : S ⊆ insert 2 ((primesUpTo ((max z 2) ^ M)).filter
      (fun p : ℕ => max z 2 < (p : ℝ))) := by
    intro p hp
    obtain ⟨hpp, hpx, hzp⟩ := hS p hp
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hlt : max z 2 < (p:ℝ)
    · right
      exact ⟨(mem_primesUpTo (Real.rpow_nonneg (by linarith) _)).2
        ⟨hpp, hpx.trans (hzx.trans hyM)⟩, hlt⟩
    · left
      rw [not_lt] at hlt
      have hp2 : (p:ℝ) ≤ 2 := by
        rcases le_total z 2 with h | h
        · rwa [max_eq_right h] at hlt
        · rw [max_eq_left h] at hlt; linarith
      have : p ≤ 2 := by exact_mod_cast hp2
      exact le_antisymm this hpp.two_le
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ) / p) hsub
    fun _ _ _ => by positivity
  have hnot : (2:ℕ) ∉ (primesUpTo ((max z 2) ^ M)).filter (fun p : ℕ => max z 2 < (p : ℝ)) := by
    rw [Finset.mem_filter]; rintro ⟨_, h⟩
    have : ((2:ℕ):ℝ) = 2 := by norm_num
    linarith
  rw [Finset.sum_insert hnot] at h1
  have h2 : (1:ℝ) / ((2:ℕ):ℝ) = 1 / 2 := by norm_num
  linarith [hPI _ hy2]

/-- Variance bound for the prime-square polynomial. -/
lemma var_sq (y : ℝ) : ∑ p ∈ primesUpTo y, ((p:ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hsub : primesUpTo y ⊆ Finset.Ioo 0 (⌊y⌋₊ + 1) := by
    intro p hp
    unfold primesUpTo at hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Ioo]; omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => ((p:ℝ) ^ 2)⁻¹) hsub
    fun _ _ _ => by positivity
  have h2 := sum_Ioo_inv_sq_le (α := ℝ) 0 (⌊y⌋₊ + 1)
  norm_num at h2
  exact h1.trans h2

end ZetaMoments.LDc
