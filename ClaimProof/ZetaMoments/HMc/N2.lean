/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.HMc.Alg

@[expose] public section

/-!
# HMc: sum of squares of coefficients; multiplicativity over coprime supports
-/

namespace ZetaMoments.HMc

open Finset MonoidAlgebra

/-- Sum of squares of the coefficients. -/
noncomputable def N2 (G : MonoidAlgebra ℝ ℕ) : ℝ := ∑ n ∈ G.coeff.support, G.coeff n ^ 2

theorem N2_eq_sum {G : MonoidAlgebra ℝ ℕ} {s : Finset ℕ} (hs : G.coeff.support ⊆ s) :
    N2 G = ∑ n ∈ s, G.coeff n ^ 2 := by
  rw [N2]
  refine Finset.sum_subset hs fun n _ hn => ?_
  rw [Finsupp.notMem_support_iff.mp hn]
  simp

theorem Maj.support_subset {𝕜 : Type*} [RCLike 𝕜] {F : MonoidAlgebra 𝕜 ℕ} {G : MonoidAlgebra ℝ ℕ}
    (h : Maj F G) : F.coeff.support ⊆ G.coeff.support := by
  intro n hn
  rw [Finsupp.mem_support_iff] at hn ⊢
  intro h0
  apply hn
  have := h n
  rw [h0] at this
  exact norm_le_zero_iff.mp this

theorem Maj.sum_sq_le {𝕜 : Type*} [RCLike 𝕜] {F : MonoidAlgebra 𝕜 ℕ} {G : MonoidAlgebra ℝ ℕ}
    (h : Maj F G) : ∑ n ∈ F.coeff.support, ‖F.coeff n‖ ^ 2 ≤ N2 G :=
  calc ∑ n ∈ F.coeff.support, ‖F.coeff n‖ ^ 2
      ≤ ∑ n ∈ F.coeff.support, G.coeff n ^ 2 :=
        Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (h n) 2
    _ ≤ N2 G :=
        Finset.sum_le_sum_of_subset_of_nonneg h.support_subset fun _ _ _ => sq_nonneg _

theorem Maj.N2_le {G G' : MonoidAlgebra ℝ ℕ} (h : Maj G G') : N2 G ≤ N2 G' := by
  have := h.sum_sq_le
  simpa [N2, Real.norm_eq_abs, sq_abs] using this

/-- All elements of the support are nonzero and composed of primes from `S`. -/
def Smooth (S : Finset ℕ) (G : MonoidAlgebra ℝ ℕ) : Prop :=
  ∀ n ∈ G.coeff.support, n ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S

section
variable {S S' : Finset ℕ} {G G' : MonoidAlgebra ℝ ℕ}

theorem Smooth.mono (h : Smooth S G) (hS : S ⊆ S') : Smooth S' G :=
  fun n hn => ⟨(h n hn).1, fun q hq hd => hS ((h n hn).2 q hq hd)⟩

theorem Smooth.zero (S : Finset ℕ) : Smooth S 0 := fun n hn => by simp at hn

theorem Smooth.add (h : Smooth S G) (h' : Smooth S G') : Smooth S (G + G') := fun n hn => by
  classical
  rw [coeff_add] at hn
  rcases Finset.mem_union.mp (Finsupp.support_add hn) with h1 | h1
  · exact h n h1
  · exact h' n h1

theorem Smooth.sum {ι : Type*} (I : Finset ι) {f : ι → MonoidAlgebra ℝ ℕ}
    (h : ∀ i ∈ I, Smooth S (f i)) : Smooth S (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Smooth.zero S
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self i I)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Smooth.smul (c : ℝ) (h : Smooth S G) : Smooth S (c • G) := fun n hn =>
  h n (by rw [coeff_smul] at hn; exact Finsupp.support_smul hn)

theorem Smooth.single {n : ℕ} (c : ℝ) (hn : n ≠ 0) (hq : ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) :
    Smooth S (MonoidAlgebra.single n c) := fun m hm => by
  rw [coeff_single] at hm
  have := Finsupp.support_single_subset hm
  rw [Finset.mem_singleton] at this
  subst this
  exact ⟨hn, hq⟩

theorem Smooth.one : Smooth S 1 := by
  rw [one_def]
  exact Smooth.single 1 one_ne_zero fun q hq hd => absurd (Nat.dvd_one.mp hd) hq.ne_one

theorem Smooth.mul (h : Smooth S G) (h' : Smooth S G') : Smooth S (G * G') := fun n hn => by
  classical
  have := support_coeff_mul_subset G G' hn
  rw [Finset.mem_mul] at this
  obtain ⟨a, ha, b, hb, rfl⟩ := this
  refine ⟨mul_ne_zero (h a ha).1 (h' b hb).1, fun q hq hd => ?_⟩
  rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
  · exact (h a ha).2 q hq h1
  · exact (h' b hb).2 q hq h1

theorem Smooth.pow (h : Smooth S G) (n : ℕ) : Smooth S (G ^ n) := by
  induction n with
  | zero => simpa using (Smooth.one (S := S))
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Smooth.prod {ι : Type*} (I : Finset ι) {f : ι → MonoidAlgebra ℝ ℕ}
    (h : ∀ i ∈ I, Smooth S (f i)) : Smooth S (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (Smooth.one (S := S))
  | insert i I hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (mem_insert_self i I)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Smooth.expT (h : Smooth S G) (J : ℕ) : Smooth S (expT ℝ J G) :=
  Smooth.sum _ fun j _ => (h.pow j).smul _

end

theorem smooth_mul_inj {S S' : Finset ℕ} (hd : Disjoint S S') {a a' b b' : ℕ}
    (ha : a ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ a → q ∈ S)
    (ha' : a' ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ a' → q ∈ S)
    (hb : b ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∈ S')
    (hb' : b' ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ b' → q ∈ S')
    (h : a * b = a' * b') : a = a' ∧ b = b' := by
  have cop : ∀ {x y : ℕ}, (∀ q : ℕ, q.Prime → q ∣ x → q ∈ S) →
      (∀ q : ℕ, q.Prime → q ∣ y → q ∈ S') → Nat.Coprime x y := by
    intro x y hx hy
    refine Nat.coprime_of_dvd fun q hq hqx hqy => ?_
    exact Finset.disjoint_left.mp hd (hx q hq hqx) (hy q hq hqy)
  have h1 : a ∣ a' := (cop ha.2 hb'.2).dvd_of_dvd_mul_right (Dvd.intro b h)
  have h2 : a' ∣ a := (cop ha'.2 hb.2).dvd_of_dvd_mul_right (Dvd.intro b' h.symm)
  have h3 : a = a' := Nat.dvd_antisymm h1 h2
  subst h3
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha.1) h⟩

theorem N2_mul {S S' : Finset ℕ} {G G' : MonoidAlgebra ℝ ℕ} (hG : Smooth S G)
    (hG' : Smooth S' G') (hd : Disjoint S S') : N2 (G * G') = N2 G * N2 G' := by
  classical
  have hinj : ∀ p ∈ G.coeff.support ×ˢ G'.coeff.support,
      ∀ p' ∈ G.coeff.support ×ˢ G'.coeff.support, p.1 * p.2 = p'.1 * p'.2 → p = p' := by
    intro p hp p' hp' h
    rw [Finset.mem_product] at hp hp'
    obtain ⟨h1, h2⟩ := smooth_mul_inj hd (hG _ hp.1) (hG _ hp'.1) (hG' _ hp.2) (hG' _ hp'.2) h
    exact Prod.ext h1 h2
  have hsub : (G * G').coeff.support
      ⊆ (G.coeff.support ×ˢ G'.coeff.support).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro n hn
    have := support_coeff_mul_subset G G' hn
    rw [Finset.mem_mul] at this
    obtain ⟨a, ha, b, hb, rfl⟩ := this
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hcoef : ∀ a ∈ G.coeff.support, ∀ b ∈ G'.coeff.support,
      (G * G').coeff (a * b) = G.coeff a * G'.coeff b := by
    intro a ha b hb
    rw [coeff_mul_of_subset G G' _ _ _ subset_rfl subset_rfl, Finset.sum_eq_single a,
      Finset.sum_eq_single b]
    · simp
    · intro b' hb' hne
      rw [if_neg]
      intro h
      exact hne (smooth_mul_inj hd (hG _ ha) (hG _ ha) (hG' _ hb') (hG' _ hb) h).2
    · intro h
      exact absurd hb h
    · intro a' ha' hne
      refine Finset.sum_eq_zero fun b' hb' => ?_
      rw [if_neg]
      intro h
      exact hne (smooth_mul_inj hd (hG _ ha') (hG _ ha) (hG' _ hb') (hG' _ hb) h).1
    · intro h
      exact absurd ha h
  rw [N2_eq_sum hsub, Finset.sum_image hinj, N2, N2, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [hcoef a ha b hb, mul_pow]

theorem N2_one : N2 1 = 1 := by
  classical
  have hs : (1 : MonoidAlgebra ℝ ℕ).coeff.support ⊆ {1} := by
    rw [one_def, coeff_single]
    exact Finsupp.support_single_subset
  rw [N2_eq_sum hs, Finset.sum_singleton, one_def, coeff_single, Finsupp.single_eq_same]
  norm_num

theorem N2_prod (I : Finset ℕ) (H : ℕ → MonoidAlgebra ℝ ℕ) (σ : ℕ → Finset ℕ)
    (hsm : ∀ i ∈ I, Smooth (σ i) (H i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (σ i) (σ j)) :
    N2 (∏ i ∈ I, H i) = ∏ i ∈ I, N2 (H i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [N2_one]
  | insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hS : Smooth (I.biUnion σ) (∏ j ∈ I, H j) := Smooth.prod _ fun j hj =>
      (hsm j (mem_insert_of_mem hj)).mono (Finset.subset_biUnion_of_mem σ hj)
    have hdis : Disjoint (σ i) (I.biUnion σ) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
    rw [N2_mul (hsm i (mem_insert_self i I)) hS hdis,
      ih (fun j hj => hsm j (mem_insert_of_mem hj))
        (fun j hj j' hj' => hd j (mem_insert_of_mem hj) j' (mem_insert_of_mem hj'))]

theorem N2_sum_single {ι : Type*} (I : Finset ι) (ν : ι → ℕ) (w : ι → ℝ) :
    N2 (∑ s ∈ I, MonoidAlgebra.single (ν s) (w s))
      = ∑ s ∈ I, ∑ s' ∈ I, if ν s = ν s' then w s * w s' else 0 := by
  classical
  have hc : ∀ n, (∑ s ∈ I, MonoidAlgebra.single (ν s) (w s)).coeff n
      = ∑ s ∈ I, if ν s = n then w s else 0 := by
    intro n
    rw [coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [coeff_single, Finsupp.single_apply]
  have hsub : (∑ s ∈ I, MonoidAlgebra.single (ν s) (w s)).coeff.support ⊆ I.image ν := by
    intro n hn
    rw [Finsupp.mem_support_iff, hc] at hn
    by_contra hni
    apply hn
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [if_neg]
    rintro rfl
    exact hni (Finset.mem_image_of_mem ν hs)
  rw [N2_eq_sum hsub]
  simp_rw [hc, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_eq_single (ν s)]
  · rw [if_pos rfl]
    by_cases h : ν s = ν s'
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  · intro n _ hn
    rw [if_neg (Ne.symm hn), zero_mul]
  · intro h
    exact absurd (Finset.mem_image_of_mem ν hs) h

end ZetaMoments.HMc
