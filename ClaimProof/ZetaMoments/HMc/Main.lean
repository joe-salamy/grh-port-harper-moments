/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.HMc.Bounds

@[expose] public section

/-!
# HMc: Harper's mean value (HarperMeanValue)

The integrand is `‖ev t F‖²` for an element `F` of the monoid algebra `ℂ[ℕ]`; `F` is majorized
coefficientwise by a real element `G`; the mean value theorem bounds the integral by
`(B - A) N2 G + 2 ε₁(G) ε₀(G)`, and both terms are computed multiplicatively.
-/

namespace ZetaMoments.HMc

open Finset MonoidAlgebra Complex

theorem harperMeanValue : ZetaMoments.HarperMeanValue := by
  intro k hk
  refine ⟨2 * Real.exp (2 * k) * k ^ 3 + Real.exp (3 * k) * k ^ 2, ?_⟩
  intro r d S S' y y' J a b c A B hAB hblk hdisj hy' hS' hdisj'
  classical
  have hk0 : 0 ≤ k := hk.le
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun p => k * a p := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun p => k * b p := ⟨_, rfl⟩
  have hup : ∀ p, u p = k * a p := fun p => by rw [hu]
  have hvp : ∀ p, v p = k * b p := fun p => by rw [hv]
  have hub : ∀ i ∈ range r, ∀ p ∈ S i, 0 ≤ u p ∧ u p ≤ k := by
    intro i hi p hp
    obtain ⟨_, h⟩ := hblk i (mem_range.mp hi)
    obtain ⟨_, _, ha0, ha1, _, _⟩ := h p hp
    rw [hup]
    exact ⟨mul_nonneg hk0 ha0, by nlinarith⟩
  have hvb : ∀ i ∈ range r, ∀ p ∈ S i, 0 ≤ v p ∧ v p ≤ k := by
    intro i hi p hp
    obtain ⟨_, h⟩ := hblk i (mem_range.mp hi)
    obtain ⟨_, _, _, _, hb0, hb1⟩ := h p hp
    rw [hvp]
    exact ⟨mul_nonneg hk0 hb0, by nlinarith⟩
  have hprime : ∀ i ∈ range r, ∀ p ∈ S i, p.Prime ∧ (p : ℝ) ≤ y i := by
    intro i hi p hp
    obtain ⟨_, h⟩ := hblk i (mem_range.mp hi)
    exact ⟨(h p hp).1, (h p hp).2.1⟩
  have hy1 : ∀ i ∈ range r, 1 ≤ y i := fun i hi => (hblk i (mem_range.mp hi)).1
  have hy0 : ∀ i ∈ range r, 0 ≤ y i := fun i hi => by linarith [hy1 i hi]
  have hy'0 : 0 ≤ y' := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℕ → MonoidAlgebra ℝ ℕ, ∀ i, E i = expT ℝ (J i) (blk (S i) u v) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : MonoidAlgebra ℝ ℕ, Q = ∑ p ∈ S', MonoidAlgebra.single p ‖c p‖ :=
    ⟨_, rfl⟩
  obtain ⟨Ec, hEc⟩ : ∃ Ec : ℕ → MonoidAlgebra ℂ ℕ, ∀ i, Ec i = expT ℂ (J i) (blkc (S i) u v) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ Qc : MonoidAlgebra ℂ ℕ, Qc = ∑ p ∈ S', MonoidAlgebra.single p (c p) :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ p ∈ S', ‖c p‖ ^ 2 := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Finset.sum_nonneg fun p _ => sq_nonneg _
  -- the majorant
  have hmajE : ∀ i ∈ range r, Maj (Ec i) (E i) := by
    intro i hi
    rw [hEc i, hE i]
    exact (maj_blk (S i) u v (fun p hp => (hub i hi p hp).1) (fun p hp => (hvb i hi p hp).1)).expT
      (J i)
  have hmajQ : Maj Qc Q := by
    rw [hQc, hQ]
    exact Maj.sum _ fun p _ => Maj.single p le_rfl
  have hmaj : Maj ((∏ i ∈ range r, Ec i) * Qc ^ d) ((∏ i ∈ range r, E i) * Q ^ d) :=
    (Maj.prod _ hmajE).mul (hmajQ.pow d)
  -- smoothness
  have hsmE : ∀ i ∈ range r, Smooth (S i) (E i) := by
    intro i hi
    rw [hE i]
    exact (smooth_blk (fun p hp => (hprime i hi p hp).1) u v).expT (J i)
  have hsmQ : Smooth S' (Q ^ d) := by
    rw [hQ]
    exact Smooth.pow (Smooth.sum _ fun p hp =>
      (smooth_single_prime (hS' p hp).1 _).mono (singleton_subset_iff.mpr hp)) d
  have hsmP : Smooth ((range r).biUnion S) (∏ i ∈ range r, E i) :=
    Smooth.prod _ fun i hi => (hsmE i hi).mono (Finset.subset_biUnion_of_mem S hi)
  have hdU : Disjoint ((range r).biUnion S) S' := by
    rw [Finset.disjoint_biUnion_left]
    intro i hi
    exact hdisj' i (mem_range.mp hi)
  have hsmG : Smooth ((range r).biUnion S ∪ S') ((∏ i ∈ range r, E i) * Q ^ d) :=
    (hsmP.mono subset_union_left).mul (hsmQ.mono subset_union_right)
  -- the integrand
  have hint : ∀ t : ℝ,
      (∏ i ∈ range r, ‖expTrunc (J i) ((k : ℂ) * blockPoly (S i) a b t)‖ ^ 2) *
          ‖∑ p ∈ S', c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * d)
        = ‖ev t ((∏ i ∈ range r, Ec i) * Qc ^ d)‖ ^ 2 := by
    intro t
    rw [map_mul, map_prod, map_pow, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, norm_pow,
      ← pow_mul, mul_comm d 2]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hEc i, map_expT, hu, hv, ev_blkc, expTrunc_eq]
    · rw [hQc, map_sum, Finset.sum_congr rfl fun p _ => ev_single t p (c p)]
  have hI := congrArg (fun f : ℝ → ℝ => ∫ t in A..B, f t) (funext hint)
  refine le_trans (le_of_eq hI) ?_
  refine le_trans (mean_value hmaj hsmG hAB) ?_
  -- the diagonal term
  have hN2 : N2 ((∏ i ∈ range r, E i) * Q ^ d)
      ≤ Real.exp (k ^ 2 * ∑ i ∈ range r, ∑ p ∈ S i, a p ^ 2
          + (2 * Real.exp (2 * k) * k ^ 3 + Real.exp (3 * k) * k ^ 2)
            * ∑ i ∈ range r, ∑ p ∈ S i, (a p ^ 2 * b p + b p ^ 2))
        * ((d.factorial : ℝ) * V ^ d) := by
    rw [N2_mul hsmP hsmQ hdU, N2_prod (range r) E S hsmE
      (fun i hi j hj hij => hdisj i (mem_range.mp hi) j (mem_range.mp hj) hij)]
    refine mul_le_mul ?_ ?_ (N2_nonneg _) (Real.exp_pos _).le
    · calc ∏ i ∈ range r, N2 (E i)
          ≤ ∏ i ∈ range r, Real.exp (∑ p ∈ S i, (u p ^ 2
              + (2 * Real.exp (2 * k) * (u p ^ 2 * v p) + Real.exp (3 * k) * v p ^ 2))) :=
            Finset.prod_le_prod₀ (fun i _ => N2_nonneg _) fun i hi => by
              rw [hE i]
              exact N2_block_le (S i) (fun p hp => (hprime i hi p hp).1) u v (hub i hi)
                (hvb i hi) (J i)
        _ = Real.exp (∑ i ∈ range r, ∑ p ∈ S i, (u p ^ 2
              + (2 * Real.exp (2 * k) * (u p ^ 2 * v p) + Real.exp (3 * k) * v p ^ 2))) :=
            (Real.exp_sum _ _).symm
        _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨_, h⟩ := hblk i (mem_range.mp hi)
            obtain ⟨_, _, ha0, ha1, hb0, hb1⟩ := h p hp
            rw [hup, hvp]
            have t1 : 0 ≤ Real.exp (3 * k) * k ^ 2 * (a p ^ 2 * b p) :=
              mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg k))
                (mul_nonneg (sq_nonneg _) hb0)
            have t2 : 0 ≤ 2 * Real.exp (2 * k) * k ^ 3 * b p ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
                (pow_nonneg hk0 3)) (sq_nonneg _)
            nlinarith [t1, t2]
    · rw [hQ, hV]
      exact N2_prime_pow_le S' (fun p hp => (hS' p hp).1) (fun p => ‖c p‖) d
  -- the off-diagonal term
  have hepsE : ∀ i ∈ range r,
      (0 ≤ eps0 (E i) ∧ eps0 (E i) ≤ Real.exp (2 * k) * y i ^ (1 * J i)) ∧
      (0 ≤ eps1 (E i) ∧ eps1 (E i) ≤ Real.exp (2 * k) * y i ^ (3 * J i)) := by
    intro i hi
    rw [hE i]
    exact eps_blk_le hk0 (hy1 i hi) (S i) u v (J i) (hprime i hi) (hub i hi) (hvb i hi)
  have hP : (∏ i ∈ range r, eps1 (E i)) * (∏ i ∈ range r, eps0 (E i))
      ≤ Real.exp (4 * k * r) * ∏ i ∈ range r, y i ^ (4 * J i) := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ i ∈ range r, eps1 (E i) * eps0 (E i)
        ≤ ∏ i ∈ range r, (Real.exp (4 * k) * y i ^ (4 * J i)) := by
          refine Finset.prod_le_prod₀
            (fun i hi => mul_nonneg (hepsE i hi).2.1 (hepsE i hi).1.1) fun i hi => ?_
          have h1 := hepsE i hi
          calc eps1 (E i) * eps0 (E i)
              ≤ (Real.exp (2 * k) * y i ^ (3 * J i)) * (Real.exp (2 * k) * y i ^ (1 * J i)) :=
                mul_le_mul h1.2.2 h1.1.2 h1.1.1
                  (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hy0 i hi) _))
            _ = Real.exp (4 * k) * y i ^ (4 * J i) := by
                have h4k : (4 : ℝ) * k = 2 * k + 2 * k := by ring
                have h4 : 4 * J i = 3 * J i + 1 * J i := by ring
                rw [h4k, Real.exp_add, h4, pow_add]
                ring
      _ = Real.exp (4 * k * r) * ∏ i ∈ range r, y i ^ (4 * J i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            ← Real.exp_nat_mul]
          congr 2
          ring
  have hL0 : 0 ≤ ∑ p ∈ S', ‖c p‖ := Finset.sum_nonneg fun p _ => norm_nonneg _
  have he0Q : eps0 Q = ∑ p ∈ S', ‖c p‖ := by
    rw [hQ, map_sum]
    exact Finset.sum_congr rfl fun p _ => eps0_single p _
  have he1Q : eps1 Q = ∑ p ∈ S', ‖c p‖ * p := by
    rw [hQ, map_sum]
    exact Finset.sum_congr rfl fun p _ => eps1_single p _
  have he1Q0 : 0 ≤ eps1 Q := by
    rw [he1Q]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg p)
  have he1Qle : eps1 Q ≤ y' * ∑ p ∈ S', ‖c p‖ := by
    rw [he1Q, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hS' p hp).2 (norm_nonneg _)
  have hCS : (∑ p ∈ S', ‖c p‖) ^ 2 ≤ y' * V := by
    rw [hV]
    calc (∑ p ∈ S', ‖c p‖) ^ 2 ≤ (S'.card : ℝ) * ∑ p ∈ S', ‖c p‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ y' * ∑ p ∈ S', ‖c p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (DPa.card_le_of_primes_le S' y' hy'0 hS')
            (Finset.sum_nonneg fun p _ => sq_nonneg _)
  have hQQ : eps1 Q ^ d * eps0 Q ^ d ≤ y' ^ (2 * d) * V ^ d := by
    rw [he0Q]
    calc eps1 Q ^ d * (∑ p ∈ S', ‖c p‖) ^ d
        ≤ (y' * ∑ p ∈ S', ‖c p‖) ^ d * (∑ p ∈ S', ‖c p‖) ^ d :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he1Q0 he1Qle d) (pow_nonneg hL0 d)
      _ = y' ^ d * ((∑ p ∈ S', ‖c p‖) ^ 2) ^ d := by ring
      _ ≤ y' ^ d * (y' * V) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hCS d) (pow_nonneg hy'0 d)
      _ = y' ^ (2 * d) * V ^ d := by ring
  have hoff : eps1 ((∏ i ∈ range r, E i) * Q ^ d) * eps0 ((∏ i ∈ range r, E i) * Q ^ d)
      ≤ Real.exp (4 * k * r) * (∏ i ∈ range r, y i ^ (4 * J i)) * (y' ^ (2 * d) * V ^ d) := by
    rw [map_mul, map_mul, map_prod, map_prod, map_pow, map_pow]
    calc (∏ i ∈ range r, eps1 (E i)) * eps1 Q ^ d * ((∏ i ∈ range r, eps0 (E i)) * eps0 Q ^ d)
        = ((∏ i ∈ range r, eps1 (E i)) * (∏ i ∈ range r, eps0 (E i)))
            * (eps1 Q ^ d * eps0 Q ^ d) := by ring
      _ ≤ _ := mul_le_mul hP hQQ
          (mul_nonneg (pow_nonneg he1Q0 d) (pow_nonneg (by rw [he0Q]; exact hL0) d))
          (mul_nonneg (Real.exp_pos _).le
            (Finset.prod_nonneg fun i hi => pow_nonneg (hy0 i hi) _))
  -- conclusion
  rw [← hV]
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  have h1 := mul_le_mul_of_nonneg_left hN2 hBA
  have h2 := mul_le_mul_of_nonneg_left hoff (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end ZetaMoments.HMc

#print axioms ZetaMoments.HMc.harperMeanValue
