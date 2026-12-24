/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.DPa.Count
public import ClaimProof.ZetaMoments.DPa.Osc

@[expose] public section

/-!
# DPa: Soundararajan's Lemma 3 (moments of Dirichlet polynomials over primes)

Expansion over tuples `q : Fin k → S`, grouped by the product `n = ∏ q`.
-/

namespace ZetaMoments.DPa

open Finset Complex

/-- `k`-tuples of elements of `S`. -/
def tuples (k : ℕ) (S : Finset ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => S

/-- Products of `k`-tuples of elements of `S`. -/
def tupProds (k : ℕ) (S : Finset ℕ) : Finset ℕ := (tuples k S).image (fun q => ∏ i, q i)

/-- Coefficient of `n^{-it}` in the `k`-th power of `∑_{p ∈ S} c p p^{-it}`. -/
noncomputable def coeffB (k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, c (q i)

theorem tuples_maps (k : ℕ) (S : Finset ℕ) : ∀ q ∈ tuples k S, (∏ i, q i) ∈ tupProds k S :=
  fun _ hq => Finset.mem_image_of_mem _ hq

theorem mem_tuples {k : ℕ} {S : Finset ℕ} {q : Fin k → ℕ} : q ∈ tuples k S ↔ ∀ i, q i ∈ S :=
  Fintype.mem_piFinset

theorem log_sep {m n : ℕ} {X : ℝ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmX : (m : ℝ) ≤ X)
    (hnX : (n : ℝ) ≤ X) (hne : m ≠ n) : 1 / X ≤ |Real.log n - Real.log m| := by
  wlog h : m < n generalizing m n
  · have h' : n < m := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    rw [abs_sub_comm]
    exact this hn hm hnX hmX (Ne.symm hne) h'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log m - Real.log n ≤ (m : ℝ) / n - 1 := by
    rw [← Real.log_div hm0.ne' hn0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
  have h2 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hu : (n : ℝ) * (1 / n) = 1 := mul_one_div_cancel hn0.ne'
  have hu0 : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn0
  have h3 : (m : ℝ) / n = m * (1 / n) := by ring
  have h4 : (m : ℝ) * (1 / n) ≤ ((n : ℝ) - 1) * (1 / n) :=
    mul_le_mul_of_nonneg_right (by linarith) hu0.le
  have h5 : ((n : ℝ) - 1) * (1 / n) = (n : ℝ) * (1 / n) - 1 / n := by ring
  have h6 : 1 / X ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 hnX
  have h7 : 1 / X ≤ Real.log n - Real.log m := by linarith
  exact h7.trans (le_abs_self _)

theorem sum_pow_eq (k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    (∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))) ^ k
      = ∑ n ∈ tupProds k S, coeffB k S c n * Complex.exp (-(Real.log n * t * I)) := by
  rw [Finset.sum_pow']
  refine Eq.trans (Finset.sum_fiberwise_of_maps_to (tuples_maps k S) _).symm ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeffB, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_filter] at hq
  have hq1 := mem_tuples.mp hq.1
  have hq2 : ∏ i, q i = n := hq.2
  rw [Finset.prod_mul_distrib]
  congr 1
  have hterm : ∀ i : Fin k,
      ((q i : ℕ) : ℂ) ^ (-(t * I)) = Complex.exp (-(Real.log (q i) * t * I)) := by
    intro i
    have hne0 : ((q i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (hS _ (hq1 i)).ne_zero
    rw [Complex.cpow_def_of_ne_zero hne0, ← Complex.natCast_log]
    congr 1
    ring
  simp_rw [hterm]
  rw [← Complex.exp_sum]
  congr 1
  rw [← hq2, Nat.cast_prod,
    Real.log_prod (fun i _ => by exact_mod_cast (hS _ (hq1 i)).ne_zero),
    Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_neg_distrib]

theorem norm_coeffB_le (k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) :
    ‖coeffB k S c n‖ ≤ ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖ := by
  rw [coeffB]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [norm_prod]

theorem sum_norm_sq_coeffB_le (k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ n ∈ tupProds k S, ‖coeffB k S c n‖ ^ 2
      ≤ (k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by
  have h1 : ∀ n ∈ tupProds k S, ‖coeffB k S c n‖ ^ 2
      ≤ (k.factorial : ℝ) *
        ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖ ^ 2 := by
    intro n _
    have ha := norm_coeffB_le k S c n
    have hb : (∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖) ^ 2
        ≤ (((tuples k S).filter (fun q => ∏ i, q i = n)).card : ℝ) *
          ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), (∏ i, ‖c (q i)‖) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hc' : ((tuples k S).filter (fun q => ∏ i, q i = n)).card ≤ k.factorial :=
      card_fiber_le k S hS n
    have hc : (((tuples k S).filter (fun q => ∏ i, q i = n)).card : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast hc'
    have hd : ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), (∏ i, ‖c (q i)‖) ^ 2
        = ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖ ^ 2 :=
      Finset.sum_congr rfl fun q _ => (Finset.prod_pow _ _ _).symm
    have he : 0 ≤ ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖ ^ 2 :=
      Finset.sum_nonneg fun q _ => Finset.prod_nonneg fun i _ => by positivity
    calc ‖coeffB k S c n‖ ^ 2
        ≤ (∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ha 2
      _ ≤ (((tuples k S).filter (fun q => ∏ i, q i = n)).card : ℝ) *
          ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), (∏ i, ‖c (q i)‖) ^ 2 := hb
      _ ≤ (k.factorial : ℝ) *
          ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖ ^ 2 := by
          rw [hd]
          exact mul_le_mul_of_nonneg_right hc he
  calc ∑ n ∈ tupProds k S, ‖coeffB k S c n‖ ^ 2
      ≤ ∑ n ∈ tupProds k S, (k.factorial : ℝ) *
          ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖ ^ 2 :=
        Finset.sum_le_sum h1
    _ = (k.factorial : ℝ) * ∑ q ∈ tuples k S, ∏ i, ‖c (q i)‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to (tuples_maps k S) _
    _ = (k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by
        rw [Finset.sum_pow']
        rfl

theorem sum_norm_coeffB_le (k : ℕ) (S : Finset ℕ) (c : ℕ → ℂ) :
    ∑ n ∈ tupProds k S, ‖coeffB k S c n‖ ≤ (∑ p ∈ S, ‖c p‖) ^ k := by
  calc ∑ n ∈ tupProds k S, ‖coeffB k S c n‖
      ≤ ∑ n ∈ tupProds k S,
          ∑ q ∈ (tuples k S).filter (fun q => ∏ i, q i = n), ∏ i, ‖c (q i)‖ :=
        Finset.sum_le_sum fun n _ => norm_coeffB_le k S c n
    _ = ∑ q ∈ tuples k S, ∏ i, ‖c (q i)‖ :=
        Finset.sum_fiberwise_of_maps_to (tuples_maps k S) _
    _ = (∑ p ∈ S, ‖c p‖) ^ k := by
        rw [Finset.sum_pow']
        rfl

theorem tupProds_bounds (k : ℕ) (S : Finset ℕ) (x : ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ x) :
    ∀ n ∈ tupProds k S, 1 ≤ n ∧ (n : ℝ) ≤ x ^ k := by
  intro n hn
  obtain ⟨q, hq, hqn⟩ := Finset.mem_image.mp hn
  have hqn' : ∏ i, q i = n := hqn
  subst hqn'
  have hq1 := mem_tuples.mp hq
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => (hS _ (hq1 i)).1.ne_zero)
  · rw [Nat.cast_prod]
    calc ∏ i, ((q i : ℕ) : ℝ) ≤ ∏ _i : Fin k, x :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hS _ (hq1 i)).2)
      _ = x ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem card_le_of_primes_le (S : Finset ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ x) : (S.card : ℝ) ≤ x := by
  have hsub : S ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨(hS p hp).1.pos, Nat.le_floor (hS p hp).2⟩
  have h1 : S.card ≤ ⌊x⌋₊ := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  calc (S.card : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ x := Nat.floor_le hx

theorem dirichletPolyMoment : ZetaMoments.DirichletPolyMoment := by
  intro k x a b S c hab hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hL : ∫ t in a..b, ‖∑ p ∈ (∅ : Finset ℕ), c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * 0)
          = b - a := by simp
      have hR : ((b - a) * ((Nat.factorial 0 : ℕ) : ℝ) + 2 * x ^ (2 * 0)) *
          (∑ p ∈ (∅ : Finset ℕ), ‖c p‖ ^ 2) ^ 0 = b - a + 2 := by simp
      exact hL.trans_le ((by linarith : b - a ≤ b - a + 2).trans_eq hR.symm)
    · have hk' : k ≠ 0 := hk.ne'
      have h2k : 2 * k ≠ 0 := by omega
      have hL : ∫ t in a..b, ‖∑ p ∈ (∅ : Finset ℕ), c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * k)
          = 0 := by
        have h0 : (fun t : ℝ => ‖∑ p ∈ (∅ : Finset ℕ), c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * k))
            = fun _ => (0 : ℝ) := by
          funext t
          rw [Finset.sum_empty, norm_zero, zero_pow h2k]
        rw [h0]
        exact intervalIntegral.integral_zero
      have hR : ((b - a) * ((Nat.factorial k : ℕ) : ℝ) + 2 * x ^ (2 * k)) *
          (∑ p ∈ (∅ : Finset ℕ), ‖c p‖ ^ 2) ^ k = 0 := by
        rw [Finset.sum_empty, zero_pow hk', mul_zero]
      exact hL.trans_le hR.symm.le
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hx2 : (2 : ℝ) ≤ x :=
    le_trans (by exact_mod_cast (hS p0 hp0).1.two_le) (hS p0 hp0).2
  have hx0 : (0 : ℝ) < x := by linarith
  have hX : (0 : ℝ) < x ^ k := pow_pos hx0 k
  have hV0 : 0 ≤ ∑ p ∈ S, ‖c p‖ ^ 2 := Finset.sum_nonneg fun p _ => by positivity
  have hbd := tupProds_bounds k S x hS
  have hpt : ∀ t : ℝ, ‖∑ p ∈ S, c p * (p : ℂ) ^ (-(t * I))‖ ^ (2 * k)
      = ‖∑ n ∈ tupProds k S, coeffB k S c n * Complex.exp (-(Real.log n * t * I))‖ ^ 2 := by
    intro t
    rw [← sum_pow_eq k S c hSp t, norm_pow, ← pow_mul, mul_comm k 2]
  simp_rw [hpt]
  have hsep : ∀ m ∈ tupProds k S, ∀ n ∈ tupProds k S, m ≠ n →
      1 / x ^ k ≤ |Real.log n - Real.log m| := by
    intro m hm n hn hmn
    exact log_sep (hbd m hm).1 (hbd n hn).1 (hbd m hm).2 (hbd n hn).2 hmn
  have hosc := integral_norm_sq_le (tupProds k S) (fun n : ℕ => Real.log n) (coeffB k S c)
    (1 / x ^ k) a b (one_div_pos.mpr hX) hsep
  have hB2 := sum_norm_sq_coeffB_le k S c hSp
  have hB1 := sum_norm_coeffB_le k S c
  have hB1nn : 0 ≤ ∑ n ∈ tupProds k S, ‖coeffB k S c n‖ :=
    Finset.sum_nonneg fun n _ => norm_nonneg _
  have hcard := card_le_of_primes_le S x hx0.le hS
  have hCS : (∑ p ∈ S, ‖c p‖) ^ 2 ≤ x * ∑ p ∈ S, ‖c p‖ ^ 2 := by
    calc (∑ p ∈ S, ‖c p‖) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, ‖c p‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ x * ∑ p ∈ S, ‖c p‖ ^ 2 := mul_le_mul_of_nonneg_right hcard hV0
  have hoff : (∑ n ∈ tupProds k S, ‖coeffB k S c n‖) ^ 2
      ≤ x ^ k * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by
    calc (∑ n ∈ tupProds k S, ‖coeffB k S c n‖) ^ 2
        ≤ ((∑ p ∈ S, ‖c p‖) ^ k) ^ 2 := pow_le_pow_left₀ hB1nn hB1 2
      _ = ((∑ p ∈ S, ‖c p‖) ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm k 2]
      _ ≤ (x * ∑ p ∈ S, ‖c p‖ ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) hCS k
      _ = x ^ k * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := mul_pow _ _ _
  have h2 : 2 / (1 / x ^ k) = 2 * x ^ k := by rw [div_div_eq_mul_div, div_one]
  have hba : 0 ≤ b - a := by linarith
  calc ∫ t in a..b,
        ‖∑ n ∈ tupProds k S, coeffB k S c n * Complex.exp (-(Real.log n * t * I))‖ ^ 2
      ≤ (b - a) * ∑ n ∈ tupProds k S, ‖coeffB k S c n‖ ^ 2
        + 2 / (1 / x ^ k) * (∑ n ∈ tupProds k S, ‖coeffB k S c n‖) ^ 2 := hosc
    _ ≤ (b - a) * ((k.factorial : ℝ) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k)
        + 2 * x ^ k * (x ^ k * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k) := by
        rw [h2]
        exact add_le_add (mul_le_mul_of_nonneg_left hB2 hba)
          (mul_le_mul_of_nonneg_left hoff (by positivity))
    _ = ((b - a) * (k.factorial : ℝ) + 2 * x ^ (2 * k)) * (∑ p ∈ S, ‖c p‖ ^ 2) ^ k := by ring

end ZetaMoments.DPa

#print axioms ZetaMoments.DPa.dirichletPolyMoment
