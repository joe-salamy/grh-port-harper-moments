/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib
public import ClaimProof.ZetaMoments.HarperBasic
public import ClaimProof.ZetaMoments.HDa.Sums

@[expose] public section

namespace ZetaMoments.HDa

open Complex

/-- The pointwise partition into the main set, the sets S(j) and the bad set. -/
theorem partition_bound {n : ℕ} {f lam M Main : ℝ} (g : ℕ → ℕ → ℝ) (θ q : ℕ → ℝ)
    (Side : ℕ → ℕ → ℝ)
    (hlam : 0 < lam) (hM0 : 0 ≤ M) (hMain : 0 ≤ Main) (hSide : ∀ j l, 0 ≤ Side j l)
    (H1 : (∀ i ≤ n, g i n ≤ θ i) → q n ≤ 1 → f ≤ Main)
    (H2 : ∀ j, j < n → (∀ i ≤ j, g i j ≤ θ i) → q j ≤ 1 →
      ∀ l, j < l → l ≤ n → θ (j + 1) < g (j + 1) l → f ≤ Side j l)
    (HQ : ∀ j ≤ n, 1 < q j → 1 ≤ M)
    (H0 : ∀ l ≤ n, θ 0 < g 0 l → 1 ≤ M) :
    f ≤ Main + ∑ j ∈ Finset.range n, ∑ l ∈ Finset.Ioc j n, Side j l
        + (lam * f ^ 2 + M / lam) := by
  have hS0 : 0 ≤ ∑ j ∈ Finset.range n, ∑ l ∈ Finset.Ioc j n, Side j l :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ => hSide j l))
  have hB0 : 0 ≤ lam * f ^ 2 + M / lam := by positivity
  by_cases hM : 1 ≤ M
  · have h1 := le_sq_add_inv (f := f) hlam
    have h2 : 1 / lam ≤ M / lam := by gcongr
    linarith
  · have hq : ∀ j ≤ n, q j ≤ 1 := fun j hj => by
      by_contra hc; exact hM (HQ j hj (not_le.mp hc))
    have hg0 : ∀ l ≤ n, g 0 l ≤ θ 0 := fun l hl => by
      by_contra hc; exact hM (H0 l hl (not_le.mp hc))
    have key : ∀ j ≤ n, (∀ i ≤ j, ∀ l, i ≤ l → l ≤ n → g i l ≤ θ i) ∨
        ∃ j', j' < j ∧ (∀ i ≤ j', ∀ l, i ≤ l → l ≤ n → g i l ≤ θ i) ∧
          ∃ l, j' < l ∧ l ≤ n ∧ θ (j' + 1) < g (j' + 1) l := by
      intro j
      induction j with
      | zero =>
        intro _
        left
        intro i hi l _ hl
        obtain rfl : i = 0 := by omega
        exact hg0 l hl
      | succ j ih =>
        intro hj
        rcases ih (by omega) with hgood | ⟨j', hj', hgood, hex⟩
        · by_cases hall : ∀ l, j + 1 ≤ l → l ≤ n → g (j + 1) l ≤ θ (j + 1)
          · left
            intro i hi l hil hl
            rcases Nat.lt_or_ge i (j + 1) with h | h
            · exact hgood i (by omega) l hil hl
            · obtain rfl : i = j + 1 := by omega
              exact hall l hil hl
          · right
            push Not at hall
            obtain ⟨l, hl1, hl2, hl3⟩ := hall
            exact ⟨j, by omega, hgood, l, by omega, hl2, hl3⟩
        · right
          exact ⟨j', by omega, hgood, hex⟩
    rcases key n le_rfl with hgood | ⟨j', hj', hgood, l, hl1, hl2, hl3⟩
    · have := H1 (fun i hi => hgood i hi n hi le_rfl) (hq n le_rfl)
      linarith
    · have h1 := H2 j' hj' (fun i hi => hgood i hi j' hi (by omega)) (hq j' (by omega))
        l hl1 hl2 hl3
      have h2 : Side j' l ≤ ∑ l ∈ Finset.Ioc j' n, Side j' l :=
        Finset.single_le_sum (fun l _ => hSide j' l) (Finset.mem_Ioc.mpr ⟨hl1, hl2⟩)
      have h3 : ∑ l ∈ Finset.Ioc j' n, Side j' l
          ≤ ∑ j ∈ Finset.range n, ∑ l ∈ Finset.Ioc j n, Side j l :=
        Finset.single_le_sum (f := fun j => ∑ l ∈ Finset.Ioc j n, Side j l)
          (fun j _ => Finset.sum_nonneg (fun l _ => hSide j l)) (Finset.mem_range.mpr hj')
      linarith

/-- Integrating a pointwise bound by a sum of four continuous functions. -/
theorem integral_le_four {a b : ℝ} (hab : a ≤ b) {f A1 A2 A3 A4 : ℝ → ℝ}
    (hf : Continuous f) (h1 : Continuous A1) (h2 : Continuous A2) (h3 : Continuous A3)
    (h4 : Continuous A4) (h : ∀ t ∈ Set.Icc a b, f t ≤ A1 t + A2 t + A3 t + A4 t) :
    ∫ t in a..b, f t ≤ (∫ t in a..b, A1 t) + (∫ t in a..b, A2 t) + (∫ t in a..b, A3 t)
      + ∫ t in a..b, A4 t := by
  have ii : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g MeasureTheory.volume a b :=
    fun g hg => hg.intervalIntegrable a b
  have hm := intervalIntegral.integral_mono_on hab (ii _ hf)
    (ii _ (((h1.add h2).add h3).add h4)) h
  have e1 := intervalIntegral.integral_add (ii _ ((h1.add h2).add h3)) (ii _ h4)
  have e2 := intervalIntegral.integral_add (ii _ (h1.add h2)) (ii _ h3)
  have e3 := intervalIntegral.integral_add (ii _ h1) (ii _ h2)
  simp only [Pi.add_apply] at e1 e2 e3 hm
  linarith

end ZetaMoments.HDa
