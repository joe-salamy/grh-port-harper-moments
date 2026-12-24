/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# DPa: counting tuples of primes with a given product

For a finset `S` of primes, the number of `q : Fin k → S` with `∏ q = n` is at most `k!`.
-/

namespace ZetaMoments.DPa

open Finset

theorem card_fiber_le (k : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ((Fintype.piFinset fun _ : Fin k => S).filter (fun q => ∏ i, q i = n)).card ≤ k.factorial := by
  classical
  set F := (Fintype.piFinset fun _ : Fin k => S).filter (fun q => ∏ i, q i = n) with hF
  have hperm : ∀ q ∈ F, List.Perm (List.ofFn q) n.primeFactorsList := by
    intro q hq
    rw [hF, Finset.mem_filter, Fintype.mem_piFinset] at hq
    apply Nat.primeFactorsList_unique
    · rw [List.prod_ofFn]; exact hq.2
    · intro p hp
      rw [List.mem_ofFn'] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hS _ (hq.1 i)
  rcases F.eq_empty_or_nonempty with h | ⟨q0, hq0⟩
  · rw [h]; simp
  · have hlen : n.primeFactorsList.length = k := by
      rw [← (hperm q0 hq0).length_eq, List.length_ofFn]
    calc F.card ≤ (n.primeFactorsList.permutations.toFinset).card := by
          apply Finset.card_le_card_of_injOn (fun q => List.ofFn q)
          · intro q hq
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
            exact hperm q hq
          · intro q1 _ q2 _ h
            exact List.ofFn_injective h
      _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, hlen]

end ZetaMoments.DPa
