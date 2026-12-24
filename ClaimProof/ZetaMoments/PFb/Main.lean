/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.Basic
public import ClaimProof.ZetaMoments.TK.Toolkit

@[expose] public section

/-!
# (M) Partial fractions of `ζ'/ζ` over all zeros

`ζ(s) · s(s-1) · Gammaℝ(s) = 2 ξ(s)` for `Re s > 0`, `s ≠ 1`; take logarithmic derivatives, insert
Hadamard's partial fractions for `ξ` and the digamma series for the Gamma factor.
-/

namespace ZetaMoments.PFb

open Complex ZetaMoments.TK ZetaMoments

/-- `ζ'/ζ = ξ'/ξ − 1/s − 1/(s−1) − (−½ log π + ½ ψ(s/2))` for `Re s > 0`, `s ≠ 1`, `ζ(s) ≠ 0`
(`ZetaMoments.TK.logDeriv_riemannZeta_eq_of_re_pos`, rearranged). -/
theorem logDeriv_riemannZeta_eq {s : ℂ} (hs0 : 0 < s.re) (hne1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    riemannXi s ≠ 0 ∧ logDeriv riemannZeta s
      = logDeriv riemannXi s - 1 / s - 1 / (s - 1)
          - (-(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma (s / 2)) := by
  obtain ⟨h1, h2⟩ := logDeriv_riemannZeta_eq_of_re_pos hs0 hne1 hζ
  exact ⟨h1, h2.trans (by ring)⟩

/-- The trivial-zero term is half a term of the digamma series at `w = s/2 + 1`. -/
theorem trivTerm_eq {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    trivTerm s k = (1 / 2) * (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (s / 2 + 1))) := by
  unfold trivTerm
  have h1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h2 : 2 * ((k : ℂ) + 1) + s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [k.cast_nonneg (α := ℝ)]
  have h3 : (k : ℂ) + (s / 2 + 1) = (2 * ((k : ℂ) + 1) + s) / 2 := by ring
  rw [h3]
  field_simp

/-- `∑ₖ trivTerm s k = ½ (ψ(s/2+1) − ψ(1))` for `Re s > 0`. -/
theorem hasSum_trivTerm {s : ℂ} (hs : 0 < s.re) :
    HasSum (trivTerm s) ((1 / 2) * (digamma (s / 2 + 1) - digamma 1)) := by
  have hne : ∀ n : ℕ, s / 2 + 1 ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [n.cast_nonneg (α := ℝ)]
  have hD := (Complex.hasSum_digamma hne).mul_left (1 / 2 : ℂ)
  have hfun : trivTerm s
      = fun k : ℕ => (1 / 2 : ℂ) * (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (s / 2 + 1))) :=
    funext fun k => trivTerm_eq hs k
  rw [digamma_one, sub_neg_eq_add, hfun]
  exact hD

/-- (M) Partial fractions of `ζ'/ζ` over all zeros. -/
theorem partialFractions : ZetaMoments.PartialFractions := by
  obtain ⟨b, hb⟩ := exists_logDeriv_riemannXi_eq_add_tsum_zeros
  refine ⟨b + (1 / 2) * (Real.log Real.pi : ℂ) - (1 / 2) * digamma 1, fun s hs hs1 hζ => ?_⟩
  obtain ⟨hx, hlog⟩ := logDeriv_riemannZeta_eq hs hs1 hζ
  obtain ⟨hsum, hxi⟩ := hb s hx
  have hsum' : Summable (fun ρ : XiZero => (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) := by
    simp only [one_div]
    exact hsum
  have hxi' : logDeriv riemannXi s
      = b + ∑' ρ : XiZero, (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
    simp only [one_div]
    exact hxi
  have hT := hasSum_trivTerm hs
  have hne0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hdg : digamma (s / 2 + 1) = digamma (s / 2) + (s / 2)⁻¹ :=
    digamma_apply_add_one _ (fun m h => by
      have := congrArg Complex.re h
      simp at this
      linarith [m.cast_nonneg (α := ℝ)])
  refine ⟨hsum', hT.summable, ?_⟩
  rw [hlog, hxi', hT.tsum_eq, hdg]
  generalize (∑' ρ : XiZero, (xiMult ρ : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) = S
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

end ZetaMoments.PFb

#print axioms ZetaMoments.PFb.partialFractions
