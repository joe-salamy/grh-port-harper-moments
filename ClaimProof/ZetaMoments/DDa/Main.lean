/-
Copyright 2026 Touko Ursin.
Released under the Apache License, Version 2.0; see the file LICENSE.
-/
module

public import ClaimProof.ZetaMoments.DDa.Terms

@[expose] public section

/-!
# DDa: (M') the derivative of `ζ'/ζ` from the partial fraction expansion (M)
-/

namespace ZetaMoments.DDa

open Complex ZetaMoments.TK ZetaMoments

theorem logDerivDeriv (hPF : ZetaMoments.PartialFractions) : ZetaMoments.LogDerivDeriv := by
  obtain ⟨K, hK⟩ := hPF
  intro s hs hs1 hζ
  obtain ⟨r, hr, hball⟩ := exists_ball hs hs1 hζ
  set V : Set ℂ := Metric.ball s r with hV
  have hVo : IsOpen V := Metric.isOpen_ball
  have hsV : s ∈ V := Metric.mem_ball_self hr
  set R : ℝ := ‖s‖ + r with hR
  have hrR : r ≤ R := by have := norm_nonneg s; linarith
  have hVball : ∀ w ∈ V, w ∈ Metric.ball s (2 * r) := fun w hw =>
    Metric.ball_subset_ball (by linarith) hw
  have hwR : ∀ w ∈ V, ‖w‖ ≤ R := by
    intro w hw
    have h1 : ‖w - s‖ < r := mem_ball_iff_norm.1 hw
    have h2 : ‖w‖ ≤ ‖s‖ + ‖w - s‖ := by
      have := norm_add_le s (w - s)
      rwa [add_sub_cancel] at this
    linarith
  have hdist : ∀ w ∈ V, ∀ ρ : XiZero, r ≤ ‖w - (ρ : ℂ)‖ := by
    intro w hw ρ
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ‖w - s‖ < r := mem_ball_iff_norm.1 hw
    have hρball : (ρ : ℂ) ∈ Metric.ball s (2 * r) := by
      rw [mem_ball_iff_norm]
      calc ‖(ρ : ℂ) - s‖ = ‖(w - s) - (w - (ρ : ℂ))‖ := by congr 1; ring
        _ ≤ ‖w - s‖ + ‖w - (ρ : ℂ)‖ := norm_sub_le _ _
        _ < 2 * r := by linarith
    exact (hball _ hρball).2.2 (zeta_eq_zero_of_xi ρ.2)
  have hne : ∀ w ∈ V, ∀ ρ : XiZero, w - (ρ : ℂ) ≠ 0 := fun w hw ρ =>
    norm_pos_iff.1 (hr.trans_le (hdist w hw ρ))
  have hre : ∀ w ∈ V, 0 < w.re := fun w hw => (hball w (hVball w hw)).1
  -- the sum over the nontrivial zeros
  let F : XiZero → ℂ → ℂ := fun ρ w => (xiMult ρ : ℂ) * (1 / (w - (ρ : ℂ)) + 1 / (ρ : ℂ))
  have hFd : ∀ ρ, DifferentiableOn ℂ (F ρ) V := fun ρ w hw =>
    (hasDerivAt_zeroTerm _ (hne w hw ρ)).differentiableAt.differentiableWithinAt
  have hu : Summable (fun ρ : XiZero => 2 * R ^ 2 / r * ((xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) :=
    summable_mult_div_sq.mul_left _
  have hFle : ∀ (ρ : XiZero) (w : ℂ), w ∈ V →
      ‖F ρ w‖ ≤ 2 * R ^ 2 / r * ((xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    intro ρ w hw
    have hb := norm_zeroTerm_le hr hrR (hwR w hw) (xiZero_ne_zero ρ) (hdist w hw ρ)
    simp only [F, norm_mul, Complex.norm_natCast]
    calc (xiMult ρ : ℝ) * ‖1 / (w - (ρ : ℂ)) + 1 / (ρ : ℂ)‖
        ≤ (xiMult ρ : ℝ) * (2 * R ^ 2 / r / ‖(ρ : ℂ)‖ ^ 2) := by gcongr
      _ = 2 * R ^ 2 / r * ((xiMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by ring
  have hGsum := hasSum_deriv_of_summable_norm hu hFd hVo hFle hsV
  have hGdiff : DifferentiableAt ℂ (fun w : ℂ => ∑' ρ : XiZero, F ρ w) s :=
    (differentiableOn_tsum_of_summable_norm hu hFd hVo hFle).differentiableAt (hVo.mem_nhds hsV)
  have hFderiv : (fun ρ : XiZero => deriv (F ρ) s)
      = fun ρ : XiZero => -((xiMult ρ : ℂ) / (s - (ρ : ℂ)) ^ 2) :=
    funext fun ρ => (hasDerivAt_zeroTerm _ (hne s hsV ρ)).deriv
  rw [hFderiv] at hGsum
  -- the sum over the trivial zeros
  let T : ℕ → ℂ → ℂ := fun k w => trivTerm w k
  have hTd : ∀ k, DifferentiableOn ℂ (T k) V := fun k w hw =>
    (hasDerivAt_trivTerm k (triv_ne_zero (hre w hw) k)).differentiableAt.differentiableWithinAt
  have hv : Summable (fun k : ℕ => R / 4 * (1 / ((k : ℝ) + 1) ^ 2)) := summable_inv_succ_sq _
  have hTle : ∀ (k : ℕ) (w : ℂ), w ∈ V → ‖T k w‖ ≤ R / 4 * (1 / ((k : ℝ) + 1) ^ 2) :=
    fun k w hw => norm_trivTerm_le (hwR w hw) (hre w hw) k
  have hHsum := hasSum_deriv_of_summable_norm hv hTd hVo hTle hsV
  have hHdiff : DifferentiableAt ℂ (fun w : ℂ => ∑' k : ℕ, T k w) s :=
    (differentiableOn_tsum_of_summable_norm hv hTd hVo hTle).differentiableAt (hVo.mem_nhds hsV)
  have hTderiv : (fun k : ℕ => deriv (T k) s)
      = fun k : ℕ => 1 / (2 * ((k : ℂ) + 1) + s) ^ 2 :=
    funext fun k => (hasDerivAt_trivTerm k (triv_ne_zero hs k)).deriv
  rw [hTderiv] at hHsum
  -- assemble
  have heq : logDeriv riemannZeta =ᶠ[nhds s]
      fun w => K - 1 / (w - 1) + (∑' ρ : XiZero, F ρ w) - ∑' k : ℕ, T k w := by
    filter_upwards [hVo.mem_nhds hsV] with w hw
    obtain ⟨h1, h2, h3⟩ := hball w (hVball w hw)
    exact (hK w h1 h2 h3).2.2
  have hinv : HasDerivAt (fun w : ℂ => 1 / (w - 1)) (-1 / (s - 1) ^ 2) s := by
    have h := ((hasDerivAt_id s).sub_const 1).inv (sub_ne_zero.2 hs1)
    convert h using 1
    · ext w; simp [one_div]
    · simp
  have hrhs : HasDerivAt
      (fun w => K - 1 / (w - 1) + (∑' ρ : XiZero, F ρ w) - ∑' k : ℕ, T k w)
      (0 - (-1 / (s - 1) ^ 2) + deriv (fun w : ℂ => ∑' ρ : XiZero, F ρ w) s
        - deriv (fun w : ℂ => ∑' k : ℕ, T k w) s) s :=
    (((hasDerivAt_const s K).sub hinv).add hGdiff.hasDerivAt).sub hHdiff.hasDerivAt
  refine ⟨hrhs.differentiableAt.congr_of_eventuallyEq heq, ?_, hHsum.summable, ?_⟩
  · have := hGsum.summable.neg
    simpa using this
  · rw [heq.deriv_eq, hrhs.deriv, ← hGsum.tsum_eq, ← hHsum.tsum_eq, tsum_neg]
    ring

end ZetaMoments.DDa

#print axioms ZetaMoments.DDa.logDerivDeriv
