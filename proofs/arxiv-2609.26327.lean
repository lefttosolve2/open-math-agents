import OMAStatements.S_arxiv_2609_26327
import Mathlib

/-!
Proof of arxiv-2609.26327. All claims are polynomial identities. The derivatives of the cubic
`f` in `M` and of `H` are computed with `HasDerivAt`; with `s = 1 + 2δ`, the conditions
`H(1/2) = 0` and `H'(1/2) = 0` reduce to `β₁ s² = α₂`, and `H(1/2) = 0` is linear in `α₁`.
-/

open OMA.S_arxiv_2609_26327

namespace OMA.P_arxiv_2609_26327

theorem hasDerivAt_quad (β₂ γ₂ C M : ℝ) :
    HasDerivAt (fun M : ℝ => β₂ * M ^ 2 - β₂ * M + γ₂ * C) (2 * β₂ * M - β₂) M := by
  have a := (((hasDerivAt_pow 2 M).const_mul β₂).fun_sub ((hasDerivAt_id' M).const_mul β₂)).add_const
    (γ₂ * C)
  exact a.congr_deriv (by norm_num; ring)

theorem hasDerivAt_f (δ β₂ γ₂ C M : ℝ) :
    HasDerivAt (fun M => f δ β₂ γ₂ M C)
      ((β₂ * M ^ 2 - β₂ * M + γ₂ * C) + (M + δ) * (2 * β₂ * M - β₂)) M := by
  have h1 : HasDerivAt (fun M : ℝ => M + δ) 1 M := (hasDerivAt_id' M).add_const δ
  have := h1.fun_mul (hasDerivAt_quad β₂ γ₂ C M)
  exact this.congr_deriv (by ring)

theorem hasDerivAt_f' (δ β₂ γ₂ C M : ℝ) :
    HasDerivAt (fun M : ℝ => (β₂ * M ^ 2 - β₂ * M + γ₂ * C) + (M + δ) * (2 * β₂ * M - β₂))
      ((2 * β₂ * M - β₂) + (2 * β₂ * M - β₂) + (M + δ) * (2 * β₂)) M := by
  have c := ((hasDerivAt_id' M).add_const δ).fun_mul
    (((hasDerivAt_id' M).const_mul (2 * β₂)).sub_const β₂)
  have := (hasDerivAt_quad β₂ γ₂ C M).fun_add c
  exact this.congr_deriv (by ring)

theorem hasDerivAt_H (δ β₁ β₂ γ₁ γ₂ α₁ α₂ M : ℝ) :
    HasDerivAt (H δ β₁ β₂ γ₁ γ₂ α₁ α₂)
      ((β₁ * M - α₂ * M + β₁ * δ + γ₁ * M ^ 2 + δ * γ₁ * M) +
        (M - 1) * (β₁ - α₂ + 2 * γ₁ * M + δ * γ₁) + α₁ * γ₂ / β₂) M := by
  have hP : HasDerivAt (fun M : ℝ => β₁ * M - α₂ * M + β₁ * δ + γ₁ * M ^ 2 + δ * γ₁ * M)
      (β₁ - α₂ + 2 * γ₁ * M + δ * γ₁) M := by
    have := (((((hasDerivAt_id' M).const_mul β₁).fun_sub ((hasDerivAt_id' M).const_mul α₂)).add_const
      (β₁ * δ)).fun_add ((hasDerivAt_pow 2 M).const_mul γ₁)).fun_add
        ((hasDerivAt_id' M).const_mul (δ * γ₁))
    exact this.congr_deriv (by norm_num; ring)
  have h1 := ((hasDerivAt_id' M).sub_const 1).fun_mul hP
  have h2 := (((hasDerivAt_id' M).add_const δ).const_mul (α₁ * γ₂)).div_const β₂
  have := h1.fun_add h2
  exact this.congr_deriv (by ring)

end OMA.P_arxiv_2609_26327

open OMA.P_arxiv_2609_26327 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_26327.main := by
  intro δ β₂ γ₂ α₂ γ₁ β₁ α₁ hδ hβ₂ hγ₂ hα₂ hγ₁
  have hs : (0 : ℝ) < δ + 1 / 2 := by linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold f; field_simp; ring
  · rw [(hasDerivAt_f δ β₂ γ₂ _ _).deriv]; field_simp; ring
  · have : HasDerivAt (fun C => f δ β₂ γ₂ (1 / 2) C) ((1 / 2 + δ) * γ₂) (β₂ / (4 * γ₂)) := by
      unfold f
      have := ((hasDerivAt_id' (β₂ / (4 * γ₂))).const_mul γ₂).const_add
        (β₂ * (1 / 2) ^ 2 - β₂ * (1 / 2))
      have := this.const_mul (1 / 2 + δ)
      exact this.congr_deriv (by ring)
    rw [this.deriv]; ring
  · positivity
  · have e : deriv (fun M => f δ β₂ γ₂ M (β₂ / (4 * γ₂))) = fun M =>
        (β₂ * M ^ 2 - β₂ * M + γ₂ * (β₂ / (4 * γ₂))) + (M + δ) * (2 * β₂ * M - β₂) := by
      funext M; exact (hasDerivAt_f δ β₂ γ₂ _ M).deriv
    rw [e, (hasDerivAt_f' δ β₂ γ₂ _ _).deriv]; ring
  · positivity
  · unfold snBeta; field_simp; ring
  · intro hH hH'
    rw [(hasDerivAt_H δ β₁ β₂ γ₁ γ₂ α₁ α₂ _).deriv] at hH'
    unfold H at hH
    have hb : β₂ ≠ 0 := hβ₂.ne'
    have e1 : α₁ * γ₂ / β₂ * (1 + 2 * δ) =
        (β₁ * (1 / 2) - α₂ * (1 / 2) + β₁ * δ + γ₁ * (1 / 2) ^ 2 + δ * γ₁ * (1 / 2)) := by
      have : α₁ * γ₂ * (1 / 2 + δ) / β₂ = α₁ * γ₂ / β₂ * (1 / 2 + δ) := by ring
      rw [this] at hH
      linarith
    have key : β₁ * (1 + 2 * δ) ^ 2 = α₂ := by
      have hs' : (1 + 2 * δ) ≠ 0 := by linarith
      have e2 : α₁ * γ₂ / β₂ = (β₁ * (1 / 2) - α₂ * (1 / 2) + β₁ * δ + γ₁ * (1 / 2) ^ 2 +
          δ * γ₁ * (1 / 2)) / (1 + 2 * δ) := by
        rw [← e1]; field_simp
      rw [e2] at hH'
      field_simp at hH'
      nlinarith
    have hs2 : (0 : ℝ) < (1 + 2 * δ) ^ 2 := by positivity
    field_simp
    nlinarith
  · unfold H
    have hb : β₂ ≠ 0 := hβ₂.ne'
    have hg : γ₂ ≠ 0 := hγ₂.ne'
    have hs' : (2 * δ + 1) ≠ 0 := by linarith
    constructor
    · intro h
      field_simp at h ⊢
      linarith
    · intro h
      rw [h]
      field_simp
      ring
