import OMAStatements.S_arxiv_2103_10117
import Mathlib

/-!
After substituting the definitions, `w₁₂ g₂ w₂₁ = v₁₂ g₂inv g₂ g₂inv v₂₁ = v₁₂ (g₂inv v₂₁)` by
`g₂inv g₂ = e₂` and `v₁₂ e₂ = v₁₂`, and `g₂ - e₂ = v₂₁ v₁₂`. The six identities follow by
associativity and the relations `g₂ g₂inv = e₂`, `e₂ v₂₁ = v₂₁`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_10117.main := by
  intro R _ e₁ e₂ v₁₂ v₂₁ w₁₂ w₂₁ g₁ g₂ g₂inv h1 h2 h3 h4 h5 h6 h7 h8
  subst h8 h6 h7
  have k : v₁₂ * g₂inv * g₂ * (g₂inv * v₂₁) = v₁₂ * (g₂inv * v₂₁) := by
    rw [mul_assoc v₁₂, h3, h1]
  have k4 : g₂ - e₂ = v₂₁ * v₁₂ := by
    rw [h5, add_sub_cancel_left]
  refine ⟨(sub_sub_cancel e₁ _).symm, ?_, ?_, k4.symm, ?_, ?_⟩
  · rw [sub_sub_cancel, k]
  · rw [sub_sub_cancel, k, mul_assoc]
  · rw [k4, ← mul_assoc g₂, h4, h2]
  · rw [k4, mul_assoc, mul_assoc, h3, h1]
