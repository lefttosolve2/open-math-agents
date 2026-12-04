import OMAStatements.S_arxiv_2211_02778
import Mathlib

/-!
Adding the two optimality inequalities (the first at `x₂`, the second at `x₁`) gives
`(penalty₂ - penalty₁) * (B x₂ - B x₁) ≤ 0`, and `penalty₂ - penalty₁ > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B p₁ p₂ _ hp x₁ x₂ h₁ h₂
  have a := h₁ x₂
  have b := h₂ x₁
  by_contra hcon
  have hlt : B x₁ < B x₂ := not_le.mp hcon
  have hpos : 0 < (p₂ - p₁) * (B x₂ - B x₁) := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hlt)
  nlinarith
