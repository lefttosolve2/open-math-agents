import OMAStatements.S_mo_298209
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have h : F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 := by simp only [F]; ring
  refine ⟨h, ?_⟩
  rw [h]
  have h1 : 0 < (a - b)^2 := by have := sub_ne_zero.mpr hab; positivity
  have h2 : 0 < w * (1 - w) := mul_pos hw (by linarith)
  exact div_pos (mul_pos h2 h1) two_pos
