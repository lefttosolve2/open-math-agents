import OMAStatements.S_mo_298209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have e : F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 := by
    simp only [F]
    ring
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : 0 < (a - b) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1))
  have h3 : 0 < w * (1 - w) := mul_pos hw (by linarith)
  have h4 := mul_pos h3 h2
  linarith
