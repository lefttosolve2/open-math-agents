import OMAStatements.S_mo_298209
import Mathlib

open scoped TensorProduct ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have e : F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 := by
    simp only [F]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have hab2 : 0 < (a-b)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hab)))
  have h1 : 0 < 1 - w := by linarith
  positivity
