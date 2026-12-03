import OMAStatements.S_mo_298209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab
  have hsq : 0 < (a - b) ^ 2 := by
    have : a - b ≠ 0 := sub_ne_zero.mpr hab
    positivity
  have key : (w*a+(1-w)*b)*(t-(w*a+(1-w)*b)/2) - (w*(a*(t-a/2)) + (1-w)*(b*(t-b/2)))
      = w*(1-w)*(a-b)^2/2 := by ring
  refine ⟨key, ?_⟩
  show 0 < (w*a+(1-w)*b)*(t-(w*a+(1-w)*b)/2) - (w*(a*(t-a/2)) + (1-w)*(b*(t-b/2)))
  rw [key]
  have : 0 < 1 - w := by linarith
  positivity

