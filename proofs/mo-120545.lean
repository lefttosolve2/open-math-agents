import OMAStatements.S_mo_120545
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x hA hB
  rw [div_add_div _ _ hA hB, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (mul_ne_zero hA hB)
  · intro h; left; linarith
