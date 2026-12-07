import OMAStatements.S_mo_392907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hK x h hh
  have := hK (x - h) x
  have := hK (x + h) x
  have := abs_add_le (f (x - h) - f x) (f (x + h) - f x)
  rw [div_le_iff₀ (abs_pos.2 hh), show f (x - h) + f (x + h) - 2 * f x = f (x - h) - f x + (f (x + h) - f x) by ring]
  simp_all
  linarith
