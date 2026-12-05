import OMAStatements.S_mo_50804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_50804.main := by
  intro p hp α β
  have hp' : 1 + p * 2 ≠ 0 := by rwa [mul_comm]
  have ha : α = p * (2 + p) ^ 3 / (1 + 2 * p) ^ 3 := rfl
  have hb : β = p ^ 3 * (2 + p) / (1 + 2 * p) := rfl
  clear_value α β
  subst ha hb
  rw [mul_comm 2 p]
  field_simp
  ring
