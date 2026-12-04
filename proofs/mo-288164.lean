import OMAStatements.S_mo_288164
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288164.main) := by
  intro h
  have := h _ irrational_sqrt_two 0 1 one_pos
  simp [OMA.S_mo_288164.count, eq_comm (a := (0 : ℤ)), Nat.cast_add_one_ne_zero] at this
