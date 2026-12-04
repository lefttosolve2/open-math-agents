import OMAStatements.S_mo_388570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb h
  have h1 := le_max_left c d
  have h2 := le_max_right c d
  rw [max_le_iff]
  constructor <;> linarith
