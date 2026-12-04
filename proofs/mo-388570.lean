import OMAStatements.S_mo_388570
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb h
  have h1 : max a b ≤ a + b := max_le (by linarith) (by linarith)
  have h2 : c ≤ max c d := le_max_left c d
  have h3 : d ≤ max c d := le_max_right c d
  linarith
