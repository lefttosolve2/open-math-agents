import OMAStatements.S_mo_388570
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb h
  have h1 : max a b ≤ a + b := max_le (by linarith) (by linarith)
  have h2 : c + d ≤ 2 * max c d := by linarith [le_max_left c d, le_max_right c d]
  linarith
