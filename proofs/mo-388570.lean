import OMAStatements.S_mo_388570
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb hab
  have h₁ : max a b ≤ a + b := by
    exact max_le (by linarith) (by linarith)
  have h₂ : c + d ≤ 2 * max c d := by
    have hc : c ≤ max c d := le_max_left c d
    have hd : d ≤ max c d := le_max_right c d
    linarith
  linarith
