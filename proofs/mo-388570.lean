import OMAStatements.S_mo_388570
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_388570.main := by
  intro a b c d ha hb hab
  calc
    max a b ≤ a + b := by
      apply max_le
      · linarith only [hb]
      · linarith only [ha]
    _ ≤ c + d := hab
    _ ≤ 2 * max c d := by
      linarith only [le_max_left c d, le_max_right c d]
