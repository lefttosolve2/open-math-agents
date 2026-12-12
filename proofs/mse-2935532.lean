import OMAStatements.S_mse_2935532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2935532.main := by
  intro a b G ha h n
  have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h (n + 1) (by omega), Nat.add_sub_cancel, ih]
    first | (field_simp; ring) | field_simp
