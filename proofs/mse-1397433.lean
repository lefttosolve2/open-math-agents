import OMAStatements.S_mse_1397433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1397433.main := by
  intro a b A B ha hb n
  have ha' : a ^ (n + 2) = a ^ (n + 1) + a ^ n := by linear_combination a ^ n * ha
  have hb' : b ^ (n + 2) = b ^ (n + 1) + b ^ n := by linear_combination b ^ n * hb
  rw [ha', hb']
  ring
