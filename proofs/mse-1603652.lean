import OMAStatements.S_mse_1603652
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1603652.main := by
  intro a b a' b' c h1 h2
  have e : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [e]
  exact dvd_add (h2.mul_left a) (h1.mul_right b')
