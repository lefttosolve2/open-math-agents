import OMAStatements.S_mse_4230110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4230110.main := by
  intro a b c ha h
  have key : a * (-b / (2 * a) + 1) ^ 2 + b * (-b / (2 * a) + 1) + c = a * (-b / (2 * a) - 1) ^ 2 + b * (-b / (2 * a) - 1) + c := by
    first
      | (field_simp; ring)
      | field_simp
  have h2 := @h (-b / (2 * a) + 1) (-b / (2 * a) - 1) key
  linarith
