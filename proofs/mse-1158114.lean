import OMAStatements.S_mse_1158114
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1158114.main := by
  intro a b _ _
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> omega
