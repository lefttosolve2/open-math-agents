import OMAStatements.S_mse_500530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_500530.main := by
  intro G _ h a b
  apply h a b b a b⁻¹
  simp
