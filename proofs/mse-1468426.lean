import OMAStatements.S_mse_1468426
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1468426.main := by
  intro n hn
  exact Nat.frequently_atTop_iff_infinite.mp (Nat.frequently_atTop_modEq_one (by omega))
