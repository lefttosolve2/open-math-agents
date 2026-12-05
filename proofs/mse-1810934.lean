import OMAStatements.S_mse_1810934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1810934.main := by
  intro n hn hp
  exact Nat.minFac_sq_le_self hn hp
