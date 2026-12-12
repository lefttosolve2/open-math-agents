import OMAStatements.S_mse_1723617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1723617.main := by
  intro n _ hn
  rw [ZMod.card_units_eq_totient]
  exact Nat.totient_even hn
