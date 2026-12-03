import OMAStatements.S_mse_1087671
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1087671.main := by
  intro p _ G _ hc _
  exact IsPGroup.commutative_of_card_eq_prime_sq hc
