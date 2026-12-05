import OMAStatements.S_mse_2742666
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2742666.main := by
  intro a m n
  exact ⟨pow_add a m n, (pow_mul a m n).symm⟩
