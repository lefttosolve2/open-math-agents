import OMAStatements.S_mse_600351
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_600351.main := by
  intro p _ a
  rw [add_pow_char, ← Polynomial.C_pow, ZMod.pow_card]
