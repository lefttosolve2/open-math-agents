import OMAStatements.S_mse_961112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_961112.main := by
  intro n h
  exact (Int.even_pow.mp h).1
