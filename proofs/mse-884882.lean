import OMAStatements.S_mse_884882
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_884882.main := by
  intro K F _ _ _ h
  exact Subalgebra.bot_eq_top_of_finrank_eq_one h
