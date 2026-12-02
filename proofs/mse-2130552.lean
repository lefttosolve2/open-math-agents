import OMAStatements.S_mse_2130552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2130552.main := by
  intro α x y u v h
  exact Set.pair_eq_pair_iff.mp h
