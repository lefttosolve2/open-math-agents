import OMAStatements.S_mse_641443
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_641443.main := by
  intro a b n hn
  exact Odd.add_dvd_pow_add_pow a b hn
