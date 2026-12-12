import OMAStatements.S_mse_903966
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_903966.main := by
  intro n hn x y h
  exact (Odd.strictMono_pow hn).injective h
