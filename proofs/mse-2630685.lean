import OMAStatements.S_mse_2630685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2630685.main := by
  intro a b c h1 h2
  exact Nat.gcd_div h1 h2
