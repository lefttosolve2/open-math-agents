import OMAStatements.S_mse_104035
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_104035.main := by
  intro α A B C h hd x hx hb
  exact Set.disjoint_left.mp hd hb (h hx)
