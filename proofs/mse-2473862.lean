import OMAStatements.S_mse_2473862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2473862.main := by
  intro α _ n _
  exact Sym.card_sym_eq_choose n
