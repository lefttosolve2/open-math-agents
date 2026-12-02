import OMAStatements.S_mse_2741081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2741081.main := by
  first
    | (norm_num [Fintype.card_fun, Fintype.card_finset]; done)
    | (simp [Fintype.card_fun, Fintype.card_finset]; done)
