import OMAStatements.S_mse_1054448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1054448.main := by
  intro n
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]
