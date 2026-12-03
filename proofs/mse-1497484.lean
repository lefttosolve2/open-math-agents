import OMAStatements.S_mse_1497484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1497484.main := by
  intro p _ a ha
  exact ZMod.orderOf_dvd_card_sub_one ha
