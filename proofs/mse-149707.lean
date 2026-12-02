import OMAStatements.S_mse_149707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_149707.main := by
  intro p r hp h1 h2
  exact hp.dvd_choose_self (by omega) h2
