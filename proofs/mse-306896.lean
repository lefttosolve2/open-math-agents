import OMAStatements.S_mse_306896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_306896.main := by
  intro p k hp h1 h2
  have h3 := hp.two_le
  exact hp.dvd_choose_self (by omega) (by omega)
