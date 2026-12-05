import OMAStatements.S_mse_27014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_27014.main := by
  intro p a b hp h
  exact hp.prime.dvd_or_dvd h
