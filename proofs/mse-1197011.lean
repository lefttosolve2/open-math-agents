import OMAStatements.S_mse_1197011
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1197011.main := by
  intro p i hp h0 h1
  exact Nat.Prime.dvd_choose_self hp h0.ne' h1
