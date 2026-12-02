import OMAStatements.S_mse_328655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_328655.main := by
  intro p k hp hk hkp
  exact hp.dvd_choose_self (by omega) hkp
