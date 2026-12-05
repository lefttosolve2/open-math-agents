import OMAStatements.S_mse_14697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_14697.main := by
  intro t h
  exact ZFSet.mem_asymm h (ZFSet.mem_singleton.2 rfl)
