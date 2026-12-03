import OMAStatements.S_mse_1344904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1344904.main := by
  intro K V W _ _ _ _ _ T
  exact LinearMap.ker_dualMap_eq_dualAnnihilator_range T
