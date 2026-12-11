import OMAStatements.S_mse_4135282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4135282.main := by
  intro K V W _ _ _ _ _ φ h
  exact LinearMap.dualMap_surjective_of_injective h
