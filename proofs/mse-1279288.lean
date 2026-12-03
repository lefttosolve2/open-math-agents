import OMAStatements.S_mse_1279288
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1279288.main := by
  intro α A B hB hs hA
  exact hB (hA.subset hs)
