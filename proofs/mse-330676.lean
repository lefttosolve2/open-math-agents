import OMAStatements.S_mse_330676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_330676.main := by
  intro α S h
  exact Set.subset_empty_iff.1 h
