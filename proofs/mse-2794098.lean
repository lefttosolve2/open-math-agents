import OMAStatements.S_mse_2794098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2794098.main := by
  intro G _ a
  first
    | exact Subgroup.zpowers_inv
    | exact Subgroup.zpowers_inv a
