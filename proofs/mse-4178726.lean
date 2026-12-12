import OMAStatements.S_mse_4178726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4178726.main := by
  intro n m A x y c
  constructor
  · exact Matrix.mulVec_add A x y
  · exact Matrix.mulVec_smul A c x
