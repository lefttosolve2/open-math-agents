import OMAStatements.S_mse_225293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_225293.main := by
  intro α β ι f A
  exact (Set.image_iUnion).symm
