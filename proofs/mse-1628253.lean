import OMAStatements.S_mse_1628253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1628253.main := by
  intro X _ _ Y
  first
    | infer_instance
    | (haveI : TopologicalSpace.SecondCountableTopology X := UniformSpace.secondCountable_of_separable X; infer_instance)
