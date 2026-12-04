import OMAStatements.S_mse_363962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_363962.main := by
  intro m n A
  open ComplexOrder in
  exact (Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self A) Matrix.PosDef.one).isUnit
