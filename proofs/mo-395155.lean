import OMAStatements.S_mo_395155
import Mathlib

open OMA.S_mo_395155


theorem OMA.solution : type_of% @OMA.S_mo_395155.main := by
  refine ⟨fun X Y => ?_, by simp [Module.finrank_matrix]⟩
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]
