import OMAStatements.S_mo_380588
import Mathlib

-- det is multiplicative and commutes with conjugate transpose.

theorem OMA.solution : type_of% @OMA.S_mo_380588.main := by
  intro n A
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
