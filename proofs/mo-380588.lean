import OMAStatements.S_mo_380588
import Mathlib

/-!
The determinant is multiplicative, and the determinant of the conjugate
transpose is the conjugate of the determinant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380588.main := by
  intro n A
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
