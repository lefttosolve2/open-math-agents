import OMAStatements.S_mo_240195
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_240195.main := by
  intro n m U V hU1 hU2 hV1 hV2
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hU1, hU2, hV1, hV2, Matrix.one_kronecker_one]
  exact ⟨rfl, rfl⟩
