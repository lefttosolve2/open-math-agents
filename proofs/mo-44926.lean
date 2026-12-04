import OMAStatements.S_mo_44926
import Mathlib

-- Problem: mo-44926, |det A|^2 = n^n for a complex Hadamard matrix of order n
-- Upstream: formal-conjectures statements/mo-44926.lean:0 (declaration OMA.S_mo_44926.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: take determinants in A * A^H = n • 1.

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  have h := congrArg Matrix.det hA.mul_conjTranspose
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at h
  exact h
