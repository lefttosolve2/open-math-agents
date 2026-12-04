import OMAStatements.S_mo_54295
import Mathlib

-- Problem: mo-54295, vec of X Y X^T + X^T Y X as a Kronecker product acting on vec Y
-- Upstream: formal-conjectures statements/mo-54295.lean:0 (declaration OMA.S_mo_54295.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Proof: (A ⊗ B) vec Y = vec (B Y A^T) (Mathlib: Matrix.kronecker_mulVec_vec), applied twice.

open Matrix Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_54295.main := by
  intro n X Y
  rw [Matrix.add_mulVec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_transpose, Matrix.vec_add]
