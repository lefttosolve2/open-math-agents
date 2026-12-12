import OMAStatements.S_mse_572454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_572454.main := by
  intro n A l v k h
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mulVec, one_smul]
  | succ k ih =>
    rw [pow_succ A k, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ' l k]
