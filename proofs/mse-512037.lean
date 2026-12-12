import OMAStatements.S_mse_512037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_512037.main := by
  intro n A m h
  have hv : Matrix.mulVec A (fun _ => (1 : ℤ)) = m • (fun _ => (1 : ℤ)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, h i]
  have key := congrArg (fun M => Matrix.mulVec M (fun _ => (1 : ℤ)) 0) (Matrix.adjugate_mul A)
  simp only [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_one] at key
  exact ⟨_, key.symm⟩
