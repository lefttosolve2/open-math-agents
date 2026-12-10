import OMAStatements.S_mo_315215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W h1 h2
  have e1 : (V*A*W)*(V*B*W) = V*(A*B)*W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W V, h2, Matrix.one_mul]
  have e2 : (V*B*W)*(V*A*W) = V*(B*A)*W := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W V, h2, Matrix.one_mul]
  rw [e1, e2]
  constructor
  · intro h
    have := congrArg (fun M => W * M * V) h
    simp only [Matrix.mul_assoc] at this
    simp only [← Matrix.mul_assoc W V, h2, Matrix.one_mul, Matrix.mul_assoc] at this
    simpa using this
  · intro h; rw [h]
