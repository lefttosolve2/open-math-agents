import OMAStatements.S_mo_330312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hp hu j
  have h := congrArg (fun a : Matrix (Fin n) (Fin n) R => a j j) hu
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, fun i k => (hp i k).1,
    fun i k => (hp i k).2, Matrix.one_apply_eq] using h
