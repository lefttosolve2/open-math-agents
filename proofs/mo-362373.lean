import OMAStatements.S_mo_362373
import Mathlib

open OMA.S_mo_362373

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  refine ⟨by rw [Matrix.mul_kronecker_mul], a * b, mul_ne_zero ha hb, ?_⟩
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
