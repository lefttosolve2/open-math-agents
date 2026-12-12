import OMAStatements.S_mo_462876
import Mathlib

open OMA.S_mo_462876 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [A], ?_⟩
  rw [Matrix.charpoly_fin_two]
  simp [A, Matrix.trace_fin_two, Matrix.det_fin_two]
  rw [mul_sub, ← pow_two, show (C 2 : ℚ[X]) = 1 + 1 by rw [← C_1, ← C_add]; norm_num]
  ring
