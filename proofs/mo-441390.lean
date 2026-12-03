import OMAStatements.S_mo_441390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h hA hB
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  refine ⟨by ring, by nlinarith, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

