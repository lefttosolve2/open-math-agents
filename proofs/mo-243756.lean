import OMAStatements.S_mo_243756
import Mathlib

open OMA.S_mo_243756

theorem OMA.solution : type_of% @OMA.S_mo_243756.main := by
  refine ⟨?_, ?_, fun x y hxy => ⟨?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  · simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rcases hxy with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg y]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg x]
  · simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rcases hxy with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x - y), sq_nonneg y]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (x - y), sq_nonneg x]
  · simp only [A, B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.add_apply]
    norm_num
