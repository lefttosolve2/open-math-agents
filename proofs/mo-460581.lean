import OMAStatements.S_mo_460581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h P
  have hPP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one] <;>
      first
        | linear_combination (a ^ 2) * h
        | linear_combination (a * b) * h
        | linear_combination (b ^ 2) * h
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.transpose_apply]
  · rw [hPP, hPP, sub_self]
  · intro v
    simp only [Fin.sum_univ_two]
    simp only [P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (a * v 0 + b * v 1)]
