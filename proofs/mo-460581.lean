import OMAStatements.S_mo_460581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
    · linear_combination a ^ 2 * (a ^ 2 + b ^ 2 + 1) * h
    · linear_combination a * b * (a ^ 2 + b ^ 2 + 1) * h
    · linear_combination a * b * (a ^ 2 + b ^ 2 + 1) * h
    · linear_combination b ^ 2 * (a ^ 2 + b ^ 2 + 1) * h
  · intro v
    simp [Fin.sum_univ_two]
    nlinarith [sq_nonneg (a * v 0 + b * v 1)]

