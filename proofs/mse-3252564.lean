import OMAStatements.S_mse_3252564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3252564.main := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hA : (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = !![0, 1; 1, 1] + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    pow_add (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) m 2, hA, mul_add, mul_one, Matrix.trace_add,
    ← pow_succ]
