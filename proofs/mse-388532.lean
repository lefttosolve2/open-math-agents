import OMAStatements.S_mse_388532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_388532.main := by
  intro n
  rw [show (3 : ℕ) = 1 + 2 by norm_num, add_pow]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [mul_comm]
