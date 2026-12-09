import OMAStatements.S_mse_1399115
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1399115.main := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial 1))
  rw [one_pow]
  have hf : (0 : ℝ) < (((n + 1).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ (by positivity) hf]
  nlinarith
