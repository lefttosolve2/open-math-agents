import OMAStatements.S_mse_1102207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1102207.main := by
  intro ε hε
  refine ⟨1 / 2, by norm_num, fun m n h => ?_⟩
  have h2 : ((|(m : ℤ) - n| : ℤ) : ℝ) < 1 := by
    push_cast
    linarith
  have h3 : |(m : ℤ) - n| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h3
  have hmn : m = n := by omega
  rw [hmn, sub_self, abs_zero]
  exact hε
