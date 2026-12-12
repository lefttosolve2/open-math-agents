import OMAStatements.S_mse_2889558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2889558.main := by
  intro x
  constructor
  · intro h
    have h' : (x - 3) * (x ^ 2 - 3 * x + 4) = 0 := by linear_combination h
    have hp : x ^ 2 - 3 * x + 4 ≠ 0 := (by nlinarith [sq_nonneg (x - 3 / 2)] : (0 : ℝ) < x ^ 2 - 3 * x + 4).ne'
    rcases mul_eq_zero.mp h' with h1 | h1
    · linarith
    · exact absurd h1 hp
  · rintro rfl
    norm_num
