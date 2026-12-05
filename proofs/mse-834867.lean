import OMAStatements.S_mse_834867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_834867.main := by
  intro x
  constructor
  · intro h
    have h' : (x - 1) * (x - 2) * (x ^ 2 - x + 1) = 0 := by linear_combination h
    have hp : x ^ 2 - x + 1 ≠ 0 := (by nlinarith [sq_nonneg (x - 1 / 2)] : (0 : ℝ) < x ^ 2 - x + 1).ne'
    rcases mul_eq_zero.mp h' with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · left
        linarith
      · right
        linarith
    · exact absurd h1 hp
  · rintro (rfl | rfl) <;> norm_num
