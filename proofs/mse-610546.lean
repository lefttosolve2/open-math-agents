import OMAStatements.S_mse_610546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_610546.main := by
  intro x
  have h7 := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  constructor
  · intro h
    have h' : (x ^ 2 - 7) * (x ^ 2 + 3) = 0 := by linear_combination h
    have hp : x ^ 2 + 3 ≠ 0 := (by positivity : (0 : ℝ) < x ^ 2 + 3).ne'
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h7]; linarith)
    · exact absurd h1 hp
  · intro h
    have hx2 : x ^ 2 = 7 := by
      rcases h with h | h <;> rw [h] <;> nlinarith [h7]
    have e : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [e, hx2]
    norm_num
