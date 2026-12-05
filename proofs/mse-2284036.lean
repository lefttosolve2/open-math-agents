import OMAStatements.S_mse_2284036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2284036.main := by
  intro x
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · intro h
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      have e : (x - (3 + Real.sqrt 2)) * (x - (3 - Real.sqrt 2)) = 0 := by linear_combination h - hs
      rcases mul_eq_zero.1 e with e1 | e1
      · right; left; linarith
      · right; right; linarith
    · rw [abs_of_neg hx] at h
      have e : (x + 7) * (x - 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.1 e with e1 | e1
      · left; linarith
      · exfalso; linarith
  · rintro (e | e | e) <;> subst e
    · norm_num
    · rw [abs_of_nonneg (by positivity)]
      linear_combination hs
    · have hle : Real.sqrt 2 ≤ 3 := by nlinarith
      rw [abs_of_nonneg (by linarith)]
      linear_combination hs
