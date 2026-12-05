import OMAStatements.S_mo_362083
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨h1, by rw [h1]; norm_num, ?_⟩
  rw [h1, show -(2 : ℝ) * (1 / 2 - 1) = 1 by norm_num, ← Real.exp_add, show (-1 : ℝ) + 1 = 0 by norm_num]
  intro h
  have h2 := Real.exp_lt_exp.mpr (show (-2 : ℝ) < 0 by norm_num)
  rw [← h] at h2
  exact lt_irrefl _ h2
