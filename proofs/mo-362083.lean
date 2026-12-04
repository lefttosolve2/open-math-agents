import OMAStatements.S_mo_362083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h1 : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h2 : Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 := by
    rw [h1]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h2, ← Real.exp_add]
  have h3 : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [h3, Real.exp_zero]
  have h4 : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)
    rwa [Real.exp_zero] at this
  exact (ne_of_lt h4).symm
