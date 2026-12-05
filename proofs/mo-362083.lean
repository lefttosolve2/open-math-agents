import OMAStatements.S_mo_362083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have hlog : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num [one_div]
  have hsecond : Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 := by
    rw [hlog]
    congr 1
    norm_num
  refine ⟨hlog, hsecond, ?_⟩
  rw [hlog]
  have he : -(2 : ℝ) * ((1 : ℝ) / 2 - 1) = 1 := by norm_num
  rw [he]
  rw [← Real.exp_add]
  have hlt : Real.exp (-2 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  simp only [Real.exp_zero] at hlt
  exact ne_of_gt (Real.exp_lt_exp.mpr (by norm_num))
