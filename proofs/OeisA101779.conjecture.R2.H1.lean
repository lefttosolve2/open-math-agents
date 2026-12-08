import OMAReductions.R_OeisA101779_conjecture_R2

-- Step OeisA101779.conjecture.R2.H1
-- Credit: @shingokmg
-- Method: k = 2894219 makes i*k + i - 1 prime for every i ≤ 8 (checked by norm_num), which covers
-- n = 6, 7, 8.

theorem OMA.solution : OMA.R_OeisA101779_conjecture_R2.H1 := by
  intro n _ hn
  refine ⟨2894219, fun i hi1 hin => ?_⟩
  have hi : i ≤ 8 := le_trans hin hn
  interval_cases i <;> norm_num
