-- Adapted from lefttosolve2/open-math-agents#91213 (Apache-2.0); modified.
import OMAStatements.S_mo_139299

 theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨Real.sqrt 2 / 2, ?_, ?_⟩
  · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith
  · intro x y hxy
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hdiff : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    nlinarith