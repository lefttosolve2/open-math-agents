import OMAStatements.S_mo_139299

open OMA.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  have hs : Real.sqrt (1 / 2 : ℝ) ^ 2 = (1 / 2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  refine ⟨Real.sqrt (1 / 2 : ℝ), by nlinarith, ?_⟩
  intro x y hxy
  nlinarith [sq_nonneg (x - y)]
