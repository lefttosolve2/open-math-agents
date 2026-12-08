import OMAStatements.S_mo_432995

theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨fun x y hxy hne => ?_, by norm_num⟩
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx0, hy0] <;> omega
