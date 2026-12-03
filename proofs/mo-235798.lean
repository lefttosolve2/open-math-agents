import OMAStatements.S_mo_235798

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  refine ⟨?_, by norm_num⟩
  rw [one_mul, two_mul, Cardinal.add_eq_self hκ]
