import OMAStatements.S_mo_420110

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, ?_, ?_⟩
  · intro i j
    exact hF i j
  · intro x
    classical
    simpa using Matrix.matrix_eq_sum_single (F x)