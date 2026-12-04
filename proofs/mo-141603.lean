import OMAStatements.S_mo_141603

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨?_, ?_, ?_, zero_ne_one⟩
  · unfold OMA.S_mo_141603.F
    exact ((differentiable_const (1 : ℂ)).sub differentiable_id).add
      (Complex.differentiable_sin.comp (differentiable_id.const_mul _))
  all_goals simp [OMA.S_mo_141603.F]
