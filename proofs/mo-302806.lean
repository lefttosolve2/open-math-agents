import OMAStatements.S_mo_302806

theorem OMA.solution : type_of% @OMA.S_mo_302806.main := fun t s x y => by
  refine ⟨by linear_combination (x^2-y^2)*Real.cosh_sq_sub_sinh_sq t, ?_, ?_⟩ <;> rw [Real.cosh_add, Real.sinh_add] <;> ring
