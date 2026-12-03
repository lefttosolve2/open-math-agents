import OMAStatements.S_mo_302806

theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  have h := Real.cosh_sq_sub_sinh_sq t
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (x ^ 2 - y ^ 2) * h
  · rw [Real.cosh_add, Real.sinh_add]
    ring
  · rw [Real.cosh_add, Real.sinh_add]
    ring
