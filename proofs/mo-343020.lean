import OMAStatements.S_mo_343020

theorem OMA.solution : type_of% @OMA.S_mo_343020.main := fun a b ha => ⟨fun x => √a * x + b / (1 + √a), by fun_prop, fun x => by
  have : 1 + √a ≠ 0 := by positivity
  field_simp
  linear_combination x * (1 + √a) * Real.sq_sqrt ha⟩
