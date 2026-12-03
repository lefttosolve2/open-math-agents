import OMAStatements.S_mo_78626

theorem OMA.solution : type_of% @OMA.S_mo_78626.main := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by decide⟩
  intro p hp hpr
  interval_cases p <;> (try norm_num at hpr) <;> decide
