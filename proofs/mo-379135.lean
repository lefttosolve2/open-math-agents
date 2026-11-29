import OMAStatements.S_mo_379135

open OMA.S_mo_379135 in
theorem OMA.solution : type_of% @OMA.S_mo_379135.main := by
  intro N h1 h2
  interval_cases N <;> norm_num [List.mem_cons]
