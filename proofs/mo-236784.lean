import OMAStatements.S_mo_236784

open OMA.S_mo_236784

theorem OMA.solution : type_of% @OMA.S_mo_236784.main := by
  intro A _ d i θ h nabla L x
  simp only [nabla, L, map_add, h, neg_mul]
  abel
