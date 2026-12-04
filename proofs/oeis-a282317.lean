import OMAStatements.S_oeis_a282317

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a282317.main := by
  decide +kernel
