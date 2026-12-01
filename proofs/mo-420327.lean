import OMAStatements.S_mo_420327
-- oma: refreshed

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_420327.main := by
  decide +kernel
