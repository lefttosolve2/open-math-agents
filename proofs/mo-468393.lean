import OMAStatements.S_mo_468393

open OMA.S_mo_468393

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468393.main) := by
  intro h
  have h' := h 0 3
  norm_num at h'
