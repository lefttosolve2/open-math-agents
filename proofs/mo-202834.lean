import OMAStatements.S_mo_202834

open OMA.S_mo_202834

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  have h1 : w - z = -(z - w) := by ring
  rw [h1, map_neg]
  ring
