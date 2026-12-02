import OMAStatements.S_mo_301738

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hcont ha hb
  exact intermediate_value_Icc hab hcont ⟨ha, hb⟩
