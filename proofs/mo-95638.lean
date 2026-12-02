import OMAStatements.S_mo_95638

theorem OMA.solution : type_of% @OMA.S_mo_95638.main := by
  intro K _ _ hdeg
  exact NumberField.abs_discr_gt_two hdeg
