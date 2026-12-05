import OMAStatements.S_mo_207929

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_207929.main := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num [abs_of_neg]⟩
