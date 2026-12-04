import OMAStatements.S_mo_103888

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  norm_num [Real.dist_eq, abs_of_neg, abs_of_pos]
