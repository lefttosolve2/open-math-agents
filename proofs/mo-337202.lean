import OMAStatements.S_mo_337202

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d ha hb hc
  have he : (a*d-b*c)^2 = -1 := by
    linear_combination -(d^2-b^2)*ha - hb + (c*d-a*b)*hc
  nlinarith [sq_nonneg (a*d-b*c)]
