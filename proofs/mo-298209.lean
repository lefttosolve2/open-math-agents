import OMAStatements.S_mo_298209

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab
  dsimp only
  constructor
  · ring
  · have hs : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
    have hh : 0 < w*(1-w)*(a-b)^2/2 := by positivity
    convert hh using 1 <;> ring