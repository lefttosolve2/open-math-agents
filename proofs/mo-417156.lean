import OMAStatements.S_mo_417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  dsimp only
  have h0 : (x t)^2+(y t)^2 ≠ 0 := ne_of_gt hpos
  have hr : Real.sqrt ((x t)^2+(y t)^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hs : HasDerivAt (fun s => Real.sqrt ((x s)^2+(y s)^2))
      ((2*x t*dx+2*y t*dy)/(2*Real.sqrt ((x t)^2+(y t)^2))) t := by
    have hh := ((hx.pow 2).add (hy.pow 2)).sqrt h0
    have heq : 2*x t*dx+2*y t*dy = 2*(x t)^1*dx + 2*(y t)^1*dy := by ring
    simpa [Pi.add_def, Pi.pow_def, heq, mul_comm, mul_left_comm, mul_assoc] using hh
  constructor
  · simpa [Pi.div_def] using hx.fun_div hs hr
  constructor
  · simpa [Pi.div_def] using hy.fun_div hs hr
  · have hsquare := Real.sq_sqrt (le_of_lt hpos)
    field_simp
    nlinarith