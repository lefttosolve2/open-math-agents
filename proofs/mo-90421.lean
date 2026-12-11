import OMAStatements.S_mo_90421

theorem OMA.solution : type_of% @OMA.S_mo_90421.main := fun premises conclusion h hp =>
  CategoryTheory.NatTrans.ext <| funext fun x => h x fun e he => by
    have := hp e he
    unfold OMA.S_mo_90421.Equation.holds at this
    unfold OMA.S_mo_90421.Equation.atObj
    rw [this]
