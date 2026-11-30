import OMAStatements.S_mo_90421

open CategoryTheory OMA.S_mo_90421

theorem OMA.solution : type_of% @OMA.S_mo_90421.main := by
  intro C _ premises conclusion pointwise global
  change conclusion.left = conclusion.right
  apply NatTrans.ext
  funext x
  apply pointwise
  intro e he
  exact congrArg (fun f : e.X ⟶ e.Y => f.app x) (global e he)
