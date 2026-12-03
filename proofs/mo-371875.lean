import OMAStatements.S_mo_371875

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c h1 h2
  funext x
  have e1 := congrFun h1 (c x)
  have e2 := congrFun h2 x
  simp only [Function.comp] at e1 e2 ⊢
  rw [← e1, e2]
