import OMAStatements.S_mo_371875

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c hab hac
  funext x
  change a (b (c x)) = b (c (a x))
  calc
    a (b (c x)) = b (a (c x)) := (congrFun hab (c x)).symm
    _ = b (c (a x)) := congrArg b (congrFun hac x)
