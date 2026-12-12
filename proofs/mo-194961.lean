import OMAStatements.S_mo_194961

/-! Whole problem `mo-194961`: `Fintype.card {x : Fin 2 → ZMod 2 // x 0 = 0} = 2`.
Such an `x` is determined by `x 1`, which ranges over the two elements of `ZMod 2`. -/

theorem OMA.solution : type_of% @OMA.S_mo_194961.main := by
  decide