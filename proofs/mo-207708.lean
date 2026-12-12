import OMAStatements.S_mo_207708

/-! Whole problem `mo-207708`: for `B = {0, 1} ⊆ ZMod 3` the two translated copies exchange
exactly one element each, and their symmetric difference is `B` again.  A finite check. -/

theorem OMA.solution : type_of% @OMA.S_mo_207708.main := by
  decide