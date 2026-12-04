import OMAStatements.S_mo_466606

theorem OMA.solution : type_of% @OMA.S_mo_466606.main := by
  apply Set.ext
  intro x
  constructor
  · intro _
    exact ⟨Order.succ (ZFSet.rank x), ZFSet.mem_vonNeumann_succ x⟩
  · intro _
    exact ⟨{x}, ZFSet.mem_singleton.mpr rfl⟩
