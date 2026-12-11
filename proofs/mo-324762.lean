import OMAStatements.S_mo_324762

theorem OMA.solution : type_of% @OMA.S_mo_324762.main := fun B I =>
  ⟨(Ideal.quotEquivOfEq (by simp [← RingHom.comap_ker])).trans (RingHom.quotientKerEquivRange _)⟩
