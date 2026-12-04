import OMAStatements.S_mo_324762

theorem OMA.solution : type_of% @OMA.S_mo_324762.main := by
  intro A _ B I
  have hker : RingHom.ker ((Ideal.Quotient.mk I).comp B.subtype) = I.comap B.subtype := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivRange _)⟩
