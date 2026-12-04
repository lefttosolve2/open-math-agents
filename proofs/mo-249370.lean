import OMAStatements.S_mo_249370

theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, hup, hinf, hbot, hprime⟩
  have hmF : sInf F ∈ F := hinf F le_rfl
  have hsup : sSup (Set.Iio (sInf F)) = sInf F := by
    apply le_antisymm (sSup_le fun b hb => le_of_lt hb)
    apply le_of_forall_lt
    intro c hc
    obtain ⟨d, hcd, hdm⟩ := exists_between hc
    exact lt_of_lt_of_le hcd (le_sSup hdm)
  obtain ⟨s, hs, hsF⟩ := hprime (Set.Iio (sInf F)) (by rw [hsup]; exact hmF)
  exact absurd hs (not_lt.mpr (sInf_le hsF))
