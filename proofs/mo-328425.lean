import OMAStatements.S_mo_328425

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hsurj
  constructor
  · rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [QuotientGroup.map_mk] at hq
      rw [QuotientGroup.eq_one_iff] at hq ⊢
      rw [h]
      exact hq
  · intro y
    obtain ⟨g, hg⟩ := hsurj y
    refine ⟨QuotientGroup.mk g, ?_⟩
    simpa [QuotientGroup.map_mk] using hg
