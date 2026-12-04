import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hf ha
  constructor
  · intro h t ht
    by_contra hle
    push Not at hle
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub) ⟨hle, ha.le⟩
    exact h c (hsub hc) hfc
  · intro h t ht
    exact (h t ht).ne'
