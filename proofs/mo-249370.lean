import OMAStatements.S_mo_249370

open Set

theorem d8_no_filter : ¬ ∃ F : Set unitInterval,
    (∀ S ⊆ F, sInf S ∈ F) ∧
    (∀ S : Set unitInterval, sSup S ∈ F → ∃ s ∈ S, s ∈ F) := by
  rintro ⟨F, hmeet, hprime⟩
  let m := sInf F
  have hm : m ∈ F := hmeet F Subset.rfl
  have hs : sSup (Iio m) = m := by
    apply le_antisymm
    · exact sSup_le (fun _ hx => le_of_lt hx)
    · apply le_of_not_gt
      intro h
      obtain ⟨z, hz₁, hz₂⟩ := exists_between h
      have hzle : z ≤ sSup (Iio m) := le_sSup (s := Iio m) hz₂
      exact (not_lt_of_ge hzle) hz₁
  obtain ⟨z, hz, hzF⟩ := hprime (Iio m) (hs.symm ▸ hm)
  exact not_lt_of_ge (sInf_le hzF) hz

theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, h⟩
  exact d8_no_filter ⟨F, h.2.1, h.2.2.2⟩
