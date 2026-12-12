import OMAStatements.S_mo_69588
theorem OMA.solution : type_of% @OMA.S_mo_69588.main := fun J x hJ => ⟨fun h => by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · nlinarith [Real.arctan_lt_zero.2 hx]
  · exact hx
  · nlinarith [Real.arctan_pos.2 hx], by rintro rfl; simp⟩
