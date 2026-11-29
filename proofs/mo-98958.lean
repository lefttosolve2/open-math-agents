import OMAStatements.S_mo_98958

namespace OMA.S_mo_98958.Aux
end OMA.S_mo_98958.Aux

theorem OMA.solution : type_of% @OMA.S_mo_98958.main := by
  intro n _ H hH
  classical
  obtain ⟨x, hxH, hx0⟩ := (AddSubgroup.bot_or_exists_ne_zero H).resolve_left hH
  apply Matrix.det_zero_of_row_eq (i := 0) (j := x)
  · exact fun h => hx0 (by simpa using h.symm)
  · ext h
    simp only [Matrix.of_apply, sub_zero]
    have : (h - x ∈ H) ↔ (h ∈ H) := by
      constructor
      · intro hh; simpa using H.add_mem hh hxH
      · intro hh; exact H.sub_mem hh hxH
    simp [this]
