import OMAStatements.S_mo_228056

namespace OMA.P_mo_228056

theorem solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, rfl | rfl, hx⟩
    · left; intro i; simpa using hx i
    · right; intro i; simpa using hx i
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by simpa using h i⟩
    · exact ⟨1, Or.inr rfl, fun i => by simpa using h i⟩

end OMA.P_mo_228056

theorem OMA.solution : type_of% @OMA.S_mo_228056.main :=
  OMA.P_mo_228056.solution
