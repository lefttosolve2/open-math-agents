import OMAStatements.S_mo_430668

namespace OMA.P_mo_430668

theorem solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  refine ⟨fun a b c d ha h1 h2 => ?_, fun a t => ⟨by ring, by ring, by ring⟩⟩
  constructor
  · field_simp [ha]
    linear_combination h1
  · field_simp [ha]
    linear_combination a * h2 + b * h1

end OMA.P_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main :=
  OMA.P_mo_430668.solution
