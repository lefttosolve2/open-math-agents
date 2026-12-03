import OMAStatements.S_mo_180963

namespace OMA.P_mo_180963

theorem solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  constructor
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have : (2 * k) ^ 2 + 1 = 4 * k ^ 2 + 1 := by ring
    omega
  · intro h
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
    omega

end OMA.P_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main :=
  OMA.P_mo_180963.solution
