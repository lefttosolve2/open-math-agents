import OMAStatements.S_mo_132093

namespace OMA.P_mo_132093

theorem solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun x0 x1 y0 y1 => by ring, fun a b c d h => ?_⟩
  have h1 := h 1 0 1 0
  have h2 := h 1 0 0 1
  have h3 := h 0 1 1 0
  have h4 := h 0 1 0 1
  simp at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.P_mo_132093

theorem OMA.solution : type_of% @OMA.S_mo_132093.main :=
  OMA.P_mo_132093.solution
