import OMAStatements.S_mo_250330

open OMA.S_mo_250330

namespace OMA.P_mo_250330
end OMA.P_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [Q₁]
  · simp [Q₂]; ring
  · simp [Q₃]; ring
  · intro s t h
    have := congrFun h 1
    simpa using this
  · intro a b c h
    have h1 := h ![0,1,0,0]
    have h2 := h ![1,0,0,1]
    have h3 := h ![0,0,1,0]
    simp [Q₁, Q₂, Q₃] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
