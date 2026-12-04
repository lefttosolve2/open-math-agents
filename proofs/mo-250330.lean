import OMAStatements.S_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨fun t => ?_, fun s t h => ?_, fun a b c h => ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [OMA.S_mo_250330.Q₁, OMA.S_mo_250330.Q₂, OMA.S_mo_250330.Q₃] <;> (try ring)
  · have := congrFun h 1; simpa using this
  · have h1 := h ![0, 1, 0, 0]
    have h2 := h ![1, 0, 0, 1]
    have h3 := h ![0, 0, 1, 0]
    simp [OMA.S_mo_250330.Q₁, OMA.S_mo_250330.Q₂, OMA.S_mo_250330.Q₃] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
