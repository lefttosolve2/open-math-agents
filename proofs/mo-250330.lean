import OMAStatements.S_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  unfold OMA.S_mo_250330.Q₁ OMA.S_mo_250330.Q₂ OMA.S_mo_250330.Q₃
  refine ⟨?_, ?_, ?_⟩
  · intro t; simp <;> try ring <;> simp
  · intro x y h
    have hh := congrFun h 1
    simpa using hh
  · intro a b c h
    have h₁ := h ![1,0,1,0]
    have h₂ := h ![1,0,0,1]
    have h₃ := h ![0,0,1,0]
    simp at h₁ h₂ h₃
    constructor
    · linear_combination h₁ + h₃
    · constructor
      · exact h₂
      · exact h₃