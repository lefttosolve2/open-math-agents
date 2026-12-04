import OMAStatements.S_mo_300704

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun z w h => ?_⟩
  · simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨_, h2⟩
      exact h2.symm
    · rintro rfl
      simp
  · simp only [Prod.mk.injEq] at h
    exact h.1
