import OMAStatements.S_arxiv_2202_05706

open OMA.S_arxiv_2202_05706

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv _ _
  refine ⟨?_, ?_⟩
  · refine ⟨⟨w, ?_⟩, fun _ => rfl⟩
    intro u v
    simp only [compatibility, inversionGraph, Equiv.symm_apply_apply]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by omega, h1⟩
    · exact Or.inr ⟨by omega, h1⟩
    · exact Or.inl ⟨h2, by omega⟩
    · exact Or.inr ⟨h2, by omega⟩
  · intro root parent _ hroot _ _
    refine Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro p
    constructor
    · rintro ⟨hp1, _, hdesc, hadj, hw | ⟨hweq, hlv⟩⟩
      · exact ⟨hp1, hdesc, hw, hadj⟩
      · have hp : p.2 = p.1 := w.injective hweq
        rw [hp] at hlv
        exact absurd hlv (lt_irrefl _)
    · rintro ⟨hp1, hdesc, hw, hadj⟩
      refine ⟨hp1, ?_, hdesc, hadj, Or.inl hw⟩
      intro hp2
      rcases hdesc with ⟨k, _, hk⟩
      rw [hp2, Function.iterate_fixed hroot] at hk
      exact hp1 hk.symm
