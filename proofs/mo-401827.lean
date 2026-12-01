import OMAStatements.S_mo_401827

open OMA.S_mo_401827 in
theorem OMA.solution : type_of% @OMA.S_mo_401827.main := by
  refine ⟨fun X _ S w => Iff.rfl, fun p => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨_, h⟩ hnp
      have hub : ∀ a ∈ conditionalSet p, a ≤ false := by
        intro a ha
        rcases ha with rfl | hp
        · exact le_rfl
        · exact absurd hp hnp
      exact absurd (h false hub) (by decide)
    · intro hnn
      refine ⟨fun a _ => le_top, fun b hb => ?_⟩
      cases b
      · exfalso
        apply hnn
        intro hp
        exact absurd (hb true (Or.inr hp)) (by decide)
      · exact le_rfl
  · constructor
    · rintro ⟨_, h⟩
      obtain ⟨a, ha, hna⟩ := h false (by decide)
      rcases ha with rfl | hp
      · exact absurd le_rfl hna
      · exact hp
    · intro hp
      refine ⟨fun a _ => le_top, fun b hb => ⟨true, Or.inr hp, hb⟩⟩
