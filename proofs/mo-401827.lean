import OMAStatements.S_mo_401827

open OMA.S_mo_401827

theorem OMA.solution : type_of% @OMA.S_mo_401827.main := by
  have hub (b : Bool) : b ≤ true := by cases b <;> decide
  have hnot : ¬ (true ≤ false) := by decide
  refine ⟨fun _ _ _ _ => Iff.rfl, fun p => ⟨?_, ?_⟩⟩
  · constructor
    · intro hw hp
      apply hnot (hw.2 false ?_)
      intro b hb
      rcases hb with h | h
      · exact h ▸ le_rfl
      · exact (hp h).elim
    · intro hnn
      refine ⟨fun b _ => hub b, ?_⟩
      intro b hb
      cases b
      · exact (hnn (fun hp => hnot (hb true (Or.inr hp)))).elim
      · exact le_rfl
  · constructor
    · intro hw
      obtain ⟨b, hb, hnb⟩ := hw.2 false hnot
      rcases hb with h | h
      · exact (hnb (h ▸ le_rfl)).elim
      · exact h
    · intro hp
      exact ⟨fun b _ => hub b, fun b hb => ⟨true, Or.inr hp, hb⟩⟩
