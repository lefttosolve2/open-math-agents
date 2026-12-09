import OMAStatements.S_mo_409077

open OMA.S_mo_409077

theorem OMA.solution : type_of% @OMA.S_mo_409077.main := by
  intro X hX
  rintro ⟨del, copy, hnat, hcounit⟩
  obtain ⟨x⟩ := hX
  have h0 : del X = fun _ _ => False := by
    have := hnat X X (fun _ _ => False)
    rw [← this]
    funext a c
    simp [comp]
  have := (hcounit x x).2 rfl
  obtain ⟨p, _, hp, _⟩ := this
  rw [h0] at hp
  exact hp
