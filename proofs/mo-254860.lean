import OMAStatements.S_mo_254860

theorem OMA.solution : type_of% @OMA.S_mo_254860.main := fun G K _ _ A χ hχ b hb hact =>
  ⟨LinearMap.mulLeft K b, ⟨fun x y h => by simpa [hb] using h, fun y => ⟨b⁻¹ * y, by simp [hb]⟩⟩, fun g x => by
    simp [A.act_mulK, hact]; ring⟩
