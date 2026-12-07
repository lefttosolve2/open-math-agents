import OMAStatements.S_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi hlo hhi
  refine ⟨fun h => ⟨by linarith, by linarith, by linarith⟩, fun h => ?_⟩
  have hlt : x < 1 + ((lo + hi) / 2 - 1) := not_le.mp h
  exact ⟨by linarith, by linarith, by linarith⟩
