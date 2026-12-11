import OMAStatements.S_mo_324961

open OMA.S_mo_324961 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324961.main) := fun h => by
  obtain ⟨s, rfl, hs⟩ := h 0 1 1 fun a => by simp [comp, scale, scalar, mul_comm]
  simpa [comp, scale, scalar] using hs (0, 1)
