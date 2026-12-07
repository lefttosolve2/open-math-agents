import OMAStatements.S_mo_443166

open OMA.S_mo_443166

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443166.main) := fun ⟨F, g, h, sep⟩ => by
  have := sep (proj 0) (proj 1) fun f => by
    have := h f 1; have := h f (-1); have := h f 0; simp [proj, averaged] at *; linarith
  simp [proj] at this
