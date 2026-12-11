import OMAStatements.S_mo_345359

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := fun h =>
  absurd (h (ZMod 2) (by rw [ZMod.ringChar_zmod_n]; decide) 2 le_rfl) (by decide)
