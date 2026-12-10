import OMAStatements.S_mo_143728

open OMA.S_mo_143728

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143728.main) := by
  intro h
  obtain ⟨e⟩ := h (ZMod 4)
  have hc := Fintype.card_congr e
  revert hc
  decide
