import OMAStatements.S_oeis_a347708

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347708.main) := by
  intro h
  have bad := h 3 (by decide)
  revert bad
  decide +kernel
