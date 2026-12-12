import OMAStatements.S_oeis_a333874

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333874.main) := by
  intro h
  have bad := h 232158949 (by decide) (by decide +kernel)
  revert bad
  decide +kernel
