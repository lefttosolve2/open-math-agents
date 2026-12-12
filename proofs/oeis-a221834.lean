import OMAStatements.S_oeis_a221834

open OMA.S_oeis_a221834

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have h8 : a 9 = frozenCount 8 := h 8 (by decide)
  exact (by decide : a 9 ≠ frozenCount 8) h8
