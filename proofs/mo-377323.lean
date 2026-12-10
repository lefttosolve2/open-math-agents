import OMAStatements.S_mo_377323

open OMA.S_mo_377323

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377323.main) := by
  intro h
  have h' := h 8 3 (by decide) (by decide)
  exact (by decide : ¬ (c 8 (3 - 1) + c 8 (3 + 1) ≤ 2 * c 8 3)) h'
