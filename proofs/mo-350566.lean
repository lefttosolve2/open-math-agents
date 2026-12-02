import OMAStatements.S_mo_350566

-- Proof against a statement another account has sent (pull request 158448); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350566.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_350566.main := by
  intro k p q
  simp only [p, q]
  ring
