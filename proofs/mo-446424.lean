import OMAStatements.S_mo_446424

-- Proof against a statement another account has sent (pull request 145909); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446424.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_446424.main := by
  decide
