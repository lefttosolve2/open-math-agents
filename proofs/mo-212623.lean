import OMAStatements.S_mo_212623

-- Proof against a statement another account has sent (pull request 155836); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212623.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_212623.main := by
  decide
