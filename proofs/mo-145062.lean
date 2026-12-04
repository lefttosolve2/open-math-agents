import OMAStatements.S_mo_145062

-- Proof against a statement another account has sent (pull request 136531); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145062.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_145062.main := by
  intro n v
  exact Matrix.det_vandermonde v
