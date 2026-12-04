import OMAStatements.S_mo_150568

-- Proof against a statement another account has sent (pull request 135082); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150568.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_150568.main := by
  intro s hs
  exact riemannZeta_ne_zero_of_one_le_re hs
