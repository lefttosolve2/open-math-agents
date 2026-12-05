import OMAStatements.S_mo_239959

-- Proof against a statement another account has sent (pull request 157188); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239959.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_239959.main := by
  refine ⟨by decide, by decide, by norm_num⟩
