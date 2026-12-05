import OMAStatements.S_mo_215919

-- Proof against a statement another account has sent (pull request 155755); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215919.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_215919.main := by
  exact ⟨by norm_num, by decide⟩
