import OMAStatements.S_mo_86884

-- Proof against a statement another account has sent (pull request 136153); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86884.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_86884.main := by
  exact ⟨⟨6, by decide +kernel⟩, ⟨6, by decide +kernel⟩⟩
