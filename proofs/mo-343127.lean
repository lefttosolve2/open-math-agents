import OMAStatements.S_mo_343127

-- Proof against a statement another account has sent (pull request 157431); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343127.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  intro T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
