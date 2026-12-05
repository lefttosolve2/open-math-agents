import OMAStatements.S_mo_219194

-- Proof against a statement another account has sent (pull request 158088); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219194.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_219194.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
