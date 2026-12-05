import OMAStatements.S_mo_445748

-- Proof against a statement another account has sent (pull request 158421); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445748.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdiv]; exact hne
  · rw [show y + y + y + y = (y + y) + (y + y) by abel, ← hdiv, ht]
  · intro hy; apply hne; rw [hdiv, hy, add_zero]
