import OMAStatements.S_mo_202096

-- Proof against a statement another account has sent (pull request 157575); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202096.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, fun i => by simp [OMA.S_mo_202096.matrix]⟩
    rw [Matrix.det_fin_three]
    revert s
    decide +kernel
  · unfold OMA.S_mo_202096.matrix
    decide +kernel
  · unfold OMA.S_mo_202096.matrix
    decide +kernel
  · decide +kernel
