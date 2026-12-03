import OMAStatements.S_mo_329929

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M+1)*x, by simp, ?_, ?_⟩
  · intro x y
    exact ⟨by simpa using (hasDerivAt_id x).const_mul (M+1), hasDerivAt_const _ _, by simp⟩
  · simp [abs_of_nonneg (by linarith : 0 ≤ M+1)]
