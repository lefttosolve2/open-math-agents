import OMAStatements.S_mo_236606

 theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro n A d v lam δ hv hA hD
  refine ⟨hv, ?_⟩
  rw [Matrix.add_mulVec, hA]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  by_cases hi : v i = 0
  · simp [hi]
  · rw [hD i hi]
    ring