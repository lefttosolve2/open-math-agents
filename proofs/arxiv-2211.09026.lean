import OMAStatements.S_arxiv_2211_09026

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have htr : a * A.trace + b * B.trace = (n : ℂ) := by
    have h1 := congrArg Matrix.trace h
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_one, Fintype.card_fin] at h1
    rw [Matrix.trace_mul_comm A B] at h1
    linear_combination h1
  refine ⟨htr, ?_⟩
  by_contra h0
  push Not at h0
  rcases h0 with ⟨rfl, rfl⟩
  simp only [zero_mul, add_zero] at htr
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  exact hne htr.symm
