import OMAStatements.S_arxiv_2211_09026

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have htrace := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_mul_comm B A] at htrace
  have hsum : a * A.trace + b * B.trace = (n : ℂ) := by
    simpa using htrace
  refine ⟨hsum, ?_⟩
  by_contra! hab
  simp only [hab.1, hab.2, zero_mul, add_zero] at hsum
  exact (Nat.cast_ne_zero.mpr hn.ne') hsum.symm
