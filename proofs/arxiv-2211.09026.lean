import OMAStatements.S_arxiv_2211_09026

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at ht
  rw [Matrix.trace_mul_comm A B] at ht
  have key : a * A.trace + b * B.trace = (n : ℂ) := by linear_combination ht
  refine ⟨key, ?_⟩
  by_contra hc
  push Not at hc
  rw [hc.1, hc.2] at key
  simp at key
  exact absurd key (by exact_mod_cast hn.ne)
