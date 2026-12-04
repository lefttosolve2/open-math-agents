import OMAStatements.S_arxiv_2211_09026

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg Matrix.trace h
  simp only [trace_add, trace_sub, trace_smul, smul_eq_mul, trace_mul_comm A B, trace_one, Fintype.card_fin] at ht
  have he : a * A.trace + b * B.trace = (n : ℂ) := by linear_combination ht
  refine ⟨he,?_⟩
  by_contra hc
  push Not at hc
  simp [hc.1, hc.2] at he
  exact (Nat.cast_ne_zero.mpr hn.ne') he.symm
