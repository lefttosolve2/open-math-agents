import OMAStatements.S_arxiv_2211_09026

namespace OMA.P_arxiv_2211_09026

theorem solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have htr := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin] at htr
  have hcomm : (A * B).trace = (B * A).trace := Matrix.trace_mul_comm A B
  have heq : a * A.trace + b * B.trace = (n : ℂ) := by
    rw [hcomm] at htr
    linear_combination htr
  refine ⟨heq, ?_⟩
  by_contra h0
  push_neg at h0
  rcases h0 with ⟨rfl, rfl⟩
  simp only [zero_mul, add_zero] at heq
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact hn_ne heq.symm

end OMA.P_arxiv_2211_09026

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main :=
  OMA.P_arxiv_2211_09026.solution
