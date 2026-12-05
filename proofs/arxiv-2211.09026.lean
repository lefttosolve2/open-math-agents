import OMAStatements.S_arxiv_2211_09026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, Fintype.card_fin] at ht
  rw [Matrix.trace_mul_comm B A] at ht
  have h1 : a * A.trace + b * B.trace = (n : ℂ) := by linear_combination ht
  refine ⟨h1, ?_⟩
  by_contra hc
  push Not at hc
  have h0 : (n : ℂ) = 0 := by rw [← h1, hc.1, hc.2]; ring
  exact hn.ne' (by exact_mod_cast h0)
