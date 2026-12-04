import OMAStatements.S_arxiv_2211_09026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul] at ht
  rw [Matrix.trace_mul_comm A B, sub_add_cancel] at ht
  refine ⟨ht, ?_⟩
  by_contra hab
  push_neg at hab
  rw [hab.1, hab.2] at ht
  simp only [zero_mul, add_zero] at ht
  exact absurd ht.symm (by exact_mod_cast hn.ne')
