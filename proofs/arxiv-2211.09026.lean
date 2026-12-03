import OMAStatements.S_arxiv_2211_09026
import Mathlib

/-!
Take the trace of the relation: `tr (A * B) = tr (B * A)`, and the trace of the identity is `n`. This gives
`a * tr A + b * tr B = n`. If both `a` and `b` vanished the left side would be `0`, but `n > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg Matrix.trace h
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    Fintype.card_fin] at ht
  rw [Matrix.trace_mul_comm B A] at ht
  have h1 : a * A.trace + b * B.trace = (n : ℂ) := by linear_combination ht
  refine ⟨h1, ?_⟩
  by_contra hc
  obtain ⟨ha, hb⟩ := not_or.mp hc
  rw [not_not] at ha hb
  rw [ha, hb, zero_mul, zero_mul, add_zero] at h1
  exact hn.ne' (Nat.cast_eq_zero.mp h1.symm)
