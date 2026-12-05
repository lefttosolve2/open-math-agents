import OMAStatements.S_arxiv_2211_09026
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_09026.main := by
  intro n A B a b hn h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one] at ht
  rw [Matrix.trace_mul_comm A B] at ht
  have htrace : a * A.trace + b * B.trace = (n : ℂ) := by
    simp_all
  constructor
  · exact htrace
  · by_contra hab
    have ha : a = 0 := by
      by_contra ha
      exact hab (Or.inl ha)
    have hb : b = 0 := by
      by_contra hb
      exact hab (Or.inr hb)
    subst a
    subst b
    have hn0 : (0 : ℂ) = (n : ℂ) := by simpa using htrace
    have hn' : (n : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hn)
    exact hn' (hn0.symm)
