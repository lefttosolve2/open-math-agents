import OMAStatements.S_arxiv_1809_01262
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have h1 := congrArg (fun f : P →₀ Polynomial ℤ => f ν) h
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finsupp.smul_apply, smul_eq_mul, OMA.S_arxiv_1809_01262.layer] at h1
  rw [h1]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hle : ν ≤ μ
  · rw [if_pos hle]
    simp [hle, mul_comm]
  · rw [if_neg hle]
    simp [hle]

