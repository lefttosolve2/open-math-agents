import OMAStatements.S_arxiv_1809_01262
import Mathlib


open OMA.S_arxiv_1809_01262 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have hl : ∀ μ, layer height μ ν = if ν ≤ μ then Polynomial.X ^ height μ ν else 0 := by
    intro μ
    unfold layer
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have h2 := congrArg (fun f => f ν) h
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.smul_apply, smul_eq_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, hl] at h2
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  split_ifs <;> simp [mul_comm]
