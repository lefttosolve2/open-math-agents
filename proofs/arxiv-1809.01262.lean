import OMAStatements.S_arxiv_1809_01262

open OMA.S_arxiv_1809_01262 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have := congrArg (fun F => F ν) h
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finsupp.smul_apply, smul_eq_mul, layer] at this
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  by_cases hν : ν ≤ μ
  · simp [hν, mul_comm]
  · simp [hν]
