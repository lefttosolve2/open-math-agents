import OMAStatements.S_arxiv_1809_01262

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have hv := congrArg (fun f => f ν) h
  simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
    OMA.S_arxiv_1809_01262.layer, Finsupp.single_apply] at hv
  rw [Finset.sum_ite_eq' Finset.univ ν] at hv
  simp only [Finset.mem_univ, ↓reduceIte] at hv
  rw [hv]
  have hinner : ∀ μ : P,
      A μ * (∑ x ∈ Finset.univ.filter (fun ν' => ν' ≤ μ),
        if x = ν then Polynomial.X ^ height μ x else 0) =
      if ν ≤ μ then Polynomial.X ^ height μ ν * A μ else 0 := by
    intro μ
    rw [Finset.sum_ite_eq']
    by_cases hle : ν ≤ μ
    · simp [hle, mul_comm]
    · simp [hle]
  simp_rw [hinner]
  rw [Finset.sum_filter]
