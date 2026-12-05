import OMAStatements.S_mo_115222

open OMA.S_mo_115222

/-- Jason Starr's negative-intersection obstruction (https://mathoverflow.net/a/115280), with
the auxiliary degree excluding cycles supported on the distinguished prime alone. -/
theorem OMA.solution : type_of% @OMA.S_mo_115222.main := by
  classical
  intro P I hI e H special hneg hmultiple z hintersection hdegree
  have he : z e ≠ 0 := by
    intro hzero
    have hnonneg : 0 ≤ degree z (I e) := by
      unfold degree Finsupp.sum
      apply Finset.sum_nonneg
      intro j hj
      have hje : j ≠ e := by
        intro h
        subst j
        exact (Finsupp.mem_support_iff.mp hj) hzero
      exact mul_nonneg (Int.natCast_nonneg _) (hI e j hje.symm)
    rw [hintersection] at hnonneg
    exact (not_lt_of_ge hnonneg) hneg
  refine ⟨he, ?_⟩
  by_contra h
  have hsingle : degree z H = (z e : ℤ) * H e := by
    unfold degree Finsupp.sum
    refine Finset.sum_eq_single e ?_ ?_
    · intro j hj hje
      exact (h ⟨j, hje, Finsupp.mem_support_iff.mp hj⟩).elim
    · intro he'
      exact (he' (Finsupp.mem_support_iff.mpr he)).elim
  exact hmultiple (z e) (hdegree.symm.trans hsingle)
