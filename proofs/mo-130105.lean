import OMAStatements.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y ⟨j, hj, heq⟩
  have hsum : (∑ i : Fin n, (x i - y i)) = x j - y j := by
    apply Finset.sum_eq_single j
    · intro i hi hij
      rw [heq i hij]
      simp
    · simp
  have hdiff : (∑ i : Fin n, x i) - (∑ i : Fin n, y i) = x j - y j := by
    rw [← Finset.sum_sub_distrib]
    exact hsum
  omega