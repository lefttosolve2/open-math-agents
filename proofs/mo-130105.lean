import OMAStatements.S_mo_130105

open OMA.S_mo_130105

theorem OMA.solution : type_of% @OMA.S_mo_130105.main := by
  intro n x y h
  rcases h with ⟨j, hj, hother⟩
  have hsum : (∑ i : Fin n, x i) - (∑ i : Fin n, y i) = x j - y j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_single j
    · intro i _ hij
      simp [hother i hij]
    · simp
  have hdiff : x j - y j = 1 ∨ x j - y j = -1 := by
    omega
  rcases hdiff with hdiff | hdiff <;> omega
