import OMAStatements.S_mo_235641

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  calc
    (∑ i, ∑ j, p i * A i j * B j k) =
        ∑ j, (∑ i, p i * A i j) * B j k := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ j, (∑ i, q i * C i j) * B j k := by
      simp only [h]
    _ = ∑ i, ∑ j, q i * C i j * B j k := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
