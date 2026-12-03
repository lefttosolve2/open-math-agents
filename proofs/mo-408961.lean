import OMAStatements.S_mo_408961

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := by
  intro x c a δ A _ _ ha _ _ _ h
  exact h.trans (Finset.sum_le_sum fun n _ =>
    Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) ha.le)
