import OMAStatements.S_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α hα hα1 hr hq hsumr hsumq i
  constructor
  · intro j
    exact add_nonneg (mul_nonneg hα (hr j)) (mul_nonneg (by linarith) (hq i j))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumr, hsumq i]
    ring