import OMAStatements.S_mo_290953

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α hα hα_le hr hq hr_sum hq_sum i
  constructor
  · intro j
    exact add_nonneg (mul_nonneg hα (hr j))
      (mul_nonneg (sub_nonneg.mpr hα_le) (hq i j))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr_sum, hq_sum i]
    ring
