import OMAStatements.S_mo_87914

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hEq
  have h0 : 0 ≤ f := by rw [hEq]; positivity
  have hg : g ^ 2 ≤ f := by rw [hEq]; linarith [sq_nonneg h]
  refine ⟨h0, hg, ?_⟩
  have hsq : h ^ 2 = Real.sqrt (f - g ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    linarith
  exact eq_or_eq_neg_of_sq_eq_sq h (Real.sqrt (f - g ^ 2)) hsq
