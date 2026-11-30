import OMAStatements.S_mo_404703

theorem OMA.solution : type_of% @OMA.S_mo_404703.main := by
  intro p
  constructor
  · rintro ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · nlinarith [sq_nonneg (p + 1), sq_nonneg p]
      · nlinarith [sq_nonneg (p - 1), sq_nonneg p]
    rw [hk0, mul_zero] at hk
    exact hk
  · rintro rfl
    simp
