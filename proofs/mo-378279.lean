import OMAStatements.S_mo_378279

theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨by simp [OMA.S_mo_378279.E], Nat.le_sqrt.mpr (by simpa using hx), ?_⟩
  intro q
  unfold OMA.S_mo_378279.E
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro a _
    split_ifs
    · apply Finset.sum_nonneg
      intro b _
      split_ifs
      · positivity
      · exact le_refl _
    · exact le_refl _
