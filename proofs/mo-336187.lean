import OMAStatements.S_mo_336187

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M
  dsimp only
  constructor
  · rintro ⟨hsym, hinv⟩
    have h01_10 : M 0 1 = M 1 0 := by
      have := hsym ![1, 0] ![0, 1]
      simpa using this
    have h10_neg : M 1 0 = -M 0 1 := by
      have := hinv ![1, 0] ![0, 1] ![1, 0]
      simp at this
      linear_combination this
    have h01 : M 0 1 = 0 := by
      have h2 : (2 : ℂ) * M 0 1 = 0 := by linear_combination h01_10 + h10_neg
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have h10 : M 1 0 = 0 := by rw [← h01_10, h01]
    have h11 : M 1 1 = 0 := by
      have := hinv ![1, 0] ![0, 1] ![0, 1]
      simpa using this
    exact ⟨h01, h10, h11⟩
  · rintro ⟨h01, h10, h11⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩
    · rw [h01, h10, h11]; ring
    · simp [h01, h10, h11]
