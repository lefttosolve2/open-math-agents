import OMAStatements.S_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  constructor
  · intro t ht
    change (0 : ℝ) ≠ t
    exact ne_of_lt ht
  · intro z hzero hpos δ hδ
    have ht : 0 < δ / 2 := by linarith
    refine ⟨δ / 2, ht, by linarith, ?_⟩
    rw [hpos (δ / 2) ht true, hzero true]
    change |(1 : ℝ) - 1 / 2| = 1 / 2
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
    norm_num
