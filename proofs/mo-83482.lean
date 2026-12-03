import OMAStatements.S_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  constructor
  · intro t ht
    simp [ht.ne]
  · intro z hz0 hzt δ hδ
    refine ⟨δ / 2, by linarith, by linarith, ?_⟩
    rw [hzt (δ / 2) (by linarith) true, hz0 true]
    norm_num
