import OMAStatements.S_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  constructor
  · intro t ht; simp; linarith
  · intro z h0 hp δ hδ
    refine ⟨δ/2, by linarith, by linarith, ?_⟩
    rw [hp (δ/2) (by linarith) true, h0 true]
    norm_num