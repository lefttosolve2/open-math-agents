import OMAStatements.S_mo_147431

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  intro Q hQ N
  obtain ⟨k, hk⟩ := hQ
  refine ⟨k, 1, Finset.Icc 1 (N + 1), by simp, ?_⟩
  intro n hn
  rw [Finset.mem_Icc] at hn
  exact ⟨by omega, k, hk, by simp⟩
