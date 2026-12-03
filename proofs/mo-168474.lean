import OMAStatements.S_mo_168474

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨fun j => if j = 0 then 1 else if j = 1 then -1 else 0, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp at this
  · intro i
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases h1 : i = 1 <;> simp [h0, h1]
  · intro _
    have h01 : (1 : Fin (m + 2)) ≠ 0 := by simp [Fin.ext_iff]
    simp only [one_mul]
    rw [Finset.sum_ite, Finset.sum_ite]
    simp [Finset.filter_eq', Finset.filter_ne', h01]
