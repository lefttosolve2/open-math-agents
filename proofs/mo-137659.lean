import OMAStatements.S_mo_137659

 theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  constructor
  · intro h
    rcases q with ⟨x, y⟩
    change (x ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 2 = 0 at h
    have hx : x ^ 2 = 1 := by
      have hn1 : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
      have hn2 : 0 ≤ (y ^ 2 - 1) ^ 2 := sq_nonneg _
      nlinarith [h]
    have hy : y ^ 2 = 1 := by
      have hn1 : 0 ≤ (x ^ 2 - 1) ^ 2 := sq_nonneg _
      have hn2 : 0 ≤ (y ^ 2 - 1) ^ 2 := sq_nonneg _
      nlinarith [h]
    have hx' : x = 1 ∨ x = -1 := by
      exact (sq_eq_sq_iff_eq_or_eq_neg).mp (by nlinarith [hx])
    have hy' : y = 1 ∨ y = -1 := by
      exact (sq_eq_sq_iff_eq_or_eq_neg).mp (by nlinarith [hy])
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · simp
    · simp
    · simp
    · simp
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · rcases h with ⟨rfl, rfl⟩
      norm_num
    · rcases h with ⟨rfl, rfl⟩
      norm_num
