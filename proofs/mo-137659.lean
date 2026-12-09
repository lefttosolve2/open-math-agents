import OMAStatements.S_mo_137659

open OMA.S_mo_137659


theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext q
  rcases q with ⟨x, y⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 : x ^ 2 - 1 = 0 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have h2 : y ^ 2 - 1 = 0 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hx : x = 1 ∨ x = -1 := by
      have : x ^ 2 = 1 := by linarith
      exact sq_eq_one_iff.mp this
    have hy : y = 1 ∨ y = -1 := by
      have : y ^ 2 = 1 := by linarith
      exact sq_eq_one_iff.mp this
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · intro h
    simp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
