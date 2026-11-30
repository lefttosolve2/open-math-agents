import OMAStatements.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx : (x ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (y ^ 2 - 1)]
    have hy : (y ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
    have hx' : x ^ 2 - 1 = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hx)
    have hy' : y ^ 2 - 1 = 0 := mul_self_eq_zero.mp (by simpa [pow_two] using hy)
    have hx'' : (x - 1) * (x + 1) = 0 := by nlinarith
    have hy'' : (y - 1) * (y + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hx'' with hx | hx <;>
      rcases mul_eq_zero.mp hy'' with hy | hy <;>
      first
      | exact Or.inl ⟨by linarith, by linarith⟩
      | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
