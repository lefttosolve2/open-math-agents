import OMAStatements.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext p
  rcases p with ⟨x, y⟩
  change ((x ^ 2 - 1) ^ 2 + (y ^ 2 - 1) ^ 2 = 0) ↔
    (x, y) ∈ ({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Set (ℝ × ℝ))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx : (x ^ 2 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hy : (y ^ 2 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have sign (t : ℝ) (ht : (t ^ 2 - 1) ^ 2 = 0) : t = 1 ∨ t = -1 := by
      have hzero : t ^ 2 - 1 = 0 := by
        simpa only [pow_two, mul_eq_zero, or_self] using ht
      have hfact : (t - 1) * (t + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfact with h₁ | h₂
      · left
        linarith
      · right
        linarith
    rcases sign x hx with rfl | rfl <;> rcases sign y hy with rfl | rfl <;> simp
  · intro h
    rcases h with h | h | h | h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num
