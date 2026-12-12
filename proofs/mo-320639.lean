import OMAStatements.S_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ x₃ y h1 h2 h3
    have h12 : (x₁ - x₂) * (x₁ + x₂) = 0 := by linarith [h1, h2]
    have h13 : (x₁ - x₃) * (x₁ + x₃) = 0 := by linarith [h1, h3]
    rcases mul_eq_zero.mp h12 with h | h <;> rcases mul_eq_zero.mp h13 with h' | h'
    · left; linarith
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
