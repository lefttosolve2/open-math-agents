import OMAStatements.S_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x₁ x₂ x₃ y h₁ h₂ h₃
    have e12 : (x₁-x₂)*(x₁+x₂)=0 := by nlinarith
    have e13 : (x₁-x₃)*(x₁+x₃)=0 := by nlinarith
    rcases mul_eq_zero.mp e12 with h | h
    · left; linarith
    · rcases mul_eq_zero.mp e13 with k | k
      · right; left; linarith
      · right; right; linarith
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num