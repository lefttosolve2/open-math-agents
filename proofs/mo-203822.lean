import OMAStatements.S_mo_203822

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ _ _
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp only [Nat.sub_self, pow_zero, one_mul, integral_id]
  constructor
  · intro h
    have hz : (σ - Real.sqrt 2 / 2) * (σ + Real.sqrt 2 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith
    · right; linarith
  · rintro (h|h) <;> rw [h] <;> nlinarith
