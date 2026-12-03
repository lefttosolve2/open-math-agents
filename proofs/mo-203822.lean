import OMAStatements.S_mo_203822

open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ hR hσ
  have hs : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hi : (∫ x in (0 : ℝ)..1, x) = (1 : ℝ)/2 := by norm_num [integral_id]
  simp only [Nat.sub_self, pow_zero, one_mul, hi]
  constructor
  · intro h
    have : (σ - Real.sqrt 2 / 2) * (σ + Real.sqrt 2 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  · rintro (rfl | rfl) <;> nlinarith