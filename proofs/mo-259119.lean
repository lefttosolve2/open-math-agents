import OMAStatements.S_mo_259119

/-! The two independent angular symmetries follow term by term, including
for the nested totalized sums in the canonical statement. -/
theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  dsimp only
  have hp (k : ℤ) (t : ℝ) :
      Real.cos ((k : ℝ) * (t + 2 * Real.pi)) = Real.cos ((k : ℝ) * t) := by
    rw [mul_add]
    exact Real.cos_add_int_mul_two_pi ((k : ℝ) * t) k
  simp only [hp, mul_neg, Real.cos_neg, true_and, and_self]
