import OMAStatements.S_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y
  simp only
  have hper : ∀ (k : ℤ) (a : ℝ), Real.cos ((k : ℝ) * (a + 2 * Real.pi)) = Real.cos ((k : ℝ) * a) := by
    intro k a
    rw [mul_add, show (k : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) from rfl,
      Real.cos_add_int_mul_two_pi]
  have hneg : ∀ (k : ℤ) (a : ℝ), Real.cos ((k : ℝ) * (-a)) = Real.cos ((k : ℝ) * a) := by
    intro k a; rw [mul_neg, Real.cos_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (refine tsum_congr fun n => tsum_congr fun m => ?_; simp only [hper, hneg])
