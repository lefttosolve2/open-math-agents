import OMAStatements.S_mo_259119
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_259119.main := by
  intro z x y S
  have h1 : ∀ k : ℤ, ∀ a : ℝ, Real.cos ((k : ℝ) * (a + 2 * Real.pi)) = Real.cos ((k : ℝ) * a) := by
    intro k a
    rw [mul_add, Real.cos_add_int_mul_two_pi]
  have h2 : ∀ k : ℤ, ∀ a : ℝ, Real.cos ((k : ℝ) * -a) = Real.cos ((k : ℝ) * a) := by
    intro k a
    rw [mul_neg, Real.cos_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [S, h1, h2]
