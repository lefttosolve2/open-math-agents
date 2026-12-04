import OMAStatements.S_mo_259119

namespace OMA.P_mo_259119
open OMA.S_mo_259119

theorem solution : ∀ z x y : ℝ,
    let S : ℝ → ℝ → ℝ := fun a b =>
      ∑' n : ℤ, ∑' m : ℤ,
        Real.exp (-z*Real.sqrt ((m:ℝ)^2+(n:ℝ)^2)) *
          Real.cos ((m:ℝ)*b) * Real.cos ((n:ℝ)*a)
    S (x+2*Real.pi) y = S x y ∧ S (-x) y = S x y ∧
      S x (y+2*Real.pi) = S x y ∧ S x (-y) = S x y := by
  intro z x y
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; ext n; congr 1; ext m
    have : (n : ℝ) * (x + 2 * Real.pi) = (n : ℝ) * x + (n : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  · congr 1; ext n; congr 1; ext m
    rw [mul_neg, Real.cos_neg]
  · congr 1; ext n; congr 1; ext m
    have : (m : ℝ) * (y + 2 * Real.pi) = (m : ℝ) * y + (m : ℤ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_int_mul_two_pi]
  · congr 1; ext n; congr 1; ext m
    rw [mul_neg, Real.cos_neg]

end OMA.P_mo_259119

theorem OMA.solution : type_of% @OMA.S_mo_259119.main := OMA.P_mo_259119.solution
