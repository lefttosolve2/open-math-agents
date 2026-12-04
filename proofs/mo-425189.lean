import OMAStatements.S_mo_425189

namespace OMA.P_mo_425189
open OMA.S_mo_425189

theorem solution : ∀ n : ℕ, n ≠ 0 → ∀ t : ℝ,
    (Real.cos ((n : ℝ)^2*t)/(n : ℝ))^2 +
      (Real.sin ((n : ℝ)^2*t)/(n : ℝ))^2 = 1/(n : ℝ)^2 := by
  intro n _ t
  rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]

end OMA.P_mo_425189

theorem OMA.solution : type_of% @OMA.S_mo_425189.main := OMA.P_mo_425189.solution
