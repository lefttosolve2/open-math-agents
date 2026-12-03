import OMAStatements.S_mo_221884

namespace OMA.P_mo_221884

open OMA.S_mo_221884

theorem solution : ∀ x y : ℝ,
    (6*x)*(-6*x)-(-6*y)^2 = -36*(x^2+y^2) ∧
    (3*x^2-3*y^2)^2+(-6*x*y)^2 = 9*(x^2+y^2)^2 ∧
    ((x ≠ 0 ∨ y ≠ 0) → (6*x)*(-6*x)-(-6*y)^2 < 0) := by
  intro x y
  refine ⟨by ring, by ring, ?_⟩
  rintro (hx | hy)
  · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
  · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]

end OMA.P_mo_221884

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := OMA.P_mo_221884.solution
