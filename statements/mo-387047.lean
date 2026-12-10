import Mathlib

namespace OMA.S_mo_387047

/-- Solvability of Pell's equation: for every positive non-square integer `d`,
there exist integers `x, y` with `y ≠ 0` such that `x^2 - d * y^2 = 1`. -/
theorem main :
    ∀ {d : ℤ}, 0 < d → ¬ IsSquare d → ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = 1 ∧ y ≠ 0 := by
  sorry

end OMA.S_mo_387047
