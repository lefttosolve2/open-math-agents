import Mathlib

namespace OMA.S_mo_264738

abbrev Idx := Fin 4

def A : Matrix Idx Idx ℚ := !![1,1,0,0; 1,0,1,0; 1,0,0,1; 1,0,0,0]
def b : Idx → ℚ := ![-20/3,-7/3,-3,-3]
def c : Idx → ℚ := ![17,14/9,1,3]

/-- Each coordinate must be nonzero in the original reciprocal equation. -/
def Sol (x : Idx → ℝ) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ i, (∑ j, (A i j : ℝ) * x j) + b i + c i / x i = 0

/-- A rational four-variable instance with invertible nonnegative linear part and
positive diagonal reciprocal part has real solutions, but no solution has a first
coordinate expressible by radicals over the rationals, even using complex radicals. -/
theorem main :
    (∀ i j, 0 ≤ A i j) ∧ A.det ≠ 0 ∧ (∀ i, 0 < c i) ∧
    (∃ x, Sol x) ∧ (∀ x, Sol x → (x 0 : ℂ) ∉ solvableByRad ℚ ℂ) := by
  sorry

end OMA.S_mo_264738
