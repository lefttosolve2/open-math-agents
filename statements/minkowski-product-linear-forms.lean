import Mathlib

/-!
# Minkowski's conjecture on products of inhomogeneous linear forms

Source: https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf
Credit: @mwhuss

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
-/

namespace OMA.S_minkowski_product_linear_forms

theorem main : ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ), Matrix.det L ≠ 0 → ∃ x : Fin n → ℤ, ∏ (i : Fin n), |∑ (j : Fin n), L i j * (x j : ℝ) - c i| ≤ |Matrix.det L| / (2 : ℝ) ^ n := by
  sorry

end OMA.S_minkowski_product_linear_forms
