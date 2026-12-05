import Mathlib

/-!
# Every open set in R is a countable union of rational open intervals

The question asks for a proof that every open set in `ℝ` is a countable union of open intervals with rational endpoints.
Formalized here: for open `U` there is a countable set `s` of rational pairs with `U = ⋃ (p,q) ∈ s, (p, q)`.

Source: https://math.stackexchange.com/questions/1502663
-/

namespace OMA.S_mse_1502663

theorem main : ∀ U : Set ℝ, IsOpen U → ∃ s : Set (ℚ × ℚ), s.Countable ∧ U = ⋃ p ∈ s, Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := by
  sorry

end OMA.S_mse_1502663
