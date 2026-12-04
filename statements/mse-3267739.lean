import Mathlib

/-!
# In a finite field, x³ is a nonzero square iff x is

The question asks: for a finite field `k` and `x ∈ k^×`, is `x³ ∈ (k^×)²` equivalent to `x ∈ (k^×)²`? It is.
Formalized here for a finite field `k` and `x ≠ 0` (for nonzero elements, being a square in `k` is the same as being the square of a unit).

Source: https://math.stackexchange.com/questions/3267739
-/

namespace OMA.S_mse_3267739

theorem main : ∀ (k : Type) [Field k] [Fintype k] (x : k), x ≠ 0 → (IsSquare (x ^ 3) ↔ IsSquare x) := by
  sorry

end OMA.S_mse_3267739
