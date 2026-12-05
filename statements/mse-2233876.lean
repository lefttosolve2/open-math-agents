import Mathlib

/-!
# a² + b² + c² = a + b + c ⟹ (ab)² + (bc)² + (ca)² ≤ ab + bc + ca

The question: let `a, b, c` be non-negative numbers such that `a² + b² + c² = a + b + c`. Show that `(ab)² + (bc)² + (ca)² ≤ ab + bc + ac`.

Source: https://math.stackexchange.com/questions/2233876
-/

namespace OMA.S_mse_2233876

theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a ^ 2 + b ^ 2 + c ^ 2 = a + b + c → (a * b) ^ 2 + (b * c) ^ 2 + (c * a) ^ 2 ≤ a * b + b * c + a * c := by
  sorry

end OMA.S_mse_2233876
