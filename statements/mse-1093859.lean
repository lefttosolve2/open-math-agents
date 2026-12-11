import Mathlib

/-!
# The system x ≡ 1 mod 2, x ≡ 2 mod 3, x ≡ 3 mod 5

The question asks for the solutions of `x ≡ 1 (mod 2)`, `x ≡ 2 (mod 3)`, `x ≡ 3 (mod 5)`.
Formalized here: a natural number satisfies all three congruences exactly when `x % 30 = 23`.

Source: https://math.stackexchange.com/questions/1093859
-/

namespace OMA.S_mse_1093859

theorem main : ∀ x : ℕ, (x % 2 = 1 ∧ x % 3 = 2 ∧ x % 5 = 3) ↔ x % 30 = 23 := by
  sorry

end OMA.S_mse_1093859
