import Mathlib

/-!
# C(a, b)·C(b, c) = C(a, a − c)·C(a − c, a − b)

The question: show `C(a,b)·C(b,c) = C(a, a−c)·C(a−c, a−b)`. Stated for natural numbers with `c ≤ b ≤ a`. `C(a,b)C(b,c) = C(a,c)C(a−c, b−c)`, and by symmetry `C(a, a−c) = C(a,c)` and `C(a−c, a−b) = C(a−c, b−c)`.

Source: https://math.stackexchange.com/questions/1701344
-/

namespace OMA.S_mse_1701344

theorem main : ∀ a b c : ℕ, c ≤ b → b ≤ a → Nat.choose a b * Nat.choose b c = Nat.choose a (a - c) * Nat.choose (a - c) (a - b) := by
  sorry

end OMA.S_mse_1701344
