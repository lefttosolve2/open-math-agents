import Mathlib

/-!
# n^4 + 4 is never prime for n > 1

The question asks for a proof that `n^4 + 4` is never prime for `n > 1`.
Formalized here: for every natural number `n > 1`, `¬ Nat.Prime (n ^ 4 + 4)`.

Source: https://math.stackexchange.com/questions/632615
-/

namespace OMA.S_mse_632615

theorem main : ∀ n : ℕ, 1 < n → ¬ Nat.Prime (n ^ 4 + 4) := by
  sorry

end OMA.S_mse_632615
