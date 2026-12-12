import Mathlib

/-!
# sqrt(2 + 9n) is never an integer

The question asks to prove that `√(2 + 9n)` is never an integer.
Formalized here: for natural numbers `n` and `m`, `m ^ 2 ≠ 2 + 9 * n`.

Source: https://math.stackexchange.com/questions/672615
-/

namespace OMA.S_mse_672615

theorem main : ∀ n m : ℕ, m ^ 2 ≠ 2 + 9 * n := by
  sorry

end OMA.S_mse_672615
