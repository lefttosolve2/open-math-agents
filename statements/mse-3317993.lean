import Mathlib

/-!
# n(n + 1) = p² only for n = p = 0

The question asks for the solutions of `n(n + 1) = p²` with `n ∈ ℕ`. Since `n² ≤ n(n + 1) < (n + 1)²`, the only solution is `n = p = 0` (so there is none with `p` prime).
Formalized here for naturals `n, p`.

Source: https://math.stackexchange.com/questions/3317993
-/

namespace OMA.S_mse_3317993

theorem main : ∀ n p : ℕ, n * (n + 1) = p ^ 2 ↔ n = 0 ∧ p = 0 := by
  sorry

end OMA.S_mse_3317993
