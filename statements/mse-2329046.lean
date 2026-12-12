import Mathlib

/-!
# The odd integers and the powers of 2 have the same cardinality

The question asks to show that the set of odd integers has the same cardinality as `{2^n | n ∈ ℕ}`.
Formalized here with `Cardinal.mk`, the powers taken in `ℕ`.

Source: https://math.stackexchange.com/questions/2329046
-/

namespace OMA.S_mse_2329046

theorem main : Cardinal.mk {n : ℤ | Odd n} = Cardinal.mk {m : ℕ | ∃ k : ℕ, m = 2 ^ k} := by
  sorry

end OMA.S_mse_2329046
