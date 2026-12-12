import Mathlib

/-!
# 1*1! + 2*2! + ... + n*n! = (n+1)! - 1

The question asks for a proof of `1·1! + 2·2! + ... + n·n! = (n+1)! - 1`.
Formalized here: for every natural number `n`, `∑ i ∈ Finset.range n, (i + 1) * (i + 1)! + 1 = (n + 1)!` (the identity with `1` moved across).

Source: https://math.stackexchange.com/questions/1157820
-/

namespace OMA.S_mse_1157820

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i + 1) * Nat.factorial (i + 1) + 1 = Nat.factorial (n + 1) := by
  sorry

end OMA.S_mse_1157820
