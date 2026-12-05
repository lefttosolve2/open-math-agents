import Mathlib

/-!
# Sum of k k! for k = 1..n equals (n+1)! - 1

The question asks for a proof that `∑_{k=1}^{n} k·k! = (n+1)! - 1`.
Formalized here over `ℕ` for every `n`.

Source: https://math.stackexchange.com/questions/410290
-/

namespace OMA.S_mse_410290

theorem main : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, k * Nat.factorial k) = Nat.factorial (n + 1) - 1 := by
  sorry

end OMA.S_mse_410290
