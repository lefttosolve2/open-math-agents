import Mathlib

/-!
# Sum of odd-indexed Fibonacci numbers

The question asks for an induction proof that `F(1) + F(3) + ... + F(2n-1) = F(2n)` for the Fibonacci
numbers. Formalized here with Mathlib's `Nat.fib` (`F 1 = F 2 = 1`).

Source: https://math.stackexchange.com/questions/1035861
-/

namespace OMA.S_mse_1035861

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range n, Nat.fib (2 * i + 1) = Nat.fib (2 * n) := by
  sorry

end OMA.S_mse_1035861
