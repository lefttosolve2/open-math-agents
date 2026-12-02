import Mathlib

/-!
# F_{n+2} = 1 + sum of F_0..F_n

The question asks for an induction proof of `F_{n+2} = 1 + Σ_{i=0}^{n} F_i`.
Formalized here: `Nat.fib (n + 2) = 1 + ∑ i ∈ Finset.range (n + 1), Nat.fib i`.

Source: https://math.stackexchange.com/questions/2433891
-/

namespace OMA.S_mse_2433891

theorem main : ∀ n : ℕ, Nat.fib (n + 2) = 1 + ∑ i ∈ Finset.range (n + 1), Nat.fib i := by
  sorry

end OMA.S_mse_2433891
