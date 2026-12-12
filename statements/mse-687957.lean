import Mathlib

/-!
# Powers of the Fibonacci matrix

The question asks for the `n`-th power of the matrix `[[1, 1], [1, 0]]`. It is
`[[F(n+1), F(n)], [F(n), F(n-1)]]`; stated here for the power `n + 1`.

Source: https://math.stackexchange.com/questions/687957
-/

namespace OMA.S_mse_687957

theorem main : ∀ n : ℕ, (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ (n + 1) =
    !![Nat.fib (n + 2), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := by
  sorry

end OMA.S_mse_687957
