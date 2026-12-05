import Mathlib

/-!
# Sum of i · F_(2i) equals (n+1) F_(2n+1) - F_(2n+2)

The question asks to prove that for all `n ∈ ℕ`, `∑_{i=0}^{n} i · F_{2i} = (n+1) F_{2n+1} - F_{2n+2}`, with `F_0 = 0`, `F_1 = 1` (Mathlib `Nat.fib`). The identity is stated in `ℤ`.

Source: https://math.stackexchange.com/questions/3152182
-/

namespace OMA.S_mse_3152182

theorem main : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (i : ℤ) * (Nat.fib (2 * i) : ℤ) = ((n : ℤ) + 1) * (Nat.fib (2 * n + 1) : ℤ) - (Nat.fib (2 * n + 2) : ℤ) := by
  sorry

end OMA.S_mse_3152182
