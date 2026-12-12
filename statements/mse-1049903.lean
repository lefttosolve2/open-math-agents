import Mathlib

/-!
# √(11…1 + 55…5²) = 55…56

The question asks how to prove the pattern `√(11 + 5²) = 6`, `√(111 + 55²) = 56`, `√(1111 + 555²) = 556`, and so on.
Formalized here with the repunit `R_n = ∑_{i < n} 10^i` (`n` ones): `√(R_{n+1} + (5·R_n)²) = 5·R_n + 1`, using the natural-number square root.

Source: https://math.stackexchange.com/questions/1049903
-/

namespace OMA.S_mse_1049903

theorem main : ∀ n : ℕ, Nat.sqrt ((∑ i ∈ Finset.range (n + 1), 10 ^ i) + (5 * ∑ i ∈ Finset.range n, 10 ^ i) ^ 2) = 5 * (∑ i ∈ Finset.range n, 10 ^ i) + 1 := by
  sorry

end OMA.S_mse_1049903
