import Mathlib

/-!
# Ω(mn) = Ω(m) + Ω(n)

The question asks for a proof that `Ω(n)`, the number of prime factors counted with multiplicity, is completely additive.
Formalized here: for positive natural numbers `m n`, `Ω(m n) = Ω(m) + Ω(n)`.

Source: https://math.stackexchange.com/questions/1822837
-/

namespace OMA.S_mse_1822837

theorem main : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ArithmeticFunction.cardFactors (m * n) = ArithmeticFunction.cardFactors m + ArithmeticFunction.cardFactors n := by
  sorry

end OMA.S_mse_1822837
