import Mathlib

/-!
# If 6 ∣ p₁² + ⋯ + pₙ² for primes pᵢ > 5 then 6 ∣ n

The question asks: let `n` be a positive integer and `p₁, …, pₙ` primes all greater than `5`; if `6` divides `p₁² + p₂² + ⋯ + pₙ²`, prove that `6` divides `n`.
Formalized here with the primes given as a function `p : Fin n → ℕ` (for `n = 0` the claim is trivial).

Source: https://math.stackexchange.com/questions/2087379
-/

namespace OMA.S_mse_2087379

theorem main : ∀ n : ℕ, ∀ p : Fin n → ℕ, (∀ i, (p i).Prime ∧ 5 < p i) → 6 ∣ ∑ i, p i ^ 2 → 6 ∣ n := by
  sorry

end OMA.S_mse_2087379
