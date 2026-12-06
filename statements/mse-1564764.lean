import Mathlib

/-!
# If a prime ideal P contains no nontrivial zero divisors, R is an integral domain

The question: `R` is a commutative ring and `P` a prime ideal of `R` with no nontrivial zero divisors in it; show `R` is an integral domain. Stated with the hypothesis as: for `a ∈ P` and any `b`, `ab = 0` implies `a = 0` or `b = 0`. If `ab = 0` then `ab ∈ P`, so `a ∈ P` or `b ∈ P`, and the hypothesis applies; `R` is nontrivial because `P ≠ R`.

Source: https://math.stackexchange.com/questions/1564764
-/

namespace OMA.S_mse_1564764

theorem main : ∀ (R : Type) [CommRing R] (P : Ideal R), P.IsPrime → (∀ a ∈ P, ∀ b : R, a * b = 0 → a = 0 ∨ b = 0) → IsDomain R := by
  sorry

end OMA.S_mse_1564764
