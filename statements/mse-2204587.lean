import Mathlib

/-!
# n ↦ 2^ω(n) is multiplicative but not completely multiplicative

The question: define `ρ(n) = 2^m`, where `m` is the number of primes in the factorization of `n`, and prove that `ρ` is multiplicative but not completely multiplicative. The primes are counted without repetition (the claim is false when they are counted with multiplicity, since `2^Ω(n)` is completely multiplicative), so `ρ(n) = 2^(card of the set of prime factors of n)`. Coprime numbers have disjoint sets of prime factors, while `ρ(4) = 2 ≠ 4 = ρ(2)ρ(2)`.

Source: https://math.stackexchange.com/questions/2204587
-/

namespace OMA.S_mse_2204587

theorem main : (∀ m n : ℕ, Nat.Coprime m n → 2 ^ (m * n).primeFactors.card = 2 ^ m.primeFactors.card * 2 ^ n.primeFactors.card) ∧ ¬ ∀ m n : ℕ, 2 ^ (m * n).primeFactors.card = 2 ^ m.primeFactors.card * 2 ^ n.primeFactors.card := by
  sorry

end OMA.S_mse_2204587
