import FormalConjectures.Wikipedia.AmicableNumbers

-- Reduction AmicableNumbers.relatively_prime_amicable.R1 of relatively prime amicable numbers
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Symmetry, Non-Primality (`4 ≤ a < b`) & Multiplicative `σ₁(ab) = (a+b)²` Reduction

Reduces `AmicableNumbers.relatively_prime_amicable` (`∃ a b, IsAmicable a b ∧ a ≠ b ∧ a.Coprime b`) to:
1. `H1`: **Structural Properties of Coprime Amicable Pairs** — any coprime amicable pair `(a, b)`
   satisfies `4 ≤ a`, `4 ≤ b`, `¬ a.Prime`, `¬ b.Prime`, and `σ 1 (a * b) = (a + b) ^ 2`.
   By symmetry of `IsAmicable`, WLOG `4 ≤ a < b`.
2. `H2`: **Ordered Composite Coprime Amicable Core** — existence of composite coprime `4 ≤ a < b`
   with `IsAmicable a b` and `σ 1 (a * b) = (a + b) ^ 2`.
-/

namespace OMA.R_AmicableNumbers_relatively_prime_amicable_R1

open scoped ArithmeticFunction.sigma

/-- Structural obstructions on coprime amicable pairs: neither entry is `< 4` or prime, and
`σ 1 (a * b) = (a + b) ^ 2`. -/
def H1 : Prop :=
  ∀ a b : ℕ, IsAmicable a b → a.Coprime b →
    4 ≤ a ∧ 4 ≤ b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧ σ 1 (a * b) = (a + b) ^ 2

/-- Ordered composite coprime amicable pair core. -/
def H2 : Prop :=
  ∃ a b : ℕ, 4 ≤ a ∧ a < b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧ a.Coprime b ∧
    IsAmicable a b ∧ σ 1 (a * b) = (a + b) ^ 2

theorem main : H1 → H2 → type_of% @AmicableNumbers.relatively_prime_amicable := by
  rintro _ ⟨a, b, _, hlt, _, _, hcop, hamic, _⟩
  exact ⟨a, b, hamic, ne_of_lt hlt, hcop⟩

end OMA.R_AmicableNumbers_relatively_prime_amicable_R1
