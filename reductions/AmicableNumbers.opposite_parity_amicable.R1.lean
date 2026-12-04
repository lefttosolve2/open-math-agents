import FormalConjectures.Wikipedia.AmicableNumbers

-- Reduction AmicableNumbers.opposite_parity_amicable.R1 of opposite-parity amicable numbers
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Parity-of-`σ` Square / Twice-a-Square Reduction of Opposite-Parity Amicable Numbers

Reduces `AmicableNumbers.opposite_parity_amicable` (`∃ a b, IsAmicable a b ∧ (Even a ↔ Odd b)`) to:
1. `H1`: **Parity-of-`σ₁` Characterization** — for every `n : ℕ` with `Odd (σ 1 n)`, `n` is
   either a perfect square or twice a perfect square (`∃ k, n = k ^ 2 ∨ n = 2 * k ^ 2`), and if
   `Odd n` as well, then `n` is an odd square (`∃ k, Odd k ∧ n = k ^ 2`).
   Consequently, any opposite-parity amicable pair `(a, b)` can be ordered with `Even a`,
   `a ∈ {u², 2 u²}`, and `b = v²` an odd square (`v ≥ 3`).
2. `H2`: **Structured Opposite-Parity Core** — existence of an even `a ∈ {u², 2 u²}` and an odd
   square `b = v²` (`Odd v`) forming an amicable pair `IsAmicable a b`.
-/

namespace OMA.R_AmicableNumbers_opposite_parity_amicable_R1

open scoped ArithmeticFunction.sigma

/-- Parity-of-`σ₁` theorem: `Odd (σ 1 n)` forces `n = k²` or `n = 2 k²`, and forces `n` to be an
odd square whenever `Odd n`. -/
def H1 : Prop :=
  (∀ n : ℕ, Odd (σ 1 n) → ∃ k : ℕ, n = k ^ 2 ∨ n = 2 * k ^ 2) ∧
  (∀ n : ℕ, Odd n → Odd (σ 1 n) → ∃ k : ℕ, Odd k ∧ n = k ^ 2)

/-- Structured core: existence of an amicable pair `(a, v²)` with `a` even (`a = u²` or `2 u²`)
and `v` odd. -/
def H2 : Prop :=
  ∃ u v a : ℕ, (a = u ^ 2 ∨ a = 2 * u ^ 2) ∧ Even a ∧ Odd v ∧ IsAmicable a (v ^ 2)

theorem main : H1 → H2 → type_of% @AmicableNumbers.opposite_parity_amicable := by
  rintro _ ⟨u, v, a, _, haev, hvodd, hamic⟩
  refine ⟨a, v ^ 2, hamic, ?_⟩
  have hvsq : Odd (v ^ 2) := hvodd.pow
  exact ⟨fun _ => hvsq, fun _ => haev⟩

end OMA.R_AmicableNumbers_opposite_parity_amicable_R1
