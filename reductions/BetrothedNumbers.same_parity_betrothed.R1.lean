import FormalConjectures.Wikipedia.BetrothedNumbers

-- Reduction BetrothedNumbers.same_parity_betrothed.R1 of same-parity betrothed numbers
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Parity-of-`σ` Square / Twice-a-Square Reduction of Same-Parity Betrothed Numbers

Reduces `BetrothedNumbers.same_parity_betrothed` (`∃ m n, m ≠ n ∧ IsBetrothed m n ∧ (Even m ↔ Even n)`) to:
1. `H1`: **Same-Parity Betrothed Structural Obstructions** — if `m ≠ n`, `IsBetrothed m n`, and
   `Even m ↔ Even n`, then `m + n + 1` is odd, so BOTH `σ 1 m` and `σ 1 n` are odd; hence BOTH
   `m` and `n` are squares or twice squares (`∈ {k², 2 k²}`), neither is `< 4`, and neither is prime.
2. `H2`: **Structured Same-Parity Betrothed Core** — existence of `4 ≤ m < n` of the same parity,
   each in `{k², 2 k²}`, with `IsBetrothed m n`.
-/

namespace OMA.R_BetrothedNumbers_same_parity_betrothed_R1

open BetrothedNumbers
open scoped ArithmeticFunction.sigma

/-- Structural obstructions on same-parity betrothed pairs: both entries are composite `≥ 4` and
belong to `{k², 2 k²}`. -/
def H1 : Prop :=
  ∀ m n : ℕ, m ≠ n → IsBetrothed m n → (Even m ↔ Even n) →
    4 ≤ m ∧ 4 ≤ n ∧ ¬ m.Prime ∧ ¬ n.Prime ∧
    (∃ u : ℕ, m = u ^ 2 ∨ m = 2 * u ^ 2) ∧
    (∃ v : ℕ, n = v ^ 2 ∨ n = 2 * v ^ 2)

/-- Ordered structured core: existence of `4 ≤ m < n` of the same parity in `{k², 2 k²}` with
`IsBetrothed m n`. -/
def H2 : Prop :=
  ∃ m n u v : ℕ, 4 ≤ m ∧ m < n ∧ (Even m ↔ Even n) ∧
    (m = u ^ 2 ∨ m = 2 * u ^ 2) ∧ (n = v ^ 2 ∨ n = 2 * v ^ 2) ∧
    IsBetrothed m n

theorem main : H1 → H2 → type_of% @BetrothedNumbers.same_parity_betrothed := by
  rintro _ ⟨m, n, _, _, _, hlt, hpar, _, _, hbet⟩
  exact ⟨m, n, ne_of_lt hlt, hbet, hpar⟩

end OMA.R_BetrothedNumbers_same_parity_betrothed_R1
