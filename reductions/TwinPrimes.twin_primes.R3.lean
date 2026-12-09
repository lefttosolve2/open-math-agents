import FormalConjectures.Wikipedia.TwinPrimes

-- Reduction TwinPrimes.twin_primes.R3 of the Twin Prime Conjecture
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Congruence-Mod-6 (`6k ± 1`) Classification & Unboundedness Reduction of the Twin Prime Conjecture

Reduces `TwinPrimes.twin_primes` (`{p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite`) to:
1. `H1`: **Mod-6 Classification & Unboundedness Equivalence** —
   (a) Every twin prime pair `(p, p + 2)` with `5 ≤ p` satisfies `p % 6 = 5` (equivalently
       `∃ k ≥ 1, p = 6 * k - 1 ∧ p + 2 = 6 * k + 1`).
   (b) Exact equivalence:
       `{p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite ↔ ∀ N : ℕ, ∃ k ≥ N, Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)`.
2. `H2`: **Pure `6k ± 1` Twin-Prime Core** — for every `N : ℕ`, there exists `k ≥ N` such that
   `6 * k - 1` and `6 * k + 1` are both prime.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3

/-- Mod-6 classification of twin primes `≥ 5` and exact unboundedness equivalence in terms of
`6 * k - 1` and `6 * k + 1`. -/
def H1 : Prop :=
  (∀ p : ℕ, 5 ≤ p → Nat.Prime p → Nat.Prime (p + 2) → p % 6 = 5) ∧
  ({p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite ↔
    ∀ N : ℕ, ∃ k ≥ N, Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1))

/-- Pure `6k ± 1` twin-prime unboundedness core. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1)

theorem main : H1 → H2 → type_of% @TwinPrimes.twin_primes :=
  fun ⟨_, hiff⟩ hcore => hiff.mpr hcore

end OMA.R_TwinPrimes_twin_primes_R3
