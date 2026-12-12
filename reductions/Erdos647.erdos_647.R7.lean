import FormalConjectures.ErdosProblems.«647»

-- Reduction Erdos647.erdos_647.R7 of Erdős Problem 647
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Square-Root Window & `4 ∣ n` Reduction of Erdős Problem 647

Uses the universal elementary divisor bound `σ 0 m ≤ 2 * Nat.sqrt m` (proved in `H1`) together
with the local parity obstruction at `n - 1` and `n - 2` (`4 ∣ n` for every solution `n > 24`)
to reduce Erdős Problem 647 (`∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2`) without loss of
generality to a pure local square-root window search:

1. `H1`: **Universal Square-Root Divisor Bound, Local Window Equivalence & `4 ∣ n` Obstruction**
   — proves `∀ m, σ 0 m ≤ 2 * Nat.sqrt m`, `∀ n > 24`, the global condition
   `⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2` is equivalent to the local window check
   `∀ k, 1 ≤ k → k < 2 * Nat.sqrt n → σ 0 (n - k) ≤ k + 2`, and every solution `n > 24` satisfies
   `4 ∣ n`.
2. `H2`: **Local Square-Root Window Search Core** — eliminates `⨆`, `Fin n`, and all `m ≤ n - 2√n`:
   `∃ n > 24, 4 ∣ n ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * Nat.sqrt n → σ 0 (n - k) ≤ k + 2`.
-/

namespace OMA.R_Erdos647_erdos_647_R7

open ArithmeticFunction.sigma

/-- Universal square-root divisor bound, exact local square-root window equivalence, and the
`4 ∣ n` congruence obstruction for all solutions `n > 24`. -/
def H1 : Prop :=
  (∀ m : ℕ, σ 0 m ≤ 2 * Nat.sqrt m) ∧
  (∀ n : ℕ, 24 < n →
    ((⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2) ↔
      (4 ∣ n ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * Nat.sqrt n → σ 0 (n - k) ≤ k + 2)))

/-- Local square-root window search core: find `n > 24` divisible by `4` such that
`σ 0 (n - k) ≤ k + 2` for every shift `1 ≤ k < 2 * Nat.sqrt n`. -/
def H2 : Prop :=
  ∃ n : ℕ, 24 < n ∧ 4 ∣ n ∧ ∀ k : ℕ, 1 ≤ k → k < 2 * Nat.sqrt n → σ 0 (n - k) ≤ k + 2

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647 := by
  rintro ⟨_, hiff⟩ ⟨n, hn24, h4, hwin⟩
  exact ⟨n, hn24, (hiff n hn24).mpr ⟨h4, hwin⟩⟩

end OMA.R_Erdos647_erdos_647_R7
