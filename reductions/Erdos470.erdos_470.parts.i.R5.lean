import FormalConjectures.ErdosProblems.«470»

-- Reduction Erdos470.erdos_470.parts.i.R5 of Erdős Problem 470 (part i)
-- Credit: @DiscoCharlie
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Odd-Abundancy `ω(n) ≥ 3` & Pure Divisor-Sum Reduction of Erdős Problem 470 (part i)

Every odd abundant number must have at least 3 distinct odd prime factors, because if `n = p^a q^b`
with odd primes `3 ≤ p < q` then `σ(n) / n < (p / (p - 1))(q / (q - 1)) ≤ 15 / 8 < 2`.

This reduces Erdős Problem 470 part (i) (`∃ n : ℕ, n.Weird ∧ Odd n`) into two exact, lossless steps:
1. `H1`: **Odd-Weird `ω(n) ≥ 3` & Pure Divisor-Sum Characterization** — for every odd `n`,
   `n.Weird` holds if and only if `3 ≤ n.primeFactors.card`, `2 * n < ∑ d ∈ n.divisors, d`, and
   no subset `S ⊆ n.properDivisors` satisfies `∑ d ∈ S, d = n`.
2. `H2`: **Pure Divisor/Subset-Sum Odd Weird Existence Core** — eliminates `Nat.Weird`,
   `Nat.Abundant`, and `Nat.Pseudoperfect` completely while baking in the necessary `3 ≤ ω(n)`
   constraint.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R5

open Finset

/-- Exact characterization of odd weird numbers: an odd `n` is weird iff it has at least 3
distinct prime factors, divisor sum `> 2n`, and no proper-divisor subset summing to `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n →
    (n.Weird ↔
      3 ≤ n.primeFactors.card ∧
      2 * n < ∑ d ∈ n.divisors, d ∧
      ∀ S : Finset ℕ, S ⊆ n.properDivisors → ∑ d ∈ S, d ≠ n)

/-- Pure divisor/subset-sum odd weird existence core with `3 ≤ n.primeFactors.card`. -/
def H2 : Prop :=
  ∃ n : ℕ, Odd n ∧ 3 ≤ n.primeFactors.card ∧
    2 * n < ∑ d ∈ n.divisors, d ∧
    ∀ S : Finset ℕ, S ⊆ n.properDivisors → ∑ d ∈ S, d ≠ n

theorem main : H1 → H2 → type_of% @Erdos470.erdos_470.parts.i := by
  rintro h1 ⟨n, hodd, h3, hab, hnp⟩
  exact ⟨n, (h1 n hodd).mpr ⟨h3, hab, hnp⟩, hodd⟩

end OMA.R_Erdos470_erdos_470_parts_i_R5
