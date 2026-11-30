import Mathlib

/-!
# Finiteness of non-Fibonacci solutions in OEIS A245046

Source: https://oeis.org/A245046
Credit: @mikaeldusenne

For each fixed positive index n, the selected conjecture concerns the set of
positive non-Fibonacci integers k for which k² + F(n)² is a product of two
distinct Fibonacci values. The entry starts at n = 1. Its programs search
positive k and positive Fibonacci indices.

Distinctness is imposed on the Fibonacci values, since F(1) = F(2) = 1.
The existence premise preserves the conditional wording in the source.
-/

namespace OMA.S_oeis_a245046

def solutions (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ k ∉ Set.range Nat.fib ∧
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ Nat.fib i ≠ Nat.fib j ∧
      k ^ 2 + (Nat.fib n) ^ 2 = Nat.fib i * Nat.fib j}

/-- For a fixed positive n, there are finitely many admissible k if any exist. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (solutions n).Nonempty → (solutions n).Finite := by
  sorry

end OMA.S_oeis_a245046

