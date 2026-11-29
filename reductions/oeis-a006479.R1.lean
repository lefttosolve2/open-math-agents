import OMAStatements.S_oeis_a006479
import Mathlib

/-! # Reduction oeis-a006479.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a006479_R1

open OMA.S_oeis_a006479

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (a n = -3 - 2 * (u (n + 2) : ℤ) - 3 * (u (n + 1) : ℤ) + 2 * (v n : ℤ) + (Nat.fib (n + 5) : ℤ))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (a n = -3 - 2 * (u (n + 2) : ℤ) - 3 * (u (n + 1) : ℤ) + 2 * (v n : ℤ) + (Nat.fib (n + 5) : ℤ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006479.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a006479_R1
