import OMAStatements.S_oeis_a027117
import Mathlib

/-! # Reduction oeis-a027117.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a027117_R1

open OMA.S_oeis_a027117

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 9 < n → n ≤ 100 → (a n = 4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3) - a (n - 4) + 2 * a (n - 5) - a (n - 6))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 9 < n → (a n = 4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3) - a (n - 4) + 2 * a (n - 5) - a (n - 6))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027117.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a027117_R1
