import OMAStatements.S_oeis_a045406
import Mathlib

/-! # Reduction oeis-a045406.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a045406_R1

open OMA.S_oeis_a045406

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 100 → (a n + (2 * (n : ℤ) - 7) * a (n - 1) + ((n : ℤ) - 4) ^ 2 * a (n - 2) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 5 ≤ n → (a n + (2 * (n : ℤ) - 7) * a (n - 1) + ((n : ℤ) - 4) ^ 2 * a (n - 2) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045406.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a045406_R1
