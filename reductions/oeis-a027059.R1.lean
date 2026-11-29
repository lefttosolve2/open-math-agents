import OMAStatements.S_oeis_a027059
import Mathlib

/-! # Reduction oeis-a027059.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a027059_R1

open OMA.S_oeis_a027059

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → n ≤ 100 → (((n : ℤ) + 1) * (a n : ℤ) + 2 * (-4 * (n : ℤ) - 1) * (a (n - 1) : ℤ) + (19 * (n : ℤ) - 5) * (a (n - 2) : ℤ) + 6 * (-(n : ℤ) - 5) * (a (n - 3) : ℤ) + 3 * (-7 * (n : ℤ) + 41) * (a (n - 4) : ℤ) + 2 * (4 * (n : ℤ) - 29) * (a (n - 5) : ℤ) + ((n : ℤ) + 1) * (a (n - 6) : ℤ) + 6 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 9 ≤ n → (((n : ℤ) + 1) * (a n : ℤ) + 2 * (-4 * (n : ℤ) - 1) * (a (n - 1) : ℤ) + (19 * (n : ℤ) - 5) * (a (n - 2) : ℤ) + 6 * (-(n : ℤ) - 5) * (a (n - 3) : ℤ) + 3 * (-7 * (n : ℤ) + 41) * (a (n - 4) : ℤ) + 2 * (4 * (n : ℤ) - 29) * (a (n - 5) : ℤ) + ((n : ℤ) + 1) * (a (n - 6) : ℤ) + 6 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027059.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a027059_R1
