import OMAStatements.S_oeis_a026767
import Mathlib

/-! # Reduction oeis-a026767.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026767_R1

open OMA.S_oeis_a026767

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 100 → (((n : ℤ) + 1) * (a n : ℤ) + (-(n : ℤ) - 3) * (a (n - 1) : ℤ) + 2 * (-5 * (n : ℤ) + 4) * (a (n - 2) : ℤ) + 2 * (5 * (n : ℤ) + 3) * (a (n - 3) : ℤ) + (29 * (n : ℤ) - 83) * (a (n - 4) : ℤ) + (-29 * (n : ℤ) + 61) * (a (n - 5) : ℤ) + 10 * (-2 * (n : ℤ) + 11) * (a (n - 6) : ℤ) + 20 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 7 ≤ n → (((n : ℤ) + 1) * (a n : ℤ) + (-(n : ℤ) - 3) * (a (n - 1) : ℤ) + 2 * (-5 * (n : ℤ) + 4) * (a (n - 2) : ℤ) + 2 * (5 * (n : ℤ) + 3) * (a (n - 3) : ℤ) + (29 * (n : ℤ) - 83) * (a (n - 4) : ℤ) + (-29 * (n : ℤ) + 61) * (a (n - 5) : ℤ) + 10 * (-2 * (n : ℤ) + 11) * (a (n - 6) : ℤ) + 20 * ((n : ℤ) - 5) * (a (n - 7) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026767.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026767_R1
