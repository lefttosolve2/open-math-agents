import OMAStatements.S_oeis_a045994
import Mathlib

/-! # Reduction oeis-a045994.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a045994_R1

open OMA.S_oeis_a045994

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 100 → (((n : ℤ) + 1) * a n + 2 * (-2 * (n : ℤ) - 1) * a (n - 1) + 2 * (-(n : ℤ) + 3) * a (n - 2) + (11 * (n : ℤ) - 19) * a (n - 3) + (11 * (n : ℤ) - 27) * a (n - 4) + 3 * ((n : ℤ) - 3) * a (n - 5) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 5 ≤ n → (((n : ℤ) + 1) * a n + 2 * (-2 * (n : ℤ) - 1) * a (n - 1) + 2 * (-(n : ℤ) + 3) * a (n - 2) + (11 * (n : ℤ) - 19) * a (n - 3) + (11 * (n : ℤ) - 27) * a (n - 4) + 3 * ((n : ℤ) - 3) * a (n - 5) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045994.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a045994_R1
