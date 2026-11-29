import OMAStatements.S_oeis_a001723
import Mathlib

/-! # Reduction oeis-a001723.R3 - alternative split of the forall over N -/

namespace OMA.R_oeis_a001723_R3

open OMA.S_oeis_a001723

/-- Part 1 of the R3 decomposition. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → (a n + 2 * (-2 * (n : ℤ) - 11) * a (n - 1) + (6 * (n : ℤ) ^ 2 + 60 * n + 151) * a (n - 2) - (2 * (n : ℤ) + 9) * (2 * (n : ℤ) ^ 2 + 18 * n + 41) * a (n - 3) + ((n : ℤ) + 4) ^ 4 * a (n - 4) = 0)

/-- Part 2 of the R3 decomposition. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → 100 < n → n ≤ 10000 → (a n + 2 * (-2 * (n : ℤ) - 11) * a (n - 1) + (6 * (n : ℤ) ^ 2 + 60 * n + 151) * a (n - 2) - (2 * (n : ℤ) + 9) * (2 * (n : ℤ) ^ 2 + 18 * n + 41) * a (n - 3) + ((n : ℤ) + 4) ^ 4 * a (n - 4) = 0)

/-- Part 3 of the R3 decomposition. -/
def H3 : Prop := ∀ n : ℕ, 10000 < n → 4 ≤ n → (a n + 2 * (-2 * (n : ℤ) - 11) * a (n - 1) + (6 * (n : ℤ) ^ 2 + 60 * n + 151) * a (n - 2) - (2 * (n : ℤ) + 9) * (2 * (n : ℤ) ^ 2 + 18 * n + 41) * a (n - 3) + ((n : ℤ) + 4) ^ 4 * a (n - 4) = 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a001723.main := by
  intro h1 h2 h3 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  rcases Nat.lt_or_ge n 10001 with hc | hc
  · exact h2 n hn (by omega) (by omega)
  · exact h3 n (by omega) hn
end OMA.R_oeis_a001723_R3
