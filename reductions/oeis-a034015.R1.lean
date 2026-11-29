import OMAStatements.S_oeis_a034015
import Mathlib

/-! # Reduction oeis-a034015.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a034015_R1

open OMA.S_oeis_a034015

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (a n = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), (-2 : ℚ) ^ (n - i) * (i.choose j : ℚ) * ((2 * i + j).choose n : ℚ) * ((n + 1).choose i : ℚ) / (n + 1))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (a n = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1), (-2 : ℚ) ^ (n - i) * (i.choose j : ℚ) * ((2 * i + j).choose n : ℚ) * ((n + 1).choose i : ℚ) / (n + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a034015.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a034015_R1
