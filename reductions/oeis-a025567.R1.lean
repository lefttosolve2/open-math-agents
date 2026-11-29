import OMAStatements.S_oeis_a025567
import Mathlib

/-! # Reduction oeis-a025567.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a025567_R1

open OMA.S_oeis_a025567

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 100 → (((n : ℚ) + 3) * a n + (-4 * (n : ℚ) - 8) * a (n - 1) + (2) * a (n - 2) + (8 * (n : ℚ) - 8) * a (n - 3) + (3 * (n : ℚ) - 9) * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 5 ≤ n → (((n : ℚ) + 3) * a n + (-4 * (n : ℚ) - 8) * a (n - 1) + (2) * a (n - 2) + (8 * (n : ℚ) - 8) * a (n - 3) + (3 * (n : ℚ) - 9) * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025567.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a025567_R1
