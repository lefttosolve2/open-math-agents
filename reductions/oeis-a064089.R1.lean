import OMAStatements.S_oeis_a064089
import Mathlib

/-! # Reduction oeis-a064089.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a064089_R1

open OMA.S_oeis_a064089

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → (5 * (n : ℚ) * a n + (-119 * (n : ℚ) + 180) * a (n - 1) + 12 * (-2 * (n : ℚ) + 3) * a (n - 2) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ n → (5 * (n : ℚ) * a n + (-119 * (n : ℚ) + 180) * a (n - 1) + 12 * (-2 * (n : ℚ) + 3) * a (n - 2) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064089.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a064089_R1
