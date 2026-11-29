import OMAStatements.S_oeis_a073155
import Mathlib

/-! # Reduction oeis-a073155.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a073155_R1

open OMA.S_oeis_a073155

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 100 → (((n : ℚ) + 1) * a n + (-3 * (n : ℚ) + 4) * a (n - 1) + (-12 * (n : ℚ) + 14) * a (n - 2) + (-12 * (n : ℚ) + 22) * a (n - 3) + (-4 * (n : ℚ) + 10) * a (n - 4) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 4 ≤ n → (((n : ℚ) + 1) * a n + (-3 * (n : ℚ) + 4) * a (n - 1) + (-12 * (n : ℚ) + 14) * a (n - 2) + (-12 * (n : ℚ) + 22) * a (n - 3) + (-4 * (n : ℚ) + 10) * a (n - 4) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073155.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a073155_R1
