import OMAStatements.S_oeis_a027182
import Mathlib

/-! # Reduction oeis-a027182.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a027182_R1

open OMA.S_oeis_a027182

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 100 → (2 * ((n : ℤ) + 2) * a n + (-17 * (n : ℤ) - 23) * a (n - 1) + (47 * (n : ℤ) + 36) * a (n - 2) + 2 * (-22 * (n : ℤ) - 17) * a (n - 3) + 4 * (-(n : ℤ) + 20) * a (n - 4) + 8 * (2 * (n : ℤ) - 9) * a (n - 5) + 24 * (12 * (n : ℤ) - 47) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 6 ≤ n → (2 * ((n : ℤ) + 2) * a n + (-17 * (n : ℤ) - 23) * a (n - 1) + (47 * (n : ℤ) + 36) * a (n - 2) + 2 * (-22 * (n : ℤ) - 17) * a (n - 3) + 4 * (-(n : ℤ) + 20) * a (n - 4) + 8 * (2 * (n : ℤ) - 9) * a (n - 5) + 24 * (12 * (n : ℤ) - 47) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027182.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a027182_R1
