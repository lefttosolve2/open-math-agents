import OMAStatements.S_oeis_a024199
import Mathlib

/-! # Reduction oeis-a024199.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a024199_R1

open OMA.S_oeis_a024199

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → ((a n : ℝ) = 1 / 2 * ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ ((n : ℤ) - k + 1) * (Nat.factorial k : ℝ) * dfact (2 * (n : ℤ) - 2 * k - 3))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ((a n : ℝ) = 1 / 2 * ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ ((n : ℤ) - k + 1) * (Nat.factorial k : ℝ) * dfact (2 * (n : ℤ) - 2 * k - 3))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a024199.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a024199_R1
