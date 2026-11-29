import OMAStatements.S_oeis_a069994
import Mathlib

/-! # Reduction oeis-a069994.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a069994_R1

open OMA.S_oeis_a069994

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (a n = 2 * (((Polynomial.bernoulli (2 * n - 1)).eval (1 / 6 : ℚ)).num : ℚ))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1 ≤ n → (a n = 2 * (((Polynomial.bernoulli (2 * n - 1)).eval (1 / 6 : ℚ)).num : ℚ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069994.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a069994_R1
