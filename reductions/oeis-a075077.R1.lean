import OMAStatements.S_oeis_a075077
import Mathlib

/-! # Reduction oeis-a075077.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a075077_R1

open OMA.S_oeis_a075077

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 100 → (n - 2 ≤ a n ∧ a n ≤ n + 1)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 6 < n → (n - 2 ≤ a n ∧ a n ≤ n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075077.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a075077_R1
