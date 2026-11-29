import OMAStatements.S_oeis_a071052
import Mathlib

/-! # Reduction oeis-a071052.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a071052_R1

open OMA.S_oeis_a071052

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (zeroCount (2*n) = zeroCount n + 2*n)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (zeroCount (2*n) = zeroCount n + 2*n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071052.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a071052_R1
