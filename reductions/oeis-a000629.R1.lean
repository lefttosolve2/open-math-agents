import OMAStatements.S_oeis_a000629
import Mathlib

/-! # Reduction oeis-a000629.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a000629_R1

open OMA.S_oeis_a000629

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (necklaceCount n = ∑ k ∈ Finset.range (n + 1), triangleEntry n k)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (necklaceCount n = ∑ k ∈ Finset.range (n + 1), triangleEntry n k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000629.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a000629_R1
