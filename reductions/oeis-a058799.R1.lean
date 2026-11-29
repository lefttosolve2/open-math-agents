import OMAStatements.S_oeis_a058799
import Mathlib

/-! # Reduction oeis-a058799.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a058799_R1

open OMA.S_oeis_a058799

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (frieze 2 n = ∑ j ∈ Finset.range (n + 1), (running j).1)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (frieze 2 n = ∑ j ∈ Finset.range (n + 1), (running j).1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a058799.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a058799_R1
