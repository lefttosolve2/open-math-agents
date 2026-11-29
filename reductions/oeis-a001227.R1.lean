import OMAStatements.S_oeis_a001227
import Mathlib

/-! # Reduction oeis-a001227.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a001227_R1

open OMA.S_oeis_a001227

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (A001227 n = A067742 n + 2 * A131576 n ∧ A001227 n = A082647 n + A131576 n)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1 ≤ n → (A001227 n = A067742 n + 2 * A131576 n ∧ A001227 n = A082647 n + A131576 n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001227.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a001227_R1
