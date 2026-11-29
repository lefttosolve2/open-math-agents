import OMAStatements.S_oeis_a076449
import Mathlib

/-! # Reduction oeis-a076449.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a076449_R1

open OMA.S_oeis_a076449

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (∃ m : ℕ, 0 < m ∧ A039993 m = n)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (∃ m : ℕ, 0 < m ∧ A039993 m = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076449.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a076449_R1
