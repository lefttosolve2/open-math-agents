import OMAStatements.S_oeis_a025191
import Mathlib

/-! # Reduction oeis-a025191.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a025191_R1

open OMA.S_oeis_a025191

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → (a n = A027914 n - A027914 (n - 1) ∧ a n = (A081673 n - A081673 (n - 1)) / 2)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1 ≤ n → (a n = A027914 n - A027914 (n - 1) ∧ a n = (A081673 n - A081673 (n - 1)) / 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025191.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a025191_R1
