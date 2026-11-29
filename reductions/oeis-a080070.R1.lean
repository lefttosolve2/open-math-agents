import OMAStatements.S_oeis_a080070
import Mathlib

/-! # Reduction oeis-a080070.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a080070_R1

open OMA.S_oeis_a080070

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (((seqT n).word.map not).reverse = (seqT n).word ↔ n ∈ ({0, 1, 2, 4} : Finset ℕ))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (((seqT n).word.map not).reverse = (seqT n).word ↔ n ∈ ({0, 1, 2, 4} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080070.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a080070_R1
