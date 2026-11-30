import OMAStatements.S_oeis_a188672
import Mathlib

/-!
Reduction of oeis-a188672: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a188672_R1

open OMA.S_oeis_a188672

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ((∀ r : ℕ, 1 < r → ∃ q : ℕ, IsPrimePow q ∧ r * n < q ∧ q < r * (n + 1)) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 24, 56} : Finset ℕ))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ((∀ r : ℕ, 1 < r → ∃ q : ℕ, IsPrimePow q ∧ r * n < q ∧ q < r * (n + 1)) ↔
      n ∈ ({1, 2, 3, 4, 5, 6, 9, 12, 13, 14, 24, 56} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188672.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a188672_R1
