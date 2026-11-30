import OMAStatements.S_oeis_a034881
import Mathlib

/-!
Reduction of oeis-a034881: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a034881_R1

open OMA.S_oeis_a034881

def H1 : Prop := ∀ n : ℕ, Even n → ∃ m : ℕ, a n < m ∧
    ∀ i : ℕ, (h : i < n + 1) → Nat.Prime (m * a i + 1)

def H2 : Prop := ∀ n : ℕ, Odd n → ∃ m : ℕ, a n < m ∧
    ∀ i : ℕ, (h : i < n + 1) → Nat.Prime (m * a i + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a034881.main := by
  intro he ho n
  rcases Nat.even_or_odd n with h | h
  · exact he n h
  · exact ho n h

end OMA.R_oeis_a034881_R1
