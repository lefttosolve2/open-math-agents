import OMAStatements.S_oeis_a327966
import Mathlib

/-!
Reduction of oeis-a327966: finite window vs open tail.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a327966_R1

open OMA.S_oeis_a327966

/-- Finite window. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → ∃ t : ℕ, Nat.iterate step t n = 0

/-- Open tail. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ t : ℕ, Nat.iterate step t n = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327966.main := by
  intro h1 h2 n
  by_cases h : n ≤ 10000
  · exact h1 n h
  · exact h2 n (by omega)

end OMA.R_oeis_a327966_R1
