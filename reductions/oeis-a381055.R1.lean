import OMAStatements.S_oeis_a381055
import Mathlib

/-!
Reduction of oeis-a381055: split the negating Collatz conjecture into positive and negative starts.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a381055_R1

open OMA.S_oeis_a381055

/-- Positive starts. -/
def H1 : Prop := ∀ x : ℤ, 0 < x → ∃ k : ℕ, a^[k] x = 1

/-- Negative starts. -/
def H2 : Prop := ∀ x : ℤ, x < 0 → ∃ k : ℕ, a^[k] x = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381055.main := by
  intro hp hn x hx
  rcases lt_trichotomy x 0 with h | h | h
  · exact hn x h
  · exact (hx h).elim
  · exact hp x h

end OMA.R_oeis_a381055_R1
