import OMAStatements.S_oeis_a350430
import Mathlib

/-!
Reduction of oeis-a350430: split the ≠6 sixth-power representation claim by parity of N.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a350430_R1

open OMA.S_oeis_a350430

def H1 : Prop := ∀ N : ℕ, Even N → reps N ≠ 6

def H2 : Prop := ∀ N : ℕ, Odd N → reps N ≠ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350430.main := by
  intro he ho N
  rcases Nat.even_or_odd N with h | h
  · exact he N h
  · exact ho N h

end OMA.R_oeis_a350430_R1
