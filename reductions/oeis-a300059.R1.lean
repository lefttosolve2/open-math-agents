import OMAStatements.S_oeis_a300059
import Mathlib

/-!
Reduction of oeis-a300059: split the run-extension claim by parity of m.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a300059_R1

open OMA.S_oeis_a300059

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → Even m → HasRun m → HasRun (m + 1)

def H2 : Prop := ∀ m : ℕ, 1 ≤ m → Odd m → HasRun m → HasRun (m + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300059.main := by
  intro he ho m hm hrun
  rcases Nat.even_or_odd m with h | h
  · exact he m hm h hrun
  · exact ho m hm h hrun

end OMA.R_oeis_a300059_R1
