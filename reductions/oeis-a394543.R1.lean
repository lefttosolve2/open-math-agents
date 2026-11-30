import OMAStatements.S_oeis_a394543
import Mathlib

/-!
Reduction of oeis-a394543: split the power-of-two claim by whether the
minimal HasLifetime witness is even or odd.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a394543_R1

open OMA.S_oeis_a394543

def H1 : Prop :=
  ∀ time x : ℕ, Even x → IsLeast {n | HasLifetime n time} x →
    ∃ t k : ℕ, (step^[t]) x = 2 ^ k

def H2 : Prop :=
  ∀ time x : ℕ, Odd x → IsLeast {n | HasLifetime n time} x →
    ∃ t k : ℕ, (step^[t]) x = 2 ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394543.main := by
  intro he ho time x hx
  rcases Nat.even_or_odd x with h | h
  · exact he time x h hx
  · exact ho time x h hx

end OMA.R_oeis_a394543_R1
