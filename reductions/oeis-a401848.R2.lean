import OMAStatements.S_oeis_a401848
import Mathlib

/-!
Reduction of oeis-a401848.R2: split orbits reaching 2 by parity of the start.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a401848_R2

open OMA.S_oeis_a401848

def H1 : Prop := ∀ k : ℕ, 2 ≤ k → Even k → ∃ m : ℕ, f^[m] k = 2
def H2 : Prop := ∀ k : ℕ, 2 ≤ k → Odd k → ∃ m : ℕ, f^[m] k = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401848.main := by
  intro he ho k hk
  rcases Nat.even_or_odd k with h | h
  · exact he k hk h
  · exact ho k hk h

end OMA.R_oeis_a401848_R2
