import OMAStatements.S_oeis_a251413
import Mathlib

/-!
Reduction of oeis-a251413: split odd-prime natural-order claim by parity of i.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a251413_R1

open OMA.S_oeis_a251413

def H1 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → Even i → (a i).Prime → (a j).Prime → 2 < a i →
    a i < a j → i < j

def H2 : Prop :=
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → Odd i → (a i).Prime → (a j).Prime → 2 < a i →
    a i < a j → i < j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251413.main := by
  intro he ho i j hi hj hai haj hgt hlt
  rcases Nat.even_or_odd i with h | h
  · exact he i j hi hj h hai haj hgt hlt
  · exact ho i j hi hj h hai haj hgt hlt

end OMA.R_oeis_a251413_R1
