import OMAStatements.S_oeis_a362528
import Mathlib

/-!
Reduction of oeis-a362528: split the ≤3 Lucas+square representations bound by parity of k.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a362528_R1

open OMA.S_oeis_a362528

def H1 : Prop := ∀ k : ℕ, Even k → {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k}.ncard ≤ 3

def H2 : Prop := ∀ k : ℕ, Odd k → {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k}.ncard ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362528.main := by
  intro he ho k
  rcases Nat.even_or_odd k with h | h
  · exact he k h
  · exact ho k h

end OMA.R_oeis_a362528_R1
