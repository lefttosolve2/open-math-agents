import OMAStatements.S_oeis_a393317
import Mathlib

/-!
Reduction of oeis-a393317: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a393317_R1

open OMA.S_oeis_a393317

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → allOnesWorst 378 n (2^(n+2)-3) ∧
    allOnesWorst 1351 n (2^(n+2)-3) ∧
    allOnesWorst 1447 n (2*(n+2)^2-1) ∧
    IsGreatest (haltingTimes n) (if n < 5 then 2*(n+2)^2-1 else 2^(n+2)-3)

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → allOnesWorst 378 n (2^(n+2)-3) ∧
    allOnesWorst 1351 n (2^(n+2)-3) ∧
    allOnesWorst 1447 n (2*(n+2)^2-1) ∧
    IsGreatest (haltingTimes n) (if n < 5 then 2*(n+2)^2-1 else 2^(n+2)-3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393317.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a393317_R1
