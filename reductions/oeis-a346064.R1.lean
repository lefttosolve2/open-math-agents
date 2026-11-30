import OMAStatements.S_oeis_a346064
import Mathlib

/-!
Reduction of oeis-a346064: split the two-digit-edit-to-prime claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a346064_R1

open OMA.S_oeis_a346064

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → Even n → ∃ l : List ℕ, l.length = (Nat.digits 10 n).length ∧
    (∀ d ∈ l, d < 10) ∧
    (List.zip l (Nat.digits 10 n)).countP (fun x => decide (x.1 ≠ x.2)) = 2 ∧
    (Nat.ofDigits 10 l).Prime

def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → Odd n → ∃ l : List ℕ, l.length = (Nat.digits 10 n).length ∧
    (∀ d ∈ l, d < 10) ∧
    (List.zip l (Nat.digits 10 n)).countP (fun x => decide (x.1 ≠ x.2)) = 2 ∧
    (Nat.ofDigits 10 l).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346064.main := by
  intro he ho n hn
  rcases Nat.even_or_odd n with h | h
  · exact he n hn h
  · exact ho n hn h

end OMA.R_oeis_a346064_R1
