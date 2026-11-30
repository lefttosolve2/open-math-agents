import OMAStatements.S_oeis_a084653
import Mathlib

/-!
Reduction of oeis-a084653: split the two-prime-factor claim by parity.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a084653_R1

open OMA.S_oeis_a084653
open ArithmeticFunction

def H1 : Prop := ∀ n : ℕ, Even n → Psp n →
    (∀ p ∈ n.primeFactors, ∀ m < n, Psp m → ¬ p ∣ m) → cardFactors n = 2

def H2 : Prop := ∀ n : ℕ, Odd n → Psp n →
    (∀ p ∈ n.primeFactors, ∀ m < n, Psp m → ¬ p ∣ m) → cardFactors n = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a084653.main := by
  intro he ho n hPsp hprim
  rcases Nat.even_or_odd n with h | h
  · exact he n h hPsp hprim
  · exact ho n h hPsp hprim

end OMA.R_oeis_a084653_R1
